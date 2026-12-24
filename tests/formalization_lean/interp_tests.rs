//! Witnesses of `Peluang.Diagram.BoxOrder`, `Peluang.Diagram.Interp` and
//! `displaysCondIndepAsym_boxStep`: `GsDiagram::box_order`,
//! `GsDiagram::interp_in_order` and `GsDiagram::interp` on the DAG models of
//! at most 3 or 4 wires, on the models of Fritz–Klingler, Example 25, on
//! `two_box`, on a kernel into three wires followed by one step, and on two
//! wires with no box, each with a control.

use std::collections::BTreeSet;

use peluang::diagram::GsDiagram;
use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::independence::{cond_indep_asym_form, is_cond_independent_asym};
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::Exact;

use crate::diagram_tests::{chain, collider, dag_models, fork, fork_input};
use crate::fixtures::{assert_differs, assert_kernel, lit, r, show};

/// Box `0` from the global input `A = 0` to `U = 1`, `V = 2` and box `1` from
/// `U` to `W = 3`, with the global outputs `[A, U, V, W]`.
pub(super) fn two_box() -> GsDiagram {
    GsDiagram {
        wires: (0..4).collect(),
        boxes: [0, 1].into(),
        inp: vec![vec![0], vec![1]],
        out: vec![vec![1, 2], vec![3]],
        ins: vec![0],
        outs: vec![0, 1, 2, 3],
    }
}

/// The kernels of `two_box` on wires of 2 states, with `(u, v)` in the order
/// `00, 01, 10, 11`: `f₁(·|a=0) = (1/2, 0, 1/4, 1/4)`,
/// `f₁(·|a=1) = (0, 1/3, 1/3, 1/3)`, `f₂(·|u=0) = (1/4, 3/4)`,
/// `f₂(·|u=1) = (2/3, 1/3)`.
fn two_box_kernels() -> Result<Vec<Kernel<Exact>>> {
    let two = FinObj::new(2);
    Ok(vec![
        lit(
            two.clone(),
            two.tensor(&two)?,
            &[
                &[r(1, 2), r(0, 1), r(1, 4), r(1, 4)],
                &[r(0, 1), r(1, 3), r(1, 3), r(1, 3)],
            ],
        )?,
        lit(
            two.clone(),
            two,
            &[&[r(1, 4), r(3, 4)], &[r(2, 3), r(1, 3)]],
        )?,
    ])
}

/// The objects with one factor of each of `cards`.
pub(super) fn objects(cards: &[usize]) -> Vec<FinObj> {
    cards.iter().copied().map(FinObj::new).collect()
}

/// The tensor of the objects of `wires`, in list order.
pub(super) fn tensor_over(objects: &[FinObj], wires: &[usize]) -> Result<FinObj> {
    wires.iter().try_fold(FinObj::unit(), |object, &wire| {
        object.tensor(&objects[wire])
    })
}

/// A kernel for each box `b` of `d`, whose column at input `x` has at output
/// `y` a weight in the ratio `1 + (x + 1 + b) · y`; panics when two columns of
/// one kernel are equal.
pub(super) fn graded_kernels(d: &GsDiagram, objects: &[FinObj]) -> Result<Vec<Kernel<Exact>>> {
    (0..d.inp.len())
        .map(|b| {
            let dom = tensor_over(objects, &d.inp[b])?;
            let cod = tensor_over(objects, &d.out[b])?;
            let columns: Vec<Vec<Exact>> = (0..dom.card())
                .map(|x| {
                    let ratios: Vec<usize> = (0..cod.card()).map(|y| 1 + (x + 1 + b) * y).collect();
                    let total: usize = ratios.iter().sum();
                    ratios
                        .into_iter()
                        .map(|ratio| Exact::new(ratio.into(), total.into()))
                        .collect()
                })
                .collect();
            for (x, column) in columns.iter().enumerate() {
                assert!(
                    !columns[..x].contains(column),
                    "{d:?}, box {b}: expected no two equal columns, observed column {x} twice in \
                     {columns:?}"
                );
            }
            Kernel::new(dom, cod, columns.concat())
        })
        .collect()
}

/// Whether `order` lists each box of `d` once, each after the boxes that make
/// its input wires.
fn lists_each_box_after_its_makers(d: &GsDiagram, order: &[usize]) -> bool {
    let listed: BTreeSet<usize> = order.iter().copied().collect();
    listed == d.boxes
        && order.len() == d.boxes.len()
        && order.iter().enumerate().all(|(i, &b)| {
            d.inp[b]
                .iter()
                .all(|w| d.ins.contains(w) || order[..i].iter().any(|&c| d.out[c].contains(w)))
        })
}

/// Every list of the boxes of `d`, each once, each after the boxes that make
/// its input wires.
fn box_orders(d: &GsDiagram) -> Vec<Vec<usize>> {
    let mut lists: Vec<Vec<usize>> = vec![Vec::new()];
    for _ in 0..d.boxes.len() {
        lists = lists
            .iter()
            .flat_map(|list| {
                d.boxes.iter().filter(|b| !list.contains(b)).map(|&b| {
                    let mut longer = list.clone();
                    longer.push(b);
                    longer
                })
            })
            .collect();
    }
    lists.retain(|list| lists_each_box_after_its_makers(d, list));
    lists
}

/// The wires of `d.ins`, then the output wires of the boxes of `boxes`, in
/// order.
fn state_after(d: &GsDiagram, boxes: &[usize]) -> Vec<usize> {
    let mut state = d.ins.clone();
    for &b in boxes {
        state.extend_from_slice(&d.out[b]);
    }
    state
}

/// The DAG models of at most `n` wires.
fn dag_models_up_to(n: usize) -> Vec<GsDiagram> {
    (0..=n).flat_map(dag_models).collect()
}

/// `d` with the box id `b` renamed to `d.boxes.len() - 1 - b`, for a diagram
/// whose boxes are `0..d.boxes.len()`.
fn with_box_ids_reversed(d: &GsDiagram) -> GsDiagram {
    GsDiagram {
        inp: d.inp.iter().rev().cloned().collect(),
        out: d.out.iter().rev().cloned().collect(),
        ..d.clone()
    }
}

/// The boxes `boxes` of `d`, with the wires that they make from `d.ins` as
/// wires and as global outputs.
pub(super) fn initial(d: &GsDiagram, boxes: &[usize]) -> GsDiagram {
    let state = state_after(d, boxes);
    GsDiagram {
        wires: state.iter().copied().collect(),
        boxes: boxes.iter().copied().collect(),
        outs: state,
        ..d.clone()
    }
}

/// Box `0` from no wire to `0` and box `1` from `0` to `1`, `2`, with the
/// global output `1`.
fn latent() -> GsDiagram {
    GsDiagram {
        wires: (0..3).collect(),
        boxes: [0, 1].into(),
        inp: vec![vec![], vec![0]],
        out: vec![vec![0], vec![1, 2]],
        ins: vec![],
        outs: vec![1],
    }
}

/// `list` in increasing order.
fn sorted(mut list: Vec<usize>) -> Vec<usize> {
    list.sort_unstable();
    list
}

/// A diagram, the objects of its wires and the kernels of its boxes.
pub(super) type Model = (GsDiagram, Vec<FinObj>, Vec<Kernel<Exact>>);

/// The 12 DAG models of at most 3 wires, on wires of 2, 3 and 2 states, and
/// `two_box`.
fn small_models() -> Result<Vec<Model>> {
    let mut models = Vec::new();
    for d in dag_models_up_to(3) {
        let objects = objects(&[2, 3, 2][..d.wires.len()]);
        let kernels = graded_kernels(&d, &objects)?;
        models.push((d, objects, kernels));
    }
    models.push((two_box(), objects(&[2; 4]), two_box_kernels()?));
    Ok(models)
}

/// On the 12 DAG models of at most 3 wires, `two_box` and forkInput, the 35
/// box orders give one kernel for each model; 8 models have two or more. The
/// control takes as `outs` of the fork the wires in the order in which each
/// box order makes them.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interpOrder_eq
#[test]
fn witness_interp_order_eq() -> Result<()> {
    let mut models = small_models()?;
    let input_objects = objects(&[2, 3, 2, 2, 3]);
    let input_kernels = graded_kernels(&fork_input(), &input_objects)?;
    models.push((fork_input(), input_objects, input_kernels));

    let (mut compared, mut with_two_orders) = (0_usize, 0_usize);
    for (d, objects, kernels) in &models {
        let orders = box_orders(d);
        let first = d.interp_in_order(objects, kernels, &orders[0])?;
        for order in &orders {
            assert_kernel(
                &format!(
                    "{d:?}: interp_in_order at {order:?} against {:?}",
                    orders[0]
                ),
                &d.interp_in_order(objects, kernels, order)?,
                &first,
            );
            compared += 1;
        }
        with_two_orders += usize::from(orders.len() >= 2);
    }
    assert_eq!(
        (models.len(), compared, with_two_orders),
        (14, 35, 8),
        "(models, box orders, models with two or more box orders): observed on the left, \
         expected on the right"
    );

    let objects = objects(&[2, 3, 2]);
    let kernels = graded_kernels(&fork(), &objects)?;
    let as_made = |order: &[usize]| {
        let d = GsDiagram {
            outs: state_after(&fork(), order),
            ..fork()
        };
        d.interp_in_order(&objects, &kernels, order)
    };
    let (left, right) = (as_made(&[0, 1, 2])?, as_made(&[0, 2, 1])?);
    assert_eq!(
        left.codomain(),
        right.codomain(),
        "control, fork with outs in the order made: codomains at [0, 1, 2] and [0, 2, 1]"
    );
    assert_differs(
        "control, fork with outs in the order made: [0, 1, 2] against [0, 2, 1]",
        &left,
        &right,
    );
    Ok(())
}

/// `interp` of `two_box` against the 32 literals of
/// `[a = a'] · f₁(u, v | a) · f₂(w | u)`; the control reads `f₂` at `v`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interpFrom_concat
#[test]
fn witness_interp_from_concat() -> Result<()> {
    let objects = objects(&[2; 4]);
    let got = two_box().interp(&objects, &two_box_kernels()?)?;
    let cod = tensor_over(&objects, &[0, 1, 2, 3])?;
    let zero = || r(0, 1);
    let zeros = || vec![zero(); 8];
    let joint = |at_a0: Vec<Exact>, at_a1: Vec<Exact>| {
        Kernel::new(
            FinObj::new(2),
            cod.clone(),
            [at_a0, zeros(), zeros(), at_a1].concat(),
        )
    };
    let expected = joint(
        vec![
            r(1, 8),
            r(3, 8),
            zero(),
            zero(),
            r(1, 6),
            r(1, 12),
            r(1, 6),
            r(1, 12),
        ],
        vec![
            zero(),
            zero(),
            r(1, 12),
            r(1, 4),
            r(2, 9),
            r(1, 9),
            r(2, 9),
            r(1, 9),
        ],
    )?;
    assert_kernel("interp(two_box)", &got, &expected);
    let first = got.column(0).and_then(<[Exact]>::first);
    assert_eq!(
        first,
        Some(&r(1, 8)),
        "interp(two_box) at (0, 0, 0, 0 | 0): observed on the left, expected on the right"
    );

    let at_v = joint(
        vec![
            r(1, 8),
            r(3, 8),
            zero(),
            zero(),
            r(1, 16),
            r(3, 16),
            r(1, 6),
            r(1, 12),
        ],
        vec![
            zero(),
            zero(),
            r(2, 9),
            r(1, 9),
            r(1, 12),
            r(1, 4),
            r(2, 9),
            r(1, 9),
        ],
    )?;
    assert_differs("control, f₂ read at v: interp(two_box)", &got, &at_v);
    Ok(())
}

/// The kernel of `d` as a composite: `interp` of the boxes of `order[..i]`
/// with `outs` the list `state`, then `interp` of the other boxes with `ins`
/// the wires made by `order[..i]`.
fn split_at(
    d: &GsDiagram,
    objects: &[FinObj],
    kernels: &[Kernel<Exact>],
    (order, i): (&[usize], usize),
    state: Vec<usize>,
) -> Result<Kernel<Exact>> {
    let head = GsDiagram {
        outs: state,
        ..initial(d, &order[..i])
    };
    let tail = GsDiagram {
        boxes: order[i..].iter().copied().collect(),
        ins: state_after(d, &order[..i]),
        ..d.clone()
    };
    head.interp(objects, kernels)?
        .compose(&tail.interp(objects, kernels)?)
}

/// On the chain and the collider, `interp` equals the composite of two calls
/// of `interp` at each of the 9 split points of `box_order`. The control
/// reverses the state in the first call only.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interpFrom_append
#[test]
fn witness_interp_from_append() -> Result<()> {
    let mut splits = 0_usize;
    for (name, d, cards) in [
        ("chain", chain(), &[2, 3, 2][..]),
        ("collider", collider(), &[2, 3, 2, 3]),
    ] {
        let objects = objects(cards);
        let kernels = graded_kernels(&d, &objects)?;
        let whole = d.interp(&objects, &kernels)?;
        let order = d.box_order()?;
        for i in 0..=order.len() {
            let state = state_after(&d, &order[..i]);
            assert_kernel(
                &format!("{name}, box_order {order:?} split at {i}, against interp"),
                &split_at(&d, &objects, &kernels, (&order, i), state)?,
                &whole,
            );
            splits += 1;
        }
    }
    assert_eq!(
        splits, 9,
        "split points: observed on the left, expected on the right"
    );

    let d = chain();
    let objects = objects(&[2; 3]);
    let kernels = graded_kernels(&d, &objects)?;
    let order = d.box_order()?;
    let mut reversed = state_after(&d, &order[..2]);
    reversed.reverse();
    assert_differs(
        "control, chain split at 2 with the state reversed in the first call, against interp",
        &split_at(&d, &objects, &kernels, (&order, 2), reversed)?,
        &d.interp(&objects, &kernels)?,
    );
    Ok(())
}

/// On the 12 DAG models of at most 3 wires and `two_box`, `interp` equals
/// `interp` of `initial` followed by `interp` of the other boxes, at each of
/// the 44 prefixes of `box_order`. The control reverses the outputs of
/// `initial` on the chain.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsBoxOrder.interp_eq_interp_initial_comp
#[test]
fn witness_is_box_order_interp_eq_interp_initial_comp() -> Result<()> {
    let mut prefixes = 0_usize;
    for (d, objects, kernels) in &small_models()? {
        let whole = d.interp(objects, kernels)?;
        let order = d.box_order()?;
        for i in 0..=order.len() {
            let outs = initial(d, &order[..i]).outs;
            assert_kernel(
                &format!(
                    "{d:?}: interp of initial at {:?}, then the rest",
                    &order[..i]
                ),
                &split_at(d, objects, kernels, (&order, i), outs)?,
                &whole,
            );
            prefixes += 1;
        }
    }
    assert_eq!(
        prefixes, 44,
        "prefixes: observed on the left, expected on the right"
    );

    let d = chain();
    let objects = objects(&[2; 3]);
    let kernels = graded_kernels(&d, &objects)?;
    let order = d.box_order()?;
    let mut reversed = initial(&d, &order[..2]).outs;
    reversed.reverse();
    assert_differs(
        "control, chain at the prefix of 2 boxes with the outputs of initial reversed",
        &split_at(&d, &objects, &kernels, (&order, 2), reversed)?,
        &d.interp(&objects, &kernels)?,
    );
    Ok(())
}

/// `interp` of `initial` at no box is `Kernel::identity` on the tensor of the
/// objects of `ins`, for `two_box`, forkInput and the diagram of the wires
/// `[1, 0]`. In the control the two outputs come in the other order.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interp_initial_nil
#[test]
fn witness_interp_initial_nil() -> Result<()> {
    let wires = |ins: &[usize], outs: &[usize]| GsDiagram {
        wires: ins.iter().copied().collect(),
        boxes: BTreeSet::new(),
        inp: vec![],
        out: vec![],
        ins: ins.to_vec(),
        outs: outs.to_vec(),
    };
    let input_objects = objects(&[2, 3, 2, 2, 3]);
    let input_kernels = graded_kernels(&fork_input(), &input_objects)?;
    for (name, d, objects, kernels) in [
        ("two_box", two_box(), objects(&[2; 4]), two_box_kernels()?),
        ("forkInput", fork_input(), input_objects, input_kernels),
        (
            "wires [1, 0]",
            wires(&[1, 0], &[1, 0]),
            objects(&[2, 3]),
            vec![],
        ),
    ] {
        assert_kernel(
            &format!("{name}: interp of initial at no box, against the identity"),
            &initial(&d, &[]).interp(&objects, &kernels)?,
            &Kernel::identity(&tensor_over(&objects, &d.ins)?)?,
        );
    }

    let objects = objects(&[2, 2]);
    assert_differs(
        "control, wires [0, 1] with outs [1, 0], against the identity",
        &wires(&[0, 1], &[1, 0]).interp(&objects, &[])?,
        &Kernel::identity(&tensor_over(&objects, &[0, 1])?)?,
    );
    Ok(())
}

/// Whether each output wire of the box `b` of `d` is an input wire of no box
/// of `d.boxes` and occurs once in `d.outs`.
fn is_final_box(d: &GsDiagram, b: usize) -> bool {
    d.boxes.contains(&b)
        && d.out[b].iter().all(|w| {
            d.boxes.iter().all(|&other| !d.inp[other].contains(w))
                && d.outs.iter().filter(|&v| v == w).count() == 1
        })
}

/// On the 75 pure blooms with a box among the DAG models of at most 4 wires,
/// and on `two_box`, the last box of `box_order` is final. The control is a
/// causal model that is no pure bloom and has no final box.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsPureBloom.exists_isFinalBox
#[test]
fn witness_is_pure_bloom_exists_is_final_box() -> Result<()> {
    let mut blooms = dag_models_up_to(4);
    blooms.push(two_box());
    blooms.retain(|d| d.is_pure_bloom() && !d.boxes.is_empty());
    assert_eq!(
        blooms.len(),
        76,
        "pure blooms with a box: observed on the left, expected on the right"
    );
    for d in &blooms {
        let order = d.box_order()?;
        let last = order.last().copied();
        assert!(
            last.is_some_and(|b| is_final_box(d, b)),
            "{d:?}: expected the last box of box_order to be final, observed {last:?} in {order:?}"
        );
    }

    let latent = latent();
    let kinds = (latent.is_causal_model(), latent.is_pure_bloom());
    assert_eq!(
        kinds,
        (true, false),
        "control: (is_causal_model, is_pure_bloom) observed on the left, expected on the right"
    );
    let finals: Vec<usize> = latent
        .boxes
        .iter()
        .copied()
        .filter(|&b| is_final_box(&latent, b))
        .collect();
    assert!(
        finals.is_empty(),
        "control, [] → [0], [0] → [1, 2] with outs [1]: expected no final box, observed {finals:?}"
    );
    Ok(())
}

/// On the 76 DAG models of at most 4 wires with the box ids reversed,
/// `box_order` lists each box once, each after the boxes that make its input
/// wires. The control is the increasing list of the ids of the chain with its
/// ids reversed.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsGsDiagram.exists_isBoxOrder
#[test]
fn witness_is_gs_diagram_exists_is_box_order() -> Result<()> {
    let models = dag_models_up_to(4);
    assert_eq!(
        models.len(),
        76,
        "DAG models of at most 4 wires: observed on the left, expected on the right"
    );
    for d in models.iter().map(with_box_ids_reversed) {
        let order = d.box_order()?;
        assert!(
            lists_each_box_after_its_makers(&d, &order),
            "{d:?}: expected each box once, each after the makers of its inputs, observed {order:?}"
        );
    }

    let d = with_box_ids_reversed(&chain());
    let increasing: Vec<usize> = d.boxes.iter().copied().collect();
    let passes = lists_each_box_after_its_makers(&d, &increasing);
    assert!(
        !passes,
        "control, chain with its box ids reversed: expected {increasing:?} to be no box order, \
         observed {passes}"
    );
    Ok(())
}

/// On the 76 DAG models of at most 4 wires with the box ids reversed, and at
/// each of the 361 prefixes of their `box_order`, the wires made are equal to
/// their `ancestors`. The control is the set `{1}` on the chain.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsBoxOrder.ancestors_stateAfter
#[test]
fn witness_is_box_order_ancestors_state_after() -> Result<()> {
    let mut prefixes = 0_usize;
    for d in dag_models_up_to(4).iter().map(with_box_ids_reversed) {
        let order = d.box_order()?;
        for i in 0..=order.len() {
            let state = state_after(&d, &order[..i]);
            let made: BTreeSet<usize> = state.iter().copied().collect();
            assert_eq!(
                d.ancestors(&state),
                made,
                "{d:?}, prefix {:?} of box_order: ancestors(state) observed on the left, the \
                 state expected on the right",
                &order[..i]
            );
            prefixes += 1;
        }
    }
    assert_eq!(
        prefixes, 361,
        "prefixes: observed on the left, expected on the right"
    );

    let closure = chain().ancestors(&[1]);
    assert_eq!(
        closure,
        BTreeSet::from([0, 1]),
        "control, chain: ancestors([1]) observed on the left, expected on the right, not {{1}}"
    );
    Ok(())
}

/// The 76 DAG models of at most 4 wires with the box ids reversed, and
/// `two_box`.
fn pure_blooms() -> Vec<GsDiagram> {
    let mut blooms: Vec<GsDiagram> = dag_models_up_to(4)
        .iter()
        .map(with_box_ids_reversed)
        .collect();
    blooms.push(two_box());
    blooms
}

/// On 77 pure blooms, the wires made by `box_order` are the global outputs, up
/// to their order. The control is a causal model that is no pure bloom.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsBoxOrder.perm_stateAfter_outs
#[test]
fn witness_is_box_order_perm_state_after_outs() -> Result<()> {
    let made = |d: &GsDiagram| Ok(sorted(state_after(d, &d.box_order()?)));
    let blooms = pure_blooms();
    assert_eq!(
        blooms.len(),
        77,
        "pure blooms: observed on the left, expected on the right"
    );
    for d in &blooms {
        assert_eq!(
            made(d)?,
            sorted(d.outs.clone()),
            "{d:?}: wires made by box_order observed on the left, outs expected on the right"
        );
    }

    let latent = latent();
    assert_eq!(
        (made(&latent)?, latent.outs),
        (vec![0, 1, 2], vec![1]),
        "control, [] → [0], [0] → [1, 2] with outs [1]: (wires made, outs) observed on the left, \
         expected on the right"
    );
    Ok(())
}

/// At each of the 364 prefixes of `box_order` of 77 pure blooms, `initial` is
/// a pure bloom. The control is the diagram of the wire `0` with a box that
/// reads it and makes no wire, which is no pure bloom.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsBoxOrder.isPureBloom_initial
#[test]
fn witness_is_box_order_is_pure_bloom_initial() -> Result<()> {
    let mut prefixes = 0_usize;
    for d in pure_blooms() {
        let order = d.box_order()?;
        for i in 0..=order.len() {
            let head = initial(&d, &order[..i]);
            assert!(
                head.is_pure_bloom(),
                "{d:?}, prefix {:?} of box_order: expected a pure bloom, observed {head:?}",
                &order[..i]
            );
            prefixes += 1;
        }
    }
    assert_eq!(
        prefixes, 364,
        "prefixes: observed on the left, expected on the right"
    );

    let discarding = GsDiagram {
        wires: [0].into(),
        boxes: [0].into(),
        inp: vec![vec![0]],
        out: vec![vec![]],
        ins: vec![0],
        outs: vec![0],
    };
    let order = discarding.box_order()?;
    let head = initial(&discarding, &order);
    assert_eq!(
        (order, head.is_pure_bloom()),
        (vec![0], false),
        "control, [0] → [] with outs [0]: (box_order, is_pure_bloom of initial) observed on the \
         left, expected on the right"
    );
    Ok(())
}

/// Every three disjoint lists `xs`, `zs`, `ys` of indices below `n`, each
/// increasing, with `xs` nonempty.
fn index_lists(n: usize) -> Vec<[Vec<usize>; 3]> {
    (0..1_usize << (2 * n))
        .map(|code| {
            [1, 2, 3].map(|part| {
                (0..n)
                    .filter(|index| code >> (2 * index) & 3 == part)
                    .collect()
            })
        })
        .filter(|[xs, _, _]: &[Vec<usize>; 3]| !xs.is_empty())
        .collect()
}

/// For `g : [2] → [2] ⊗ [2] ⊗ [2]`, which displays none of the 37
/// independences `xs ⊥ ys | zs` of its wires with `xs` nonempty and `ys`
/// possibly empty, and `m : [2] → [3]` from wire 1 to wire 3: `g` followed by
/// the step of `m`, at `[3, 1, 0, 2]`, against
/// `cond_indep_asym_form(g at [1, 0, 2], m)`. In the control `m` reads wire 2.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep
#[test]
fn witness_displays_cond_indep_asym_box_step() -> Result<()> {
    let objects = objects(&[2, 2, 2, 3, 2]);
    let g = lit(
        FinObj::new(2),
        tensor_over(&objects, &[0, 1, 2])?,
        &[
            &[1, 2, 3, 4, 5, 6, 7, 9].map(|n| r(n, 37)),
            &[9, 1, 2, 7, 3, 5, 4, 6].map(|n| r(n, 37)),
        ],
    )?;
    let lists = index_lists(3);
    assert_eq!(
        lists.len(),
        37,
        "independences of the wires of g: observed on the left, expected on the right"
    );
    for [xs, zs, ys] in &lists {
        let displayed = is_cond_independent_asym(&g, xs, zs, ys)?;
        assert!(
            !displayed,
            "g = {}: expected is_cond_independent_asym({xs:?}, {zs:?}, {ys:?}) false, observed \
             {displayed}",
            show(&g)
        );
    }
    let m = lit(
        FinObj::new(2),
        FinObj::new(3),
        &[&[r(1, 2), r(1, 3), r(1, 6)], &[r(1, 5), r(1, 5), r(3, 5)]],
    )?;
    let expected = cond_indep_asym_form(&g.select(&[1, 0, 2])?, &m)?;
    let kernels = [g, m];
    let g_then_step = |read: usize| {
        let d = GsDiagram {
            wires: (0..5).collect(),
            boxes: [0, 1].into(),
            inp: vec![vec![4], vec![read]],
            out: vec![vec![0, 1, 2], vec![3]],
            ins: vec![4],
            outs: vec![0, 1, 2, 3],
        };
        d.interp(&objects, &kernels)?.select(&[3, 1, 0, 2])
    };
    assert_kernel(
        "g ≫ step(m at wire 1) at [3, 1, 0, 2]",
        &g_then_step(1)?,
        &expected,
    );
    assert_differs(
        "control, g ≫ step(m at wire 2) at [3, 1, 0, 2]",
        &g_then_step(2)?,
        &expected,
    );
    Ok(())
}

/// `interp` of `two_box` displays `W ⊥ A, V | U`; the control asks for
/// `W ⊥ A, U | V`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.displaysCondIndepAt_interp_twoBox
#[test]
fn witness_displays_cond_indep_at_interp_two_box() -> Result<()> {
    let joint = two_box().interp(&objects(&[2; 4]), &two_box_kernels()?)?;
    for (name, zs, ys, expected) in [
        ("W ⊥ A, V | U", [1], [0, 2], true),
        ("control, W ⊥ A, U | V", [2], [0, 1], false),
    ] {
        let observed = is_cond_independent_asym(&joint, &[3], &zs, &ys)?;
        assert_eq!(
            observed,
            expected,
            "{name}: is_cond_independent_asym({}, [3], {zs:?}, {ys:?}) observed on the left, \
             expected on the right",
            show(&joint)
        );
    }
    Ok(())
}
