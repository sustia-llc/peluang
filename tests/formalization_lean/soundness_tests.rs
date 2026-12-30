//! Witnesses of `Peluang.Diagram.BoxSides`, `Peluang.Independence.WireSets`,
//! `Peluang.Diagram.Soundness`, `Peluang.Diagram.OneBox`,
//! `Peluang.Diagram.PureBloom`, `Peluang.Diagram.InterpMarginal`,
//! `Peluang.Diagram.CausalSoundness` and
//! `Peluang.Instances.FinStoch.CausalSoundness`: `GsDiagram::d_separates`,
//! `GsDiagram::interp` and `is_cond_independent_asym` on 79 pure blooms with
//! every assignment of their wires to three lists, on a kernel into three
//! wires followed by one step, on the DAG models of at most 4 wires with one
//! kernel for each number of inputs, and on a model of one box with
//! `conditional`; these three and `GsDiagram::marginal` on 80 causal models
//! with every sublist of their global outputs or every assignment of them to
//! three lists or none, and on a causal model of 6 wires with one wire outside
//! its global outputs; `GsDiagram::classical_d_separates` and
//! `is_cond_independent_state` on the DAG models of at most 4 wires; and a
//! fork with a wire outside its global outputs; each with a control. Also
//! `d_separates` on a diagram that is no pure bloom.

use peluang::conditional::conditional;
use peluang::diagram::GsDiagram;
use peluang::error::{Error, Result};
use peluang::finset::FinObj;
use peluang::independence::{
    cond_indep_asym_form, is_cond_independent_asym, is_cond_independent_state,
};
use peluang::kernel::Kernel;
use peluang::prob::Exact;

use crate::diagram_tests::{collider, dag_models, fork, fork_input};
use crate::fixtures::{assert_kernel, conditional_composite, r, show};
use crate::interp_tests::{Model, graded_kernels, initial, objects, tensor_over, two_box};

/// The boxes of forkInput with every wire a global output:
/// `outs = [0, 1, 2, 3, 4]`.
fn fork_input_bloom() -> GsDiagram {
    GsDiagram {
        outs: vec![0, 1, 2, 3, 4],
        ..fork_input()
    }
}

/// Box `0` from the global input `0` to the wires `1`, `2`, with the global
/// outputs `[0, 1, 2]`.
fn one_box() -> GsDiagram {
    GsDiagram {
        wires: (0..3).collect(),
        boxes: [0].into(),
        inp: vec![vec![0]],
        out: vec![vec![1, 2]],
        ins: vec![0],
        outs: vec![0, 1, 2],
    }
}

/// The 76 DAG models of at most 4 wires on wires of 2, 3, 2, 2 states,
/// `two_box` on wires of 2 states, `fork_input_bloom` on wires of 2, 3, 2, 2,
/// 3 states and `one_box` on wires of 2, 3, 2 states, each with
/// `graded_kernels`; panics when one of them is no pure bloom.
fn blooms() -> Result<Vec<Model>> {
    let mut sized: Vec<(GsDiagram, Vec<usize>)> = (0..=4)
        .flat_map(dag_models)
        .map(|d| (d, vec![2, 3, 2, 2]))
        .collect();
    sized.push((two_box(), vec![2; 4]));
    sized.push((fork_input_bloom(), vec![2, 3, 2, 2, 3]));
    sized.push((one_box(), vec![2, 3, 2]));
    sized
        .into_iter()
        .map(|(d, cards)| {
            let bloom = d.is_pure_bloom();
            assert!(
                bloom,
                "{d:?}: expected is_pure_bloom true, observed {bloom}"
            );
            let objects = objects(&cards[..d.wires.len()]);
            let kernels = graded_kernels(&d, &objects)?;
            Ok((d, objects, kernels))
        })
        .collect()
}

/// Every assignment of the wires of `outs` to `x`, `y` or `z`, as
/// `[x, y, z]`, each list in the order of `outs`.
fn partitions(outs: &[usize]) -> Vec<[Vec<usize>; 3]> {
    let mut all = vec![[Vec::new(), Vec::new(), Vec::new()]];
    for &wire in outs {
        all = all
            .iter()
            .flat_map(|parts| {
                (0..3).map(move |part| {
                    let mut longer = parts.clone();
                    longer[part].push(wire);
                    longer
                })
            })
            .collect();
    }
    all
}

/// `x = …, y = …, z = …` for the lists of `parts`.
fn named([x, y, z]: &[Vec<usize>; 3]) -> String {
    format!("x = {x:?}, y = {y:?}, z = {z:?}")
}

/// Whether every input and output wire of the box `b` of `d` is in `side` or
/// in `z`.
fn on_side(d: &GsDiagram, b: usize, side: &[usize], z: &[usize]) -> bool {
    d.inp[b]
        .iter()
        .chain(&d.out[b])
        .all(|wire| side.contains(wire) || z.contains(wire))
}

/// The boxes of `boxes`, box ids of `d`, with a wire outside `x ∪ z` and a
/// wire outside `y ∪ z`.
fn on_neither_side(
    d: &GsDiagram,
    boxes: impl Iterator<Item = usize>,
    [x, y, z]: &[Vec<usize>; 3],
) -> Vec<usize> {
    boxes
        .filter(|&b| !on_side(d, b, x, z) && !on_side(d, b, y, z))
        .collect()
}

/// Whether `x` is nonempty and every wire of `d.ins` is in `y` or in `z`.
fn is_asked(d: &GsDiagram, [x, y, z]: &[Vec<usize>; 3]) -> bool {
    !x.is_empty()
        && d.ins
            .iter()
            .all(|wire| y.contains(wire) || z.contains(wire))
}

/// The positions in `outs` of the wires of `wires`, increasing.
fn positions(outs: &[usize], wires: &[usize]) -> Vec<usize> {
    (0..outs.len())
        .filter(|&i| wires.contains(&outs[i]))
        .collect()
}

/// `is_cond_independent_asym` of `joint` at the positions in `outs` of the
/// wires of `x`, then of `z`, then of `y`.
fn displays(joint: &Kernel<Exact>, outs: &[usize], [x, y, z]: &[Vec<usize>; 3]) -> Result<bool> {
    is_cond_independent_asym(
        joint,
        &positions(outs, x),
        &positions(outs, z),
        &positions(outs, y),
    )
}

/// Asserts `is_cond_independent_asym(joint, xs, zs, ys) == Ok(expected)`,
/// naming `name`; returns the error of the engine.
#[track_caller]
fn assert_displays(
    name: &str,
    joint: &Kernel<Exact>,
    [xs, zs, ys]: [&[usize]; 3],
    expected: bool,
) -> Result<()> {
    let observed = is_cond_independent_asym(joint, xs, zs, ys)?;
    assert_eq!(
        observed,
        expected,
        "{name}: is_cond_independent_asym({}, {xs:?}, {zs:?}, {ys:?}) observed on the left, \
         expected on the right",
        show(joint)
    );
    Ok(())
}

/// The kernel `dom → cod` whose column at input `i` has at output `o` a
/// weight in the ratio `1 + (i + shift) · o`.
fn graded(dom: &FinObj, cod: &FinObj, shift: usize) -> Result<Kernel<Exact>> {
    let mut data = Vec::new();
    for i in 0..dom.card() {
        let ratios: Vec<usize> = (0..cod.card()).map(|o| 1 + (i + shift) * o).collect();
        let total: usize = ratios.iter().sum();
        data.extend(
            ratios
                .into_iter()
                .map(|ratio| Exact::new(ratio.into(), total.into())),
        );
    }
    Kernel::new(dom.clone(), cod.clone(), data)
}

/// On the 79 pure blooms of `blooms` and each of the 5773 assignments of
/// their wires to `x`, `y`, `z`: at each of the 3073 where `d_separates` is
/// `true`, 842 of them with `x` and `y` both nonempty, every box has all its
/// wires in `x ∪ z` or all of them in `y ∪ z`. The first control is the causal
/// model `[] → [0]`, `[0] → [1]` with `outs = [1]`, no pure bloom, at
/// `x = [1]`, `y = z = []`: `d_separates` is `true` and the box `1` is on
/// neither side. The second control is the causal model `[] → [0]`,
/// `[0] → [1]`, `[] → [2]` with `outs = [1, 2]`, no pure bloom, at `x = [1]`,
/// `y = [2]`, `z = []`: `d_separates` is `true` and the box `1` is on neither
/// side.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsPureBloom.ports_subset_of_dSeparates
#[test]
fn witness_is_pure_bloom_ports_subset_of_d_separates() -> Result<()> {
    let blooms = blooms()?;
    let (mut assignments, mut separated, mut both) = (0_usize, 0_usize, 0_usize);
    for (d, _, _) in &blooms {
        for parts in partitions(&d.outs) {
            let [x, y, z] = &parts;
            assignments += 1;
            if !d.d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            both += usize::from(!x.is_empty() && !y.is_empty());
            let stray = on_neither_side(d, d.boxes.iter().copied(), &parts);
            assert!(
                stray.is_empty(),
                "{d:?} at {}, where d_separates is true: expected every box on the side of x or \
                 of y, observed the boxes {stray:?} on neither side",
                named(&parts)
            );
        }
    }
    assert_eq!(
        (blooms.len(), assignments, separated, both),
        (79, 5773, 3073, 842),
        "(pure blooms, assignments, assignments with d_separates true, those with x and y both \
         nonempty): observed on the left, expected on the right"
    );

    let latent = GsDiagram {
        wires: (0..2).collect(),
        boxes: [0, 1].into(),
        inp: vec![vec![], vec![0]],
        out: vec![vec![0], vec![1]],
        ins: vec![],
        outs: vec![1],
    };
    let observed = (
        latent.is_pure_bloom(),
        latent.d_separates(&[1], &[], &[])?,
        on_side(&latent, 1, &[1], &[]),
        on_side(&latent, 1, &[], &[]),
    );
    assert_eq!(
        observed,
        (false, true, false, false),
        "first control, [] → [0], [0] → [1] with outs [1] at x = [1], y = z = []: \
         (is_pure_bloom, d_separates, box 1 on the side of x, box 1 on the side of y) observed \
         on the left, expected on the right"
    );

    let apart = GsDiagram {
        wires: (0..3).collect(),
        boxes: [0, 1, 2].into(),
        inp: vec![vec![], vec![0], vec![]],
        out: vec![vec![0], vec![1], vec![2]],
        ins: vec![],
        outs: vec![1, 2],
    };
    let observed = (
        apart.is_pure_bloom(),
        apart.d_separates(&[1], &[2], &[])?,
        on_side(&apart, 1, &[1], &[]),
        on_side(&apart, 1, &[2], &[]),
    );
    assert_eq!(
        observed,
        (false, true, false, false),
        "second control, [] → [0], [0] → [1], [] → [2] with outs [1, 2] at x = [1], y = [2], \
         z = []: (is_pure_bloom, d_separates, box 1 on the side of x, box 1 on the side of y) \
         observed on the left, expected on the right"
    );
    Ok(())
}

/// On the 79 pure blooms of `blooms` and each of the 5773 assignments of
/// their wires to `x`, `y`, `z`: at each of the 3073 where every box has all
/// its wires in `x ∪ z` or all of them in `y ∪ z`, 842 of them with `x` and
/// `y` both nonempty, `d_separates` is `true`.
/// The same holds for the boxes `[] → [0]` and `[] → [1]` with `ins = [2]` and
/// `outs = [0, 1]`, no pure bloom, at `x = [0]`, `y = [1]`, `z = []`.
/// The control is forkInput at `x = [2]`, `y = [4, 0]`, `z = []`: the box `0`
/// is on neither side and `d_separates` is `false`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.dSeparates_of_ports_subset
#[test]
fn witness_d_separates_of_ports_subset() -> Result<()> {
    let blooms = blooms()?;
    let (mut assignments, mut one_sided, mut both) = (0_usize, 0_usize, 0_usize);
    for (d, _, _) in &blooms {
        for parts in partitions(&d.outs) {
            let [x, y, z] = &parts;
            assignments += 1;
            if !on_neither_side(d, d.boxes.iter().copied(), &parts).is_empty() {
                continue;
            }
            one_sided += 1;
            both += usize::from(!x.is_empty() && !y.is_empty());
            let separated = d.d_separates(x, y, z)?;
            assert!(
                separated,
                "{d:?} at {}, where every box is on the side of x or of y: expected d_separates \
                 true, observed {separated}",
                named(&parts)
            );
        }
    }
    assert_eq!(
        (blooms.len(), assignments, one_sided, both),
        (79, 5773, 3073, 842),
        "(pure blooms, assignments, assignments with every box on one side, those with x and y \
         both nonempty): observed on the left, expected on the right"
    );

    let d = GsDiagram {
        wires: (0..3).collect(),
        boxes: [0, 1].into(),
        inp: vec![vec![], vec![]],
        out: vec![vec![0], vec![1]],
        ins: vec![2],
        outs: vec![0, 1],
    };
    let parts = [vec![0], vec![1], vec![]];
    let [x, y, z] = &parts;
    let observed = (
        d.is_pure_bloom(),
        on_neither_side(&d, d.boxes.iter().copied(), &parts),
        d.d_separates(x, y, z)?,
    );
    assert_eq!(
        observed,
        (false, vec![], true),
        "[] → [0], [] → [1] with ins [2] and outs [0, 1] at {}: (is_pure_bloom, boxes on neither \
         side, d_separates) observed on the left, expected on the right",
        named(&parts)
    );

    let d = fork_input();
    let (x, y, z) = ([2], [4, 0], []);
    let observed = (
        on_side(&d, 0, &x, &z),
        on_side(&d, 0, &y, &z),
        d.d_separates(&x, &y, &z)?,
    );
    assert_eq!(
        observed,
        (false, false, false),
        "control, forkInput at x = [2], y = [4, 0], z = []: (box 0 on the side of x, box 0 on \
         the side of y, d_separates) observed on the left, expected on the right"
    );
    Ok(())
}

/// The objects of the wires `0` to `4`, of 2, 2, 2, 3 and 2 states, and the
/// kernels `g = cond_indep_asym_form(b, h)` from the wire `4` to the wires
/// `0`, `1`, `2`, with `b : [4] → [1] ⊗ [2]` and `h : [1] → [0]`, and `m` from
/// two wires of 2 states to the wire `3`: `b`, `h` and `m` are `graded` at
/// the shifts 1, 2 and 3.
fn step_model() -> Result<(Vec<FinObj>, [Kernel<Exact>; 2])> {
    let objects = objects(&[2, 2, 2, 3, 2]);
    let b = graded(&objects[4], &tensor_over(&objects, &[1, 2])?, 1)?;
    let h = graded(&objects[1], &objects[0], 2)?;
    let m = graded(&tensor_over(&objects, &[0, 1])?, &objects[3], 3)?;
    let g = cond_indep_asym_form(&b, &h)?;
    Ok((objects, [g, m]))
}

/// `interp` of the box `0` from the global input `4` to the wires `0`, `1`,
/// `2` and the box `1` from the wires `read` to the wire `3`, with the global
/// outputs `[0, 1, 2, 3]`.
fn after_step(
    objects: &[FinObj],
    kernels: &[Kernel<Exact>],
    read: [usize; 2],
) -> Result<Kernel<Exact>> {
    GsDiagram {
        wires: (0..5).collect(),
        boxes: [0, 1].into(),
        inp: vec![vec![4], read.to_vec()],
        out: vec![vec![0, 1, 2], vec![3]],
        ins: vec![4],
        outs: vec![0, 1, 2, 3],
    }
    .interp(objects, kernels)
}

/// For `g` and `m` of `step_model`: `g` displays `[0] ⊥ [2] | [1]`, and `g`
/// followed by the step of `m` at the wires `[1, 2]` displays
/// `[0] ⊥ [2, 3] | [1]` and `[0] ⊥ [2] | [1, 3]`. In the control `m` reads
/// the wires `[0, 2]` and `[0] ⊥ [2, 3] | [1]` is not displayed.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_right
#[test]
fn witness_displays_cond_indep_asym_box_step_sel3w_right() -> Result<()> {
    let (objects, kernels) = step_model()?;
    assert_displays("g, [0] ⊥ [2] | [1]", &kernels[0], [&[0], &[1], &[2]], true)?;
    let right = after_step(&objects, &kernels, [1, 2])?;
    assert_displays(
        "g ≫ step(m at [1, 2]), [0] ⊥ [2, 3] | [1]",
        &right,
        [&[0], &[1], &[2, 3]],
        true,
    )?;
    assert_displays(
        "g ≫ step(m at [1, 2]), [0] ⊥ [2] | [1, 3]",
        &right,
        [&[0], &[1, 3], &[2]],
        true,
    )?;
    let across = after_step(&objects, &kernels, [0, 2])?;
    assert_displays(
        "control, g ≫ step(m at [0, 2]), [0] ⊥ [2, 3] | [1]",
        &across,
        [&[0], &[1], &[2, 3]],
        false,
    )?;
    Ok(())
}

/// For `g` and `m` of `step_model`: `g` displays `[0] ⊥ [2] | [1]`, and `g`
/// followed by the step of `m` at the wires `[0, 1]` displays
/// `[0, 3] ⊥ [2] | [1]` and `[0] ⊥ [2] | [1, 3]`. In the control `m` reads
/// the wires `[0, 2]` and `[0] ⊥ [2] | [1, 3]` is not displayed.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_left
#[test]
fn witness_displays_cond_indep_asym_box_step_sel3w_left() -> Result<()> {
    let (objects, kernels) = step_model()?;
    assert_displays("g, [0] ⊥ [2] | [1]", &kernels[0], [&[0], &[1], &[2]], true)?;
    let left = after_step(&objects, &kernels, [0, 1])?;
    assert_displays(
        "g ≫ step(m at [0, 1]), [0, 3] ⊥ [2] | [1]",
        &left,
        [&[0, 3], &[1], &[2]],
        true,
    )?;
    assert_displays(
        "g ≫ step(m at [0, 1]), [0] ⊥ [2] | [1, 3]",
        &left,
        [&[0], &[1, 3], &[2]],
        true,
    )?;
    let across = after_step(&objects, &kernels, [0, 2])?;
    assert_displays(
        "control, g ≫ step(m at [0, 2]), [0] ⊥ [2] | [1, 3]",
        &across,
        [&[0], &[1, 3], &[2]],
        false,
    )?;
    Ok(())
}

/// On the 79 pure blooms of `blooms`, each assignment of their wires to `x`,
/// `y`, `z` with `x` nonempty, `ins` in `y ∪ z` and `d_separates` `true`, and
/// each prefix of `box_order`, 9210 pairs, 1494 of them with a wire of `x`
/// and a wire of `y` among the wires of the prefix: every box of the prefix
/// has all its wires in `x ∪ z` or all of them in `y ∪ z`, and `interp` of
/// `initial` at the prefix displays the independence of its wires of `x` and
/// of `y` given those of `z`. The control is the collider at `x = [0]`,
/// `y = [1]`, `z = [2, 3]`: displayed at the prefix of 2 boxes, not displayed
/// at the prefix of 3.
/// THEOREM_MAP: CategoryTheory.GsDiagram.displaysCondIndepAsym_interpFrom_sel3W
#[test]
fn witness_displays_cond_indep_asym_interp_from_sel3w() -> Result<()> {
    let blooms = blooms()?;
    let (mut pairs, mut both) = (0_usize, 0_usize);
    for (d, objects, kernels) in &blooms {
        let order = d.box_order()?;
        let heads: Vec<(GsDiagram, Kernel<Exact>)> = (0..=order.len())
            .map(|i| {
                let head = initial(d, &order[..i]);
                let joint = head.interp(objects, kernels)?;
                Ok((head, joint))
            })
            .collect::<Result<_>>()?;
        for parts in partitions(&d.outs) {
            let [x, y, z] = &parts;
            if !is_asked(d, &parts) || !d.d_separates(x, y, z)? {
                continue;
            }
            for (i, (head, joint)) in heads.iter().enumerate() {
                let prefix = &order[..i];
                let stray = on_neither_side(d, prefix.iter().copied(), &parts);
                assert!(
                    stray.is_empty(),
                    "{d:?} at {}, prefix {prefix:?} of box_order: expected every box of the \
                     prefix on the side of x or of y, observed the boxes {stray:?} on neither side",
                    named(&parts)
                );
                let shown = displays(joint, &head.outs, &parts)?;
                assert!(
                    shown,
                    "{d:?} at {}, prefix {prefix:?} of box_order with the wires {:?}: expected \
                     is_cond_independent_asym true at their positions, observed {shown} on {}",
                    named(&parts),
                    head.outs,
                    show(joint)
                );
                pairs += 1;
                both += usize::from(
                    !positions(&head.outs, x).is_empty() && !positions(&head.outs, y).is_empty(),
                );
            }
        }
    }
    assert_eq!(
        (blooms.len(), pairs, both),
        (79, 9210, 1494),
        "(pure blooms, pairs of an assignment and a prefix, those with a wire of x and a wire \
         of y among the wires of the prefix): observed on the left, expected on the right"
    );

    let d = collider();
    let objects = objects(&[2, 3, 2, 2]);
    let kernels = graded_kernels(&d, &objects)?;
    let order = d.box_order()?;
    let parts = [vec![0], vec![1], vec![2, 3]];
    let at = |i: usize| {
        let head = initial(&d, &order[..i]);
        displays(&head.interp(&objects, &kernels)?, &head.outs, &parts)
    };
    assert_eq!(
        (at(2)?, at(3)?),
        (true, false),
        "control, collider at {}: is_cond_independent_asym at the prefixes of 2 and of 3 boxes \
         of box_order {order:?} observed on the left, expected on the right",
        named(&parts)
    );
    Ok(())
}

/// On the 79 pure blooms of `blooms` and each of the 4501 assignments of
/// their wires to `x`, `y`, `z` with `x` nonempty and `ins` in `y ∪ z`: at
/// each of the 1870 where `d_separates` is `true`, 822 of them with `y`
/// nonempty, `interp` displays the independence of the wires of `x` and of
/// `y` given those of `z`, at their positions in `outs`. The control is
/// `fork_input_bloom` at `x = [3, 4]`, `y = [0, 2]`, `z = [1]`: `d_separates`
/// is `true`, the wire `3` of `ins` is in `x`, and the independence is not
/// displayed.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsPureBloom.displaysCondIndepAsym_interp
#[test]
fn witness_is_pure_bloom_displays_cond_indep_asym_interp() -> Result<()> {
    let blooms = blooms()?;
    let (mut asked, mut separated, mut nonempty) = (0_usize, 0_usize, 0_usize);
    for (d, objects, kernels) in &blooms {
        let joint = d.interp(objects, kernels)?;
        for parts in partitions(&d.outs) {
            let [x, y, z] = &parts;
            if !is_asked(d, &parts) {
                continue;
            }
            asked += 1;
            if !d.d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            nonempty += usize::from(!y.is_empty());
            let shown = displays(&joint, &d.outs, &parts)?;
            assert!(
                shown,
                "{d:?} at {}, where d_separates is true: expected is_cond_independent_asym true \
                 at the positions in outs, observed {shown} on {}",
                named(&parts),
                show(&joint)
            );
        }
    }
    assert_eq!(
        (blooms.len(), asked, separated, nonempty),
        (79, 4501, 1870, 822),
        "(pure blooms, assignments with x nonempty and ins in y ∪ z, those with d_separates \
         true, those of them with y nonempty): observed on the left, expected on the right"
    );

    let d = fork_input_bloom();
    let objects = objects(&[2, 3, 2, 2, 3]);
    let kernels = graded_kernels(&d, &objects)?;
    let parts = [vec![3, 4], vec![0, 2], vec![1]];
    let [x, y, z] = &parts;
    let observed = (
        d.d_separates(x, y, z)?,
        d.ins.iter().any(|wire| x.contains(wire)),
        displays(&d.interp(&objects, &kernels)?, &d.outs, &parts)?,
    );
    assert_eq!(
        observed,
        (true, true, false),
        "control, forkInput with outs [0, 1, 2, 3, 4] at {}: (d_separates, a wire of ins in x, \
         is_cond_independent_asym) observed on the left, expected on the right",
        named(&parts)
    );
    Ok(())
}

/// For a diagram `d`: an object of 2 states for each wire, and for each box
/// the kernel `graded` from the tensor of the objects of its input wires to
/// that of its output wires at the shift of its number of inputs plus 1.
fn one_type(d: &GsDiagram) -> Result<(Vec<FinObj>, Vec<Kernel<Exact>>)> {
    let objects = objects(&vec![2; d.wires.len()]);
    let kernels = d
        .inp
        .iter()
        .zip(&d.out)
        .map(|(inp, out)| {
            graded(
                &tensor_over(&objects, inp)?,
                &tensor_over(&objects, out)?,
                inp.len() + 1,
            )
        })
        .collect::<Result<_>>()?;
    Ok((objects, kernels))
}

/// On the 76 DAG models of at most 4 wires, each a pure bloom, with the
/// objects and kernels of `one_type`: two boxes with the same number of
/// inputs have equal kernels, in 71 of the models; over the 4323 assignments
/// of their wires to `x`, `y`, `z` with `x` nonempty, at each of the 1803
/// where `d_separates` is `true`, 780 of them with `y` nonempty, `interp`
/// displays the independence of the wires of `x` and of `y` given those of
/// `z`, at their positions in `outs`. The control is the collider with
/// `one_type` at `x = [0]`, `y = [1]`, `z = [2, 3]`: the kernels of the boxes
/// `0` and `1` are equal, `d_separates` is `false` and the independence is
/// not displayed.
/// THEOREM_MAP: CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_dSeparates
#[test]
fn witness_compatible_displays_cond_indep_at_of_d_separates() -> Result<()> {
    let (mut models, mut shared) = (0_usize, 0_usize);
    let (mut asked, mut separated, mut nonempty) = (0_usize, 0_usize, 0_usize);
    for d in (0..=4).flat_map(dag_models) {
        let bloom = d.is_pure_bloom();
        assert!(
            bloom,
            "{d:?}: expected is_pure_bloom true, observed {bloom}"
        );
        let (objects, kernels) = one_type(&d)?;
        models += 1;
        let twins: Vec<(usize, usize)> = (0..d.inp.len())
            .flat_map(|a| (0..a).map(move |b| (a, b)))
            .filter(|&(a, b)| d.inp[a].len() == d.inp[b].len())
            .collect();
        for &(a, b) in &twins {
            assert_kernel(
                &format!("{d:?}: the kernel of the box {a} against that of the box {b}"),
                &kernels[a],
                &kernels[b],
            );
        }
        shared += usize::from(!twins.is_empty());
        let joint = d.interp(&objects, &kernels)?;
        for parts in partitions(&d.outs) {
            let [x, y, z] = &parts;
            if !is_asked(&d, &parts) {
                continue;
            }
            asked += 1;
            if !d.d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            nonempty += usize::from(!y.is_empty());
            let shown = displays(&joint, &d.outs, &parts)?;
            assert!(
                shown,
                "{d:?} with one kernel for each number of inputs, at {}, where d_separates is \
                 true: expected is_cond_independent_asym true at the positions in outs, observed \
                 {shown} on {}",
                named(&parts),
                show(&joint)
            );
        }
    }
    assert_eq!(
        (models, shared, asked, separated, nonempty),
        (76, 71, 4323, 1803, 780),
        "(DAG models, models with two boxes of one number of inputs, assignments with x \
         nonempty, those with d_separates true, those of them with y nonempty): observed on the \
         left, expected on the right"
    );

    let d = collider();
    let (objects, kernels) = one_type(&d)?;
    let parts = [vec![0], vec![1], vec![2, 3]];
    let [x, y, z] = &parts;
    let observed = (
        kernels[0] == kernels[1],
        d.d_separates(x, y, z)?,
        displays(&d.interp(&objects, &kernels)?, &d.outs, &parts)?,
    );
    assert_eq!(
        observed,
        (true, false, false),
        "control, collider with one kernel for each number of inputs, at {}: (the kernels of \
         the boxes 0 and 1 equal, d_separates, is_cond_independent_asym) observed on the left, \
         expected on the right",
        named(&parts)
    );
    Ok(())
}

/// For `one_box` on wires of 2, 3 and 2 states with the kernel `m` of
/// `graded_kernels`: `interp` displays `[2] ⊥ [] | [0, 1]`; `m` equals the
/// composite of its first marginal and `conditional(m)` on the wire `1`; and
/// `Kernel::select` of `interp` at the wires `[2, 1, 0]` equals
/// `cond_indep_asym_form(b, conditional(m))`, with `b` the `Kernel::select`
/// of `interp` at the wires `[1, 0]`; and `Kernel::select` of `interp` at the
/// wires `[1, 2]` equals `m`.
/// The control asks for `[2] ⊥ [0] | [1]`, which is not displayed.
/// THEOREM_MAP: CategoryTheory.MarkovCategory.displaysCondIndepAsym_interp_oneBox_iff
#[test]
fn witness_displays_cond_indep_asym_interp_one_box_iff() -> Result<()> {
    let d = one_box();
    let objects = objects(&[2, 3, 2]);
    let kernels = graded_kernels(&d, &objects)?;
    let joint = d.interp(&objects, &kernels)?;
    assert_displays(
        "interp(one_box), [2] ⊥ [] | [0, 1]",
        &joint,
        [&[2], &[0, 1], &[]],
        true,
    )?;

    let (m, fst, snd) = (&kernels[0], &objects[1], &objects[2]);
    let g = conditional(m, fst, snd)?;
    assert_kernel(
        "m of one_box: Δ ≫ (marginalFst m ▷ [0]) ≫ (Δ ▷ [0]) ≫ α ≫ ([1] ◁ conditional(m))",
        &conditional_composite(m, fst, snd, &g)?,
        m,
    );

    let b = joint.select(&[1, 0])?;
    assert_kernel(
        "interp(one_box).select([2, 1, 0]) against cond_indep_asym_form(b, conditional(m)), with \
         b = interp(one_box).select([1, 0])",
        &joint.select(&[2, 1, 0])?,
        &cond_indep_asym_form(&b, &g)?,
    );
    assert_kernel(
        "interp(one_box).select([1, 2]) against m",
        &joint.select(&[1, 2])?,
        m,
    );

    assert_displays(
        "control, interp(one_box), [2] ⊥ [0] | [1]",
        &joint,
        [&[2], &[1], &[0]],
        false,
    )?;
    Ok(())
}

/// Box `0` from the global input `0` to the wires `1`, `2`, box `1` from `1`
/// to `3`, box `2` from `2` to `4` and box `3` from `3`, `4` to `5`, with the
/// global outputs `[5, 3, 1, 0, 2, 4]`.
fn split() -> GsDiagram {
    GsDiagram {
        wires: (0..6).collect(),
        boxes: (0..4).collect(),
        inp: vec![vec![0], vec![1], vec![2], vec![3, 4]],
        out: vec![vec![1, 2], vec![3], vec![4], vec![5]],
        ins: vec![0],
        outs: vec![5, 3, 1, 0, 2, 4],
    }
}

/// `split` with the objects and kernels of `one_type`.
fn split_model() -> Result<Model> {
    let d = split();
    let (objects, kernels) = one_type(&d)?;
    Ok((d, objects, kernels))
}

/// `split` with the global outputs `[5, 3, 0, 2, 4]`; panics when it is no
/// causal model or a pure bloom.
fn hidden_split() -> GsDiagram {
    let d = GsDiagram {
        outs: vec![5, 3, 0, 2, 4],
        ..split()
    };
    assert_eq!(
        (d.is_causal_model(), d.is_pure_bloom()),
        (true, false),
        "split with outs [5, 3, 0, 2, 4]: (is_causal_model, is_pure_bloom) observed on the left, \
         expected on the right"
    );
    d
}

/// Asserts that `interp` of `hidden_split` with `objects` and `kernels`
/// displays the independence of the wires of `x` and of `y` given those of
/// `z`, at their positions in `outs`, at each of the 78 assignments of the
/// global outputs to `x`, `y`, `z` or none with `x` nonempty, `0` in `y ∪ z`
/// and `d_separates` `true`, of 350 with `x` nonempty and `0` in `y ∪ z`; that
/// `y` is nonempty in 13 of the 78; and that `marginal(x ∪ y ∪ z)` has fewer
/// boxes than the model in 5 of those.
#[track_caller]
fn assert_hidden_split(objects: &[FinObj], kernels: &[Kernel<Exact>]) -> Result<()> {
    let d = hidden_split();
    let joint = d.interp(objects, kernels)?;
    let (mut asked, mut separated) = (0_usize, 0_usize);
    let (mut nonempty, mut eliminated) = (0_usize, 0_usize);
    for parts in assignments(&d.outs) {
        let [x, y, z] = &parts;
        if !is_asked(&d, &parts) {
            continue;
        }
        asked += 1;
        if !d.d_separates(x, y, z)? {
            continue;
        }
        separated += 1;
        if !y.is_empty() {
            nonempty += 1;
            let left = d.marginal(&parts.concat()).boxes.len();
            eliminated += usize::from(left < d.boxes.len());
        }
        let shown = displays(&joint, &d.outs, &parts)?;
        assert!(
            shown,
            "split with outs [5, 3, 0, 2, 4] at {}, where d_separates is true: expected \
             is_cond_independent_asym true at the positions in outs, observed {shown} on {}",
            named(&parts),
            show(&joint)
        );
    }
    assert_eq!(
        (asked, separated, nonempty, eliminated),
        (350, 78, 13, 5),
        "split with outs [5, 3, 0, 2, 4]: (assignments with x nonempty and ins in y ∪ z, those \
         with d_separates true, those of them with y nonempty, those of them with a box \
         eliminated) observed on the left, expected on the right"
    );
    Ok(())
}

/// The 80 models: those of `blooms` other than `one_box`, `fork_input` on
/// wires of 2, 3, 2, 2, 3 states with `graded_kernels`, and `split_model`;
/// panics when one of them is no causal model.
fn causal_models() -> Result<Vec<Model>> {
    let mut models = blooms()?;
    models.retain(|(d, _, _)| *d != one_box());
    let d = fork_input();
    let objects = objects(&[2, 3, 2, 2, 3]);
    let kernels = graded_kernels(&d, &objects)?;
    models.push((d, objects, kernels));
    models.push(split_model()?);
    for (d, _, _) in &models {
        let causal = d.is_causal_model();
        assert!(
            causal,
            "{d:?}: expected is_causal_model true, observed {causal}"
        );
    }
    Ok(models)
}

/// Every sublist of `outs`, each in the order of `outs`.
fn sublists(outs: &[usize]) -> Vec<Vec<usize>> {
    outs.iter().fold(vec![Vec::new()], |lists, &wire| {
        lists
            .into_iter()
            .flat_map(|list| {
                let mut longer = list.clone();
                longer.push(wire);
                [list, longer]
            })
            .collect()
    })
}

/// Every assignment of the wires of `outs` to `x`, `y`, `z` or none, as
/// `[x, y, z]`, each list in the order of `outs`.
fn assignments(outs: &[usize]) -> Vec<[Vec<usize>; 3]> {
    sublists(outs)
        .iter()
        .flat_map(|kept| partitions(kept))
        .collect()
}

/// The position in `outs` of each wire of `wires`, in the order of `wires`,
/// for `wires` a list of wires of `outs`.
fn positions_in_order(outs: &[usize], wires: &[usize]) -> Vec<usize> {
    wires
        .iter()
        .map(|wire| {
            outs.iter()
                .position(|other| other == wire)
                .expect("invariant: each wire asked is in outs")
        })
        .collect()
}

/// `d` with every wire a global output, in increasing order.
fn bloom(d: &GsDiagram) -> GsDiagram {
    GsDiagram {
        outs: d.wires.iter().copied().collect(),
        ..d.clone()
    }
}

/// The wires of `d` with a `u_path` from a wire of `x` in `d.cut(z)`,
/// increasing.
fn joined_to(d: &GsDiagram, x: &[usize], z: &[usize]) -> Vec<usize> {
    let cut = d.cut(z);
    d.wires
        .iter()
        .copied()
        .filter(|&wire| x.iter().any(|&from| cut.u_path(from, wire)))
        .collect()
}

/// On the 80 models of `causal_models` and each sublist `keep` of `outs`,
/// 1227 pairs: `interp` of `marginal(keep)` equals `Kernel::select` of
/// `interp` at the positions of `keep` in `outs`. The marginal has fewer boxes
/// than the model in 840 pairs, 761 of them with `keep` nonempty. In the
/// control, the 64 pairs of `split`, the selection at the wires of `keep` in
/// increasing order differs from `interp` of the marginal in 49.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interp_restrict
#[test]
fn witness_interp_restrict() -> Result<()> {
    let models = causal_models()?;
    let (mut pairs, mut eliminated, mut nonempty) = (0_usize, 0_usize, 0_usize);
    for (d, objects, kernels) in &models {
        let joint = d.interp(objects, kernels)?;
        for keep in sublists(&d.outs) {
            let marginal = d.marginal(&keep);
            assert_kernel(
                &format!(
                    "{d:?}, keep = {keep:?}: interp of the marginal against interp selected at keep"
                ),
                &marginal.interp(objects, kernels)?,
                &joint.select(&positions_in_order(&d.outs, &keep))?,
            );
            pairs += 1;
            if marginal.boxes.len() < d.boxes.len() {
                eliminated += 1;
                nonempty += usize::from(!keep.is_empty());
            }
        }
    }
    assert_eq!(
        (models.len(), pairs, eliminated, nonempty),
        (80, 1227, 840, 761),
        "(causal models, pairs of a model and a sublist keep of outs, those with a box \
         eliminated, those of them with keep nonempty): observed on the left, expected on the \
         right"
    );

    let (d, objects, kernels) = split_model()?;
    let joint = d.interp(&objects, &kernels)?;
    let (mut pairs, mut differs) = (0_usize, 0_usize);
    for keep in sublists(&d.outs) {
        let mut increasing = keep.clone();
        increasing.sort_unstable();
        let selected = joint.select(&positions_in_order(&d.outs, &increasing))?;
        pairs += 1;
        differs += usize::from(selected != d.marginal(&keep).interp(&objects, &kernels)?);
    }
    assert_eq!(
        (pairs, differs),
        (64, 49),
        "control, split: (sublists keep of outs, those where interp selected at the wires of \
         keep in increasing order differs from interp of the marginal) observed on the left, \
         expected on the right"
    );
    Ok(())
}

/// On the 80 models of `causal_models` and each sublist `keep` of `outs`,
/// 1227 pairs, with `ψ = marginal(keep)`: `bloom(ψ)` is a pure bloom, and
/// `Kernel::select` of its `interp` at the positions of the wires of `ψ.outs`,
/// in that order, equals `interp` of `ψ`. `ψ` is no pure bloom in 646 pairs,
/// 642 of them with `keep` nonempty. In the control, the 64 pairs of `split`,
/// the selection at the wires of `ψ.outs` in increasing order differs from
/// `interp` of `ψ` in 49.
/// THEOREM_MAP: CategoryTheory.GsDiagram.interp_outs_comp_posSel
#[test]
fn witness_interp_outs_comp_pos_sel() -> Result<()> {
    let models = causal_models()?;
    let (mut pairs, mut latent, mut nonempty) = (0_usize, 0_usize, 0_usize);
    for (d, objects, kernels) in &models {
        for keep in sublists(&d.outs) {
            let marginal = d.marginal(&keep);
            let full = bloom(&marginal);
            let pure = full.is_pure_bloom();
            assert!(
                pure,
                "{d:?}, keep = {keep:?}: expected is_pure_bloom true on the marginal with every \
                 wire a global output, observed {pure}"
            );
            assert_kernel(
                &format!(
                    "{d:?}, keep = {keep:?}: interp of the marginal with every wire a global \
                     output, selected at the outs of the marginal, against interp of the marginal"
                ),
                &full
                    .interp(objects, kernels)?
                    .select(&positions_in_order(&full.outs, &marginal.outs))?,
                &marginal.interp(objects, kernels)?,
            );
            pairs += 1;
            if !marginal.is_pure_bloom() {
                latent += 1;
                nonempty += usize::from(!keep.is_empty());
            }
        }
    }
    assert_eq!(
        (models.len(), pairs, latent, nonempty),
        (80, 1227, 646, 642),
        "(causal models, pairs of a model and a sublist keep of outs, those where the marginal \
         is no pure bloom, those of them with keep nonempty): observed on the left, expected on \
         the right"
    );

    let (d, objects, kernels) = split_model()?;
    let (mut pairs, mut differs) = (0_usize, 0_usize);
    for keep in sublists(&d.outs) {
        let marginal = d.marginal(&keep);
        let full = bloom(&marginal);
        let selected = full
            .interp(&objects, &kernels)?
            .select(&positions(&full.outs, &marginal.outs))?;
        pairs += 1;
        differs += usize::from(selected != marginal.interp(&objects, &kernels)?);
    }
    assert_eq!(
        (pairs, differs),
        (64, 49),
        "control, split: (sublists keep of outs, those where the selection at the outs of the \
         marginal in increasing order differs from interp of the marginal) observed on the left, \
         expected on the right"
    );
    Ok(())
}

/// On the 80 models of `causal_models` and each of the 22565 assignments of
/// their global outputs to `x`, `y`, `z` or none, with
/// `ψ = bloom(marginal(x ∪ y ∪ z))`: at each of the 14247 where `d_separates`
/// is `true`, the wires `x2` of `joined_to(ψ, x, z)` hold `x`, the wires `y2`
/// of `ψ` outside `x2` and `z` hold `y`, and `d_separates` of `ψ` is `true` at
/// `x2`, `y2`, `z`; `x` and `y` are both nonempty in 2362 of them, and `x2` or
/// `y2` is longer than `x` or `y` in 698 of those. The controls are the
/// collider at `x = [0]`, `y = [1]`: at `z = [3]`, `d_separates` is `false`
/// and `x2` is `[0, 1, 2]`; at `z = []`, `d_separates` is `true` and
/// `joined_to` of `bloom` of the collider is `[0, 1, 2, 3]`, and `x2` is
/// `[0]`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsCausalModel.exists_tripartition
#[test]
fn witness_is_causal_model_exists_tripartition() -> Result<()> {
    let models = causal_models()?;
    let (mut asked, mut separated) = (0_usize, 0_usize);
    let (mut both, mut longer) = (0_usize, 0_usize);
    for (d, _, _) in &models {
        for parts in assignments(&d.outs) {
            let [x, y, z] = &parts;
            asked += 1;
            if !d.d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            let full = bloom(&d.marginal(&parts.concat()));
            let x2 = joined_to(&full, x, z);
            let y2: Vec<usize> = full
                .wires
                .iter()
                .copied()
                .filter(|wire| !x2.contains(wire) && !z.contains(wire))
                .collect();
            let observed = (
                x.iter().all(|wire| x2.contains(wire)),
                y.iter().all(|wire| y2.contains(wire)),
                full.d_separates(&x2, &y2, z)?,
            );
            assert_eq!(
                observed,
                (true, true, true),
                "{d:?} at {}, where d_separates is true, with x2 = {x2:?} and y2 = {y2:?}: (x in \
                 x2, y in y2, d_separates of the marginal with every wire a global output at x2, \
                 y2, z) observed on the left, expected on the right",
                named(&parts)
            );
            if !x.is_empty() && !y.is_empty() {
                both += 1;
                longer += usize::from(x2.len() > x.len() || y2.len() > y.len());
            }
        }
    }
    assert_eq!(
        (models.len(), asked, separated, both, longer),
        (80, 22565, 14247, 2362, 698),
        "(causal models, assignments, those with d_separates true, those of them with x and y \
         nonempty, those of them with x2 longer than x or y2 longer than y): observed on the \
         left, expected on the right"
    );

    let d = collider();
    let observed = (
        d.d_separates(&[0], &[1], &[3])?,
        joined_to(&bloom(&d.marginal(&[0, 1, 3])), &[0], &[3]),
    );
    assert_eq!(
        observed,
        (false, vec![0, 1, 2]),
        "control, collider at x = [0], y = [1], z = [3]: (d_separates, x2) observed on the left, \
         expected on the right"
    );
    let observed = (
        d.d_separates(&[0], &[1], &[])?,
        joined_to(&bloom(&d), &[0], &[]),
        joined_to(&bloom(&d.marginal(&[0, 1])), &[0], &[]),
    );
    assert_eq!(
        observed,
        (true, vec![0, 1, 2, 3], vec![0]),
        "control, collider at x = [0], y = [1], z = []: (d_separates, the wires joined to x with \
         no marginal taken, x2) observed on the left, expected on the right"
    );
    Ok(())
}

/// On the 80 models of `causal_models` and each of the 13497 assignments of
/// their global outputs to `x`, `y`, `z` or none with `x` nonempty and `ins`
/// in `y ∪ z`: at each of the 6727 where `d_separates` is `true`, `interp`
/// displays the independence of the wires of `x` and of `y` given those of
/// `z`, at their positions in `outs`; `y` is nonempty in 2109 of them, and
/// `marginal(x ∪ y ∪ z)` has fewer boxes than the model in 850 of those. On
/// `hidden_split`, where the wire `1` is no global output, with
/// `graded_kernels` on wires of 2 states, the same holds at each of the 78 of
/// 350 such assignments where `d_separates` is `true`; `y` is nonempty in 13
/// of them, with a box eliminated in 5 of those. The controls are the collider
/// at `x = [0]`, `y = [1]`, where `d_separates` and the independence are both
/// `true` at `z = []` and both `false` at `z = [3]`; `fork_input` at
/// `x = [4]`, `y = [0]`, `z = [1]`, where the wire `3` of `ins` is not in
/// `y ∪ z`, `d_separates` is `true` and the independence is not displayed; and
/// the fork with `outs = [0, 2]` at `x = [0]`, `y = [2]`, `z = []`, where both
/// are `false`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.IsCausalModel.displaysCondIndepAsym_interp
#[test]
fn witness_is_causal_model_displays_cond_indep_asym_interp() -> Result<()> {
    let models = causal_models()?;
    let (mut asked, mut separated) = (0_usize, 0_usize);
    let (mut nonempty, mut eliminated) = (0_usize, 0_usize);
    for (d, objects, kernels) in &models {
        let joint = d.interp(objects, kernels)?;
        for parts in assignments(&d.outs) {
            let [x, y, z] = &parts;
            if !is_asked(d, &parts) {
                continue;
            }
            asked += 1;
            if !d.d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            if !y.is_empty() {
                nonempty += 1;
                let left = d.marginal(&parts.concat()).boxes.len();
                eliminated += usize::from(left < d.boxes.len());
            }
            let shown = displays(&joint, &d.outs, &parts)?;
            assert!(
                shown,
                "{d:?} at {}, where d_separates is true: expected is_cond_independent_asym true \
                 at the positions in outs, observed {shown} on {}",
                named(&parts),
                show(&joint)
            );
        }
    }
    assert_eq!(
        (models.len(), asked, separated, nonempty, eliminated),
        (80, 13497, 6727, 2109, 850),
        "(causal models, assignments with x nonempty and ins in y ∪ z, those with d_separates \
         true, those of them with y nonempty, those of them with a box eliminated): observed on \
         the left, expected on the right"
    );

    let two_states = objects(&[2; 6]);
    assert_hidden_split(&two_states, &graded_kernels(&hidden_split(), &two_states)?)?;

    let controls = [
        (
            "collider",
            collider(),
            objects(&[2, 3, 2, 2]),
            [vec![0], vec![1], vec![]],
            (true, true, true),
        ),
        (
            "collider",
            collider(),
            objects(&[2, 3, 2, 2]),
            [vec![0], vec![1], vec![3]],
            (true, false, false),
        ),
        (
            "forkInput",
            fork_input(),
            objects(&[2, 3, 2, 2, 3]),
            [vec![4], vec![0], vec![1]],
            (false, true, false),
        ),
        (
            "fork with outs [0, 2]",
            GsDiagram {
                outs: vec![0, 2],
                ..fork()
            },
            objects(&[2, 3, 2]),
            [vec![0], vec![2], vec![]],
            (true, false, false),
        ),
    ];
    for (name, d, objects, parts, expected) in &controls {
        let kernels = graded_kernels(d, objects)?;
        let [x, y, z] = parts;
        let observed = (
            is_asked(d, parts),
            d.d_separates(x, y, z)?,
            displays(&d.interp(objects, &kernels)?, &d.outs, parts)?,
        );
        assert_eq!(
            observed,
            *expected,
            "control, {name} at {}: (x nonempty and ins in y ∪ z, d_separates, \
             is_cond_independent_asym) observed on the left, expected on the right",
            named(parts)
        );
    }
    Ok(())
}

/// On `split` with the objects and kernels of `one_type`, where the boxes `1`
/// and `2` have one kernel and the wire `0` is a global input, and each of the
/// 1562 assignments of its global outputs to `x`, `y`, `z` or none with `x`
/// nonempty and `0` in `y ∪ z`: at each of the 304 where `d_separates` is
/// `true`, `interp` displays the independence of the wires of `x` and of `y`
/// given those of `z`, at their positions in `outs`; `y` is nonempty in 93 of
/// them, and `marginal(x ∪ y ∪ z)` is without the box `3` in 37 of those. At
/// `x = [3]`, `y = [0, 4]`, `d_separates` and the independence are both `true`
/// at `z = [1, 2]`, and in the controls `z = [1, 2, 5]` and `z = [2]` both are
/// `false`. On `hidden_split`, where the wire `1` is no global output, with the
/// objects and kernels of `one_type`, the independence is displayed at each of
/// the 78 of 350 such assignments where `d_separates` is `true`; `y` is
/// nonempty in 13 of them, with a box eliminated in 5 of those.
/// THEOREM_MAP: CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_isCausalModel
#[test]
fn witness_compatible_displays_cond_indep_at_of_is_causal_model() -> Result<()> {
    let (d, objects, kernels) = split_model()?;
    assert_kernel(
        "split: the kernel of the box 1 against that of the box 2",
        &kernels[1],
        &kernels[2],
    );
    let joint = d.interp(&objects, &kernels)?;
    let (mut asked, mut separated) = (0_usize, 0_usize);
    let (mut nonempty, mut eliminated) = (0_usize, 0_usize);
    for parts in assignments(&d.outs) {
        let [x, y, z] = &parts;
        if !is_asked(&d, &parts) {
            continue;
        }
        asked += 1;
        if !d.d_separates(x, y, z)? {
            continue;
        }
        separated += 1;
        if !y.is_empty() {
            nonempty += 1;
            eliminated += usize::from(!d.marginal(&parts.concat()).boxes.contains(&3));
        }
        let shown = displays(&joint, &d.outs, &parts)?;
        assert!(
            shown,
            "split at {}, where d_separates is true: expected is_cond_independent_asym true at \
             the positions in outs, observed {shown} on {}",
            named(&parts),
            show(&joint)
        );
    }
    assert_eq!(
        (asked, separated, nonempty, eliminated),
        (1562, 304, 93, 37),
        "split: (assignments with x nonempty and ins in y ∪ z, those with d_separates true, \
         those of them with y nonempty, those of them with the box 3 eliminated) observed on the \
         left, expected on the right"
    );

    for (z, expected) in [
        (vec![1, 2], (true, true)),
        (vec![1, 2, 5], (false, false)),
        (vec![2], (false, false)),
    ] {
        let parts = [vec![3], vec![0, 4], z];
        let [x, y, z] = &parts;
        let observed = (d.d_separates(x, y, z)?, displays(&joint, &d.outs, &parts)?);
        assert_eq!(
            observed,
            expected,
            "split at {}: (d_separates, is_cond_independent_asym) observed on the left, expected \
             on the right",
            named(&parts)
        );
    }

    let (objects, kernels) = one_type(&hidden_split())?;
    assert_hidden_split(&objects, &kernels)?;
    Ok(())
}

/// On the 76 DAG models of at most 4 wires, on wires of 2, 3, 2, 2 states with
/// `graded_kernels`, and each of the 7188 assignments of their wires to `x`,
/// `y`, `z` or none with `x` and `y` nonempty: at each of the 1902 where
/// `classical_d_separates` is `true`, `is_cond_independent_state` of `interp`
/// is `true` at the positions of `x`, `z`, `y` in `outs`. The control is
/// `[] → [0]`, `[0] → [1]`, `[0] → [2]` at `x = [1]`, `y = [2]`, `z = []`:
/// both are `false`.
/// THEOREM_MAP: CategoryTheory.GsDiagram.ClassicalDSeparates.displaysCondIndepState_interp
#[test]
fn witness_classical_d_separates_displays_cond_indep_state_interp() -> Result<()> {
    let independent = |joint: &Kernel<Exact>, outs: &[usize], [x, y, z]: &[Vec<usize>; 3]| {
        is_cond_independent_state(
            joint,
            &positions(outs, x),
            &positions(outs, z),
            &positions(outs, y),
        )
    };
    let (mut models, mut asked, mut separated) = (0_usize, 0_usize, 0_usize);
    for d in (0..=4).flat_map(dag_models) {
        models += 1;
        let objects = objects(&[2, 3, 2, 2][..d.wires.len()]);
        let joint = d.interp(&objects, &graded_kernels(&d, &objects)?)?;
        for parts in assignments(&d.outs) {
            let [x, y, z] = &parts;
            if x.is_empty() || y.is_empty() {
                continue;
            }
            asked += 1;
            if !d.classical_d_separates(x, y, z)? {
                continue;
            }
            separated += 1;
            let shown = independent(&joint, &d.outs, &parts)?;
            assert!(
                shown,
                "{d:?} at {}, where classical_d_separates is true: expected \
                 is_cond_independent_state true at the positions in outs, observed {shown} on {}",
                named(&parts),
                show(&joint)
            );
        }
    }
    assert_eq!(
        (models, asked, separated),
        (76, 7188, 1902),
        "(DAG models, assignments with x and y nonempty, those with classical_d_separates true): \
         observed on the left, expected on the right"
    );

    let d = GsDiagram {
        wires: (0..3).collect(),
        boxes: (0..3).collect(),
        inp: vec![vec![], vec![0], vec![0]],
        out: vec![vec![0], vec![1], vec![2]],
        ins: vec![],
        outs: vec![0, 1, 2],
    };
    let objects = objects(&[2, 3, 2]);
    let joint = d.interp(&objects, &graded_kernels(&d, &objects)?)?;
    let parts = [vec![1], vec![2], vec![]];
    let [x, y, z] = &parts;
    let observed = (
        d.classical_d_separates(x, y, z)?,
        independent(&joint, &d.outs, &parts)?,
    );
    assert_eq!(
        observed,
        (false, false),
        "control, [] → [0], [0] → [1], [0] → [2] at {}: (classical_d_separates, \
         is_cond_independent_state) observed on the left, expected on the right",
        named(&parts)
    );
    Ok(())
}

/// For the fork `[] → [1]`, `[1] → [0]`, `[1] → [2]` with `outs = [0, 2]`, the
/// fair coin and two identities on wires of 2 states, at `x = [0]`,
/// `y = [2]`, `z = [1]`: it is a causal model, `x` is nonempty and `ins` is in
/// `y ∪ z`, `marginal([0, 1, 2]).cut([1])` has no `u_path` from `0` to `2`, and
/// `interp` does not display the independence of `[0]` and `[2]` given
/// nothing; `d_separates` returns `Error::NotAnOutput` with the wire `1`. The
/// control is the fork with `outs = [0, 1, 2]`: `d_separates` is `true` and
/// the independence of `[0]` and `[2]` given `[1]` is displayed.
/// THEOREM_MAP: FinStoch.exists_dSeparates_not_displaysCondIndepAsym_interp
#[test]
fn witness_exists_d_separates_not_displays_cond_indep_asym_interp() -> Result<()> {
    let objects = objects(&[2; 3]);
    let two = &objects[0];
    let kernels = [
        Kernel::state(two.clone(), vec![r(1, 2), r(1, 2)])?,
        Kernel::identity(two)?,
        Kernel::identity(two)?,
    ];
    let parts = [vec![0], vec![2], vec![1]];
    let [x, y, z] = &parts;

    let hidden = GsDiagram {
        outs: vec![0, 2],
        ..fork()
    };
    let observed = (
        hidden.is_causal_model(),
        is_asked(&hidden, &parts),
        hidden.marginal(&[0, 1, 2]).cut(z).u_path(0, 2),
        is_cond_independent_asym(&hidden.interp(&objects, &kernels)?, &[0], &[], &[1])?,
    );
    assert_eq!(
        observed,
        (true, true, false, false),
        "fork with outs [0, 2] at {}: (is_causal_model, x nonempty and ins in y ∪ z, u_path from \
         0 to 2 in the cut of the marginal, is_cond_independent_asym of [0] and [2] given \
         nothing) observed on the left, expected on the right",
        named(&parts)
    );
    let refused = hidden.d_separates(x, y, z);
    assert!(
        matches!(refused, Err(Error::NotAnOutput { wire: 1 })),
        "fork with outs [0, 2] at {}: expected d_separates Err(NotAnOutput {{ wire: 1 }}), \
         observed {refused:?}",
        named(&parts)
    );

    let seen = fork();
    let observed = (
        seen.d_separates(x, y, z)?,
        displays(&seen.interp(&objects, &kernels)?, &seen.outs, &parts)?,
    );
    assert_eq!(
        observed,
        (true, true),
        "control, fork with outs [0, 1, 2] at {}: (d_separates, is_cond_independent_asym) \
         observed on the left, expected on the right",
        named(&parts)
    );
    Ok(())
}
