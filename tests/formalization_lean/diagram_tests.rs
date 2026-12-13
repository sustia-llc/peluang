//! Witnesses of the diagram theorems of `Peluang.Diagram.Basic` and
//! `Peluang.Diagram.DSeparation` on the four models of Fritz–Klingler,
//! Example 25, each with a control computed from the public pieces of a
//! shorter computation.

use std::collections::BTreeSet;

use peluang::diagram::GsDiagram;
use peluang::error::{Error, Result};

/// A diagram from its six fields.
fn diagram(
    wires: &[usize],
    boxes: &[usize],
    inp: &[&[usize]],
    out: &[&[usize]],
    ins: &[usize],
    outs: &[usize],
) -> GsDiagram {
    GsDiagram {
        wires: wires.iter().copied().collect(),
        boxes: boxes.iter().copied().collect(),
        inp: inp.iter().map(|list| list.to_vec()).collect(),
        out: out.iter().map(|list| list.to_vec()).collect(),
        ins: ins.to_vec(),
        outs: outs.to_vec(),
    }
}

/// Example 25 (i), fork: wires `X = 0`, `Z = 1`, `Y = 2`.
fn fork() -> GsDiagram {
    diagram(
        &[0, 1, 2],
        &[0, 1, 2],
        &[&[], &[1], &[1]],
        &[&[1], &[0], &[2]],
        &[],
        &[0, 1, 2],
    )
}

/// Example 25 (ii), chain: wires `X = 0`, `Z = 1`, `Y = 2`.
fn chain() -> GsDiagram {
    diagram(
        &[0, 1, 2],
        &[0, 1, 2],
        &[&[], &[0], &[1]],
        &[&[0], &[1], &[2]],
        &[],
        &[0, 1, 2],
    )
}

/// Example 25 (iii), collider: wires `X = 0`, `Y = 1`, `W = 2`, `Z = 3`.
fn collider() -> GsDiagram {
    diagram(
        &[0, 1, 2, 3],
        &[0, 1, 2, 3],
        &[&[], &[], &[0, 1], &[2]],
        &[&[0], &[1], &[2], &[3]],
        &[],
        &[0, 2, 3, 1],
    )
}

/// Example 25 (iv): the fork with a box `A → W`, wires `X = 0`, `Z = 1`,
/// `Y = 2`, `A = 3`, `W = 4`.
fn fork_input() -> GsDiagram {
    diagram(
        &[0, 1, 2, 3, 4],
        &[0, 1, 2, 3],
        &[&[], &[1], &[1], &[3]],
        &[&[1], &[0], &[2], &[4]],
        &[3],
        &[0, 1, 2, 4],
    )
}

/// The four models with their names.
fn models() -> [(&'static str, GsDiagram); 4] {
    [
        ("fork", fork()),
        ("chain", chain()),
        ("collider", collider()),
        ("forkInput", fork_input()),
    ]
}

/// `d` with `outs` reduced to the wires of `keep`, in their order.
fn with_outs(d: &GsDiagram, keep: &[usize]) -> GsDiagram {
    let mut kept = d.clone();
    kept.outs.retain(|wire| keep.contains(wire));
    kept
}

/// Every sublist of `list`, in its order.
fn sublists(list: &[usize]) -> Vec<Vec<usize>> {
    (0..1_usize << list.len())
        .map(|mask| {
            list.iter()
                .enumerate()
                .filter(|(i, _)| mask >> i & 1 == 1)
                .map(|(_, &wire)| wire)
                .collect()
        })
        .collect()
}

/// `d_separates(x, y, z)` on `d`, as `Ok`, naming `call`.
fn d_sep(call: &str, d: &GsDiagram, x: &[usize], y: &[usize], z: &[usize]) -> bool {
    match d.d_separates(x, y, z) {
        Ok(answer) => answer,
        Err(e) => {
            panic!("{call}.d_separates({x:?}, {y:?}, {z:?}): expected Ok, observed Err({e:?})")
        }
    }
}

/// A case of Example 25: name, model, `x`, `y`, `z`, the page's answer.
type Case = (
    &'static str,
    GsDiagram,
    Vec<usize>,
    Vec<usize>,
    Vec<usize>,
    bool,
);

/// The seven cases of Example 25.
fn example_25() -> [Case; 7] {
    [
        ("fork", fork(), vec![0], vec![2], vec![1], true),
        ("chain", chain(), vec![0], vec![2], vec![1], true),
        ("collider {Z}", collider(), vec![0], vec![1], vec![3], false),
        ("collider {W}", collider(), vec![0], vec![1], vec![2], false),
        (
            "collider {W, Z}",
            collider(),
            vec![0],
            vec![1],
            vec![2, 3],
            false,
        ),
        ("collider ∅", collider(), vec![0], vec![1], vec![], true),
        ("forkInput", fork_input(), vec![0], vec![2], vec![1], true),
    ]
}

/// Whether `c` is reachable from `a` by one or more arrows of the boxes of
/// `d`, an arrow being a box with the source among its inputs and the target
/// among its outputs.
fn directed_reach(d: &GsDiagram, a: usize, c: usize) -> bool {
    let mut seen = BTreeSet::new();
    let mut stack = vec![a];
    while let Some(from) = stack.pop() {
        for &b in &d.boxes {
            if !d.inp[b].contains(&from) {
                continue;
            }
            for &to in &d.out[b] {
                if to == c {
                    return true;
                }
                if seen.insert(to) {
                    stack.push(to);
                }
            }
        }
    }
    false
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.isNormalized_normalize
#[test]
fn witness_is_normalized_normalize() -> Result<()> {
    let input = with_outs(&collider(), &[0, 1]);
    let got = input.normalize();
    let expected = diagram(
        &[0, 1],
        &[0, 1],
        &[&[], &[], &[0, 1], &[2]],
        &[&[0], &[1], &[2], &[3]],
        &[],
        &[0, 1],
    );
    assert_eq!(
        got, expected,
        "collider with outs [0, 1]: normalize observed on the left, expected on the right"
    );
    let eliminable: Vec<usize> = got
        .boxes
        .iter()
        .copied()
        .filter(|&b| got.is_eliminable(b))
        .collect();
    assert!(
        got.is_normalized() && eliminable.is_empty(),
        "collider with outs [0, 1]: expected normalize to have no eliminable box, observed \
         eliminable boxes {eliminable:?}"
    );
    for (name, d) in [
        ("fork, outs [1]", with_outs(&fork(), &[1])),
        ("chain, outs [0]", with_outs(&chain(), &[0])),
        ("forkInput, outs []", with_outs(&fork_input(), &[])),
        ("collider, outs [3]", with_outs(&collider(), &[3])),
    ] {
        let n = d.normalize();
        assert!(
            n.is_normalized(),
            "{name}: expected normalize to be normalized, observed {n:?}"
        );
    }
    let one_step: BTreeSet<usize> = input
        .boxes
        .iter()
        .copied()
        .filter(|&b| !input.is_eliminable(b))
        .collect();
    let control = GsDiagram {
        wires: [0, 1, 2].into(),
        boxes: one_step.clone(),
        ..input.clone()
    };
    assert!(
        one_step == BTreeSet::from([0, 1, 2]) && !control.is_normalized(),
        "control, one step: expected boxes {{0, 1, 2}} with box 2 eliminable, observed boxes \
         {one_step:?}, is_normalized {}",
        control.is_normalized()
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.normalize_of_isNormalized
#[test]
fn witness_normalize_of_is_normalized() -> Result<()> {
    let mut inputs: Vec<(String, GsDiagram)> = models()
        .into_iter()
        .map(|(name, d)| (name.to_owned(), d))
        .collect();
    inputs.push(("fork, outs [0, 2]".to_owned(), with_outs(&fork(), &[0, 2])));
    inputs.push((
        "chain, outs [0, 2]".to_owned(),
        with_outs(&chain(), &[0, 2]),
    ));
    inputs.push((
        "forkInput, outs [0, 2, 4]".to_owned(),
        with_outs(&fork_input(), &[0, 2, 4]),
    ));
    for (name, d) in &inputs {
        assert!(
            d.is_normalized(),
            "{name}: expected a normalized input, observed {d:?}"
        );
        let got = d.normalize();
        assert_eq!(
            &got, d,
            "{name}: normalize observed on the left, the input on the right"
        );
    }
    let effect = diagram(
        &[0, 1, 2],
        &[0, 1, 2, 3],
        &[&[], &[1], &[1], &[2]],
        &[&[1], &[0], &[2], &[]],
        &[],
        &[0, 1, 2],
    );
    let got = effect.normalize();
    assert!(
        !effect.is_normalized() && got != effect && got.boxes == BTreeSet::from([0, 1, 2]),
        "control, fork with an effect box 3: expected normalize != input with boxes {{0, 1, 2}}, \
         observed {got:?}"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.isCausalModel_marginal
#[test]
fn witness_is_causal_model_marginal() -> Result<()> {
    let got = fork_input().marginal(&[0, 2, 1]);
    let expected = diagram(
        &[0, 1, 2, 3],
        &[0, 1, 2],
        &[&[], &[1], &[1], &[3]],
        &[&[1], &[0], &[2], &[4]],
        &[3],
        &[0, 1, 2],
    );
    assert_eq!(
        got, expected,
        "forkInput.marginal([X, Y, Z]) observed on the left, expected on the right"
    );
    assert!(
        got.is_causal_model() && got.ins == [3],
        "forkInput.marginal([X, Y, Z]): expected a causal model with ins [3], observed {got:?}"
    );
    for (name, d) in models() {
        assert!(d.is_causal_model(), "{name}: expected a causal model");
        for keep in sublists(&d.outs) {
            let m = d.marginal(&keep);
            assert!(
                m.is_causal_model(),
                "{name}.marginal({keep:?}): expected a causal model, observed {m:?}, validate \
                 {:?}",
                m.validate()
            );
        }
    }
    let control = fork_input().marginal(&[0, 1]);
    assert!(
        control.boxes == BTreeSet::from([0, 1]) && control.wires == BTreeSet::from([0, 1, 3]),
        "control, forkInput.marginal([X, Z]): expected boxes {{0, 1}} and wires {{0, 1, 3}} (box \
         2 removed), observed {control:?}"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.isGsDiagram_marginal
#[test]
fn witness_is_gs_diagram_marginal() -> Result<()> {
    for keep in [&[0, 1][..], &[0, 2, 1][..]] {
        let m = fork_input().marginal(keep);
        assert!(
            m.validate().is_ok(),
            "forkInput.marginal({keep:?}): expected validate Ok, observed {:?} on {m:?}",
            m.validate()
        );
    }
    for (name, d) in models() {
        for keep in sublists(&d.outs) {
            let m = d.marginal(&keep);
            assert!(
                m.validate().is_ok(),
                "{name}.marginal({keep:?}): expected validate Ok, observed {:?} on {m:?}",
                m.validate()
            );
        }
    }
    let dropped = GsDiagram {
        boxes: [0, 1].into(),
        ..with_outs(&collider(), &[0, 1])
    };
    let got = dropped.validate();
    assert!(
        matches!(got, Err(Error::NotLeftMonogamous { wire: 2, count: 0 })),
        "control, collider with outs [X, Y] and boxes 2 and 3 dropped with their output wires \
         kept: expected Err(NotLeftMonogamous {{ wire: 2, count: 0 }}), observed {got:?}"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.DSeparates.symm
#[test]
fn witness_d_separates_symm() -> Result<()> {
    for (name, d, x, y, z, expected) in example_25() {
        let forward = d_sep(name, &d, &x, &y, &z);
        let backward = d_sep(name, &d, &y, &x, &z);
        assert!(
            forward == expected && backward == expected,
            "{name}: expected {expected} both ways, observed ({x:?}, {y:?}) {forward}, ({y:?}, \
             {x:?}) {backward}"
        );
    }
    for (name, d) in models() {
        for &a in &d.outs {
            for &c in &d.outs {
                if a == c {
                    continue;
                }
                let rest: Vec<usize> = d
                    .outs
                    .iter()
                    .copied()
                    .filter(|&w| w != a && w != c)
                    .collect();
                for z in sublists(&rest) {
                    let forward = d_sep(name, &d, &[a], &[c], &z);
                    let backward = d_sep(name, &d, &[c], &[a], &z);
                    assert_eq!(
                        forward, backward,
                        "{name}: ([{a}], [{c}], {z:?}) observed on the left, ([{c}], [{a}], \
                         {z:?}) on the right"
                    );
                }
            }
        }
    }
    Ok(())
}

/// The witness of a fork-shaped row: `d_separates([0], [2], [1])` is
/// `true`; the control, `u_path(0, 2)` on the marginal with only `outs`
/// cut, is `true`.
fn fork_shaped(name: &str, d: &GsDiagram) {
    let observed = d_sep(name, d, &[0], &[2], &[1]);
    assert!(
        observed,
        "{name}.d_separates([X], [Y], [Z]): expected true, observed {observed}"
    );
    let mut outputs_only = d.marginal(&[0, 2, 1]);
    outputs_only.outs.retain(|&wire| wire != 1);
    let path = outputs_only.u_path(0, 2);
    assert!(
        path,
        "control, {name} with Z cut from outs only: expected u_path(X, Y) true, observed {path}"
    );
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.fork_dSeparates
#[test]
fn witness_fork_d_separates() -> Result<()> {
    fork_shaped("fork", &fork());
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.chain_dSeparates
#[test]
fn witness_chain_d_separates() -> Result<()> {
    fork_shaped("chain", &chain());
    Ok(())
}

/// The witness of a collider row: `d_separates([0], [1], z)` is `false`;
/// the control, a directed search from `X` to `Y` on
/// `marginal([0, 1] ++ z).cut(z)`, finds no path.
fn collider_shaped(z: &[usize]) {
    let d = collider();
    let observed = d_sep("collider", &d, &[0], &[1], z);
    assert!(
        !observed,
        "collider.d_separates([X], [Y], {z:?}): expected false, observed {observed}"
    );
    let mut keep = vec![0, 1];
    keep.extend_from_slice(z);
    let cut = d.marginal(&keep).cut(z);
    let directed = directed_reach(&cut, 0, 1);
    assert!(
        !directed,
        "control, collider {z:?}, directed search from X: expected no path to Y, observed \
         {directed}"
    );
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_dSeparates_Z
#[test]
fn witness_collider_not_d_separates_z() -> Result<()> {
    collider_shaped(&[3]);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_dSeparates_W
#[test]
fn witness_collider_not_d_separates_w() -> Result<()> {
    collider_shaped(&[2]);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_dSeparates_WZ
#[test]
fn witness_collider_not_d_separates_wz() -> Result<()> {
    collider_shaped(&[2, 3]);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_dSeparates_empty
#[test]
fn witness_collider_d_separates_empty() -> Result<()> {
    let d = collider();
    let observed = d_sep("collider", &d, &[0], &[1], &[]);
    assert!(
        observed,
        "collider.d_separates([X], [Y], []): expected true, observed {observed}"
    );
    let unnormalized = with_outs(&d, &[0, 1]).cut(&[]);
    let path = unnormalized.u_path(0, 1);
    assert!(
        path,
        "control, collider marginal on [X, Y] without normalize: expected u_path(X, Y) true, \
         observed {path}"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.forkInput_dSeparates
#[test]
fn witness_fork_input_d_separates() -> Result<()> {
    let d = fork_input();
    let observed = d_sep("forkInput", &d, &[0], &[2], &[1]);
    assert!(
        observed,
        "forkInput.d_separates([X], [Y], [Z]): expected true, observed {observed}"
    );
    let cut = d.marginal(&[0, 2, 1]).cut(&[1]);
    assert!(
        cut.ins == [3],
        "forkInput, Cut_Z(φ_{{X, Y, Z}}): expected ins [A] = [3], observed {:?}",
        cut.ins
    );
    let both = d_sep("forkInput", &d, &[4, 0], &[2], &[]);
    let cut = d.marginal(&[4, 0, 2]).cut(&[]);
    let from_first = cut.u_path(4, 2);
    assert!(
        !both && !from_first,
        "control, forkInput.d_separates([W, X], [Y], []): expected false with no path from W \
         to Y, observed {both} with u_path(W, Y) {from_first}"
    );
    Ok(())
}
