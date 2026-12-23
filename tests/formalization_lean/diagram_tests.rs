//! Witnesses of the diagram theorems of `Peluang.Diagram.Basic`,
//! `Peluang.Diagram.DSeparation` and `Peluang.Diagram.Classical` on the four
//! models of Fritz–Klingler, Example 25, and on every DAG model of at most 4
//! wires, each with a control computed from the public pieces of a shorter
//! computation.

use std::collections::{BTreeMap, BTreeSet};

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
pub(super) fn fork() -> GsDiagram {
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
pub(super) fn chain() -> GsDiagram {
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
pub(super) fn collider() -> GsDiagram {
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
pub(super) fn fork_input() -> GsDiagram {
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
    inputs.push((
        "fork, outs [0, 1, 1, 2]".to_owned(),
        GsDiagram {
            outs: vec![0, 1, 1, 2],
            ..fork()
        },
    ));
    inputs.push((
        "fork with wire 5 in no port".to_owned(),
        GsDiagram {
            wires: [0, 1, 2, 5].into(),
            ..fork()
        },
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
    let second = d_sep("forkInput", &d, &[2], &[4, 0], &[]);
    assert!(
        !second,
        "forkInput.d_separates([Y], [W, X], []): expected false, observed {second}"
    );
    Ok(())
}

/// `classical_d_separates(x, y, z)` on `d`, as `Ok`, naming `call`.
fn c_sep(call: &str, d: &GsDiagram, x: &[usize], y: &[usize], z: &[usize]) -> bool {
    match d.classical_d_separates(x, y, z) {
        Ok(answer) => answer,
        Err(e) => panic!(
            "{call}.classical_d_separates({x:?}, {y:?}, {z:?}): expected Ok, observed Err({e:?})"
        ),
    }
}

/// The DAG models of `n` wires: wires `0..n`, box `i` with output list
/// `[i]` and, as input list, the increasing list of a subset of `0..i`;
/// `ins` empty, `outs = [0, …, n − 1]`. There are `2^(n(n−1)/2)` of them.
pub(super) fn dag_models(n: usize) -> Vec<GsDiagram> {
    let mut models = vec![GsDiagram {
        wires: (0..n).collect(),
        boxes: (0..n).collect(),
        inp: Vec::new(),
        out: (0..n).map(|i| vec![i]).collect(),
        ins: Vec::new(),
        outs: (0..n).collect(),
    }];
    for i in 0..n {
        models = models
            .into_iter()
            .flat_map(|d| {
                (0..1_usize << i).map(move |mask| {
                    let mut longer = d.clone();
                    longer
                        .inp
                        .push((0..i).filter(|j| mask >> j & 1 == 1).collect());
                    longer
                })
            })
            .collect();
    }
    models
}

/// Every assignment of the wires `0..n` to `x`, `y`, `z` or none with `x`
/// and `y` nonempty, each list increasing.
fn assignments(n: usize) -> Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> {
    let mut all = Vec::new();
    for code in 0..1_usize << (2 * n) {
        let (mut x, mut y, mut z) = (Vec::new(), Vec::new(), Vec::new());
        for wire in 0..n {
            match code >> (2 * wire) & 3 {
                1 => x.push(wire),
                2 => y.push(wire),
                3 => z.push(wire),
                _ => {}
            }
        }
        if !x.is_empty() && !y.is_empty() {
            all.push((x, y, z));
        }
    }
    all
}

/// The wires of `d` equal to a wire of `z` or reaching one by one or more
/// arrows: `An(z)` of p. 28.
fn test_ancestors(d: &GsDiagram, z: &[usize]) -> BTreeSet<usize> {
    d.wires
        .iter()
        .copied()
        .filter(|&u| z.iter().any(|&t| u == t || directed_reach(d, u, t)))
        .collect()
}

/// The walk oracle: the bound on the length of a walk, whether a walk may
/// repeat a wire, and two departures from Def. 26 used as controls.
#[derive(Clone, Copy)]
struct Rule {
    /// The most wires of a walk.
    max_len: usize,
    /// No wire occurs twice in a walk.
    no_repeat: bool,
    /// A collider blocks when it is not in `z`, in place of not in `An(z)`.
    collider_in_z: bool,
    /// Two input wires of one box are also adjacent.
    join_inputs: bool,
}

impl Rule {
    /// Def. 26 on walks of at most `max_len` wires, repeats allowed.
    fn def_26(max_len: usize) -> Self {
        Self {
            max_len,
            no_repeat: false,
            collider_in_z: false,
            join_inputs: false,
        }
    }
}

/// The pairs (first wire, last wire) of the walks of `d` of at most
/// `rule.max_len` wires, repeats allowed unless `rule.no_repeat`, consecutive
/// wires joined by an arrow in either direction, that are not blocked by
/// `z`: no three consecutive wires `a, m, c` with `m` a collider
/// (`a → m ← c`) outside `An(z)`, or `m` no collider and in `z`. A blocked
/// walk is not extended, since every extension of it is blocked.
fn unblocked_ends(d: &GsDiagram, z: &[usize], rule: Rule) -> BTreeSet<(usize, usize)> {
    let size = d.wires.iter().max().map_or(0, |&w| w + 1);
    let arrow: Vec<Vec<bool>> = (0..size)
        .map(|a| {
            (0..size)
                .map(|c| {
                    d.boxes
                        .iter()
                        .any(|&b| d.inp[b].contains(&a) && d.out[b].contains(&c))
                })
                .collect()
        })
        .collect();
    let shared_box = |a: usize, c: usize| {
        d.boxes
            .iter()
            .any(|&b| d.inp[b].contains(&a) && d.inp[b].contains(&c))
    };
    let adjacent: Vec<Vec<bool>> = (0..size)
        .map(|a| {
            (0..size)
                .map(|c| {
                    arrow[a][c] || arrow[c][a] || (rule.join_inputs && a != c && shared_box(a, c))
                })
                .collect()
        })
        .collect();
    let an_z = test_ancestors(d, z);
    let blocks = |a: usize, m: usize, c: usize| {
        if arrow[a][m] && arrow[c][m] {
            if rule.collider_in_z {
                !z.contains(&m)
            } else {
                !an_z.contains(&m)
            }
        } else {
            z.contains(&m)
        }
    };
    let mut ends = BTreeSet::new();
    let mut walks: Vec<Vec<usize>> = d.wires.iter().map(|&w| vec![w]).collect();
    while let Some(walk) = walks.pop() {
        if walk.windows(3).any(|t| blocks(t[0], t[1], t[2])) {
            continue;
        }
        let (Some(&head), Some(&last)) = (walk.first(), walk.last()) else {
            continue;
        };
        ends.insert((head, last));
        if walk.len() < rule.max_len {
            for &next in &d.wires {
                if adjacent[last][next] && !(rule.no_repeat && walk.contains(&next)) {
                    let mut longer = walk.clone();
                    longer.push(next);
                    walks.push(longer);
                }
            }
        }
    }
    ends
}

/// Whether no pair of `ends` runs from a wire of `x` to a wire of `y`.
fn no_end_joins(ends: &BTreeSet<(usize, usize)>, x: &[usize], y: &[usize]) -> bool {
    !x.iter().any(|&a| y.iter().any(|&c| ends.contains(&(a, c))))
}

/// The box `0` with no input and the output wire `0`, a global output.
fn one_box() -> GsDiagram {
    diagram(&[0], &[0], &[&[]], &[&[0]], &[], &[0])
}

/// `An(s)` with chains of one or more arrows only: `An` of the input wires
/// of the boxes of `boxes` with an output wire in `s`.
fn strict_ancestors(d: &GsDiagram, s: &[usize]) -> BTreeSet<usize> {
    let parents: Vec<usize> = d
        .boxes
        .iter()
        .filter(|&&b| d.out[b].iter().any(|w| s.contains(w)))
        .flat_map(|&b| d.inp[b].iter().copied())
        .collect();
    d.ancestors(&parents)
}

/// The control of the two Lemma 27 rows: on `one_box()` with `W = [0]`, the
/// box survives the marginal while its output is not in `An(W)` taken with
/// one or more arrows.
fn lemma_27_control() {
    let d = one_box();
    let survives = d.marginal(&[0]).boxes.contains(&0);
    let strict = strict_ancestors(&d, &[0]);
    assert!(
        survives && !strict.contains(&0),
        "control, one box with W = [0]: expected the box to survive with output 0 outside the \
         strict An(W), observed survives {survives}, strict An(W) {strict:?}"
    );
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.mem_marginal_boxes_iff
#[test]
fn witness_mem_marginal_boxes_iff() -> Result<()> {
    for n in 0..=4 {
        for model in dag_models(n) {
            for outs in sublists(&model.outs) {
                let d = GsDiagram {
                    outs,
                    ..model.clone()
                };
                assert!(
                    d.validate().is_ok(),
                    "{d:?}: expected an acyclic diagram, observed validate {:?}",
                    d.validate()
                );
                let wires: Vec<usize> = d.wires.iter().copied().collect();
                for keep in sublists(&wires) {
                    let kept: Vec<usize> = keep
                        .iter()
                        .copied()
                        .filter(|w| d.outs.contains(w))
                        .collect();
                    let an = d.ancestors(&kept);
                    let marginal = d.marginal(&keep);
                    for &b in &d.boxes {
                        let survives = marginal.boxes.contains(&b);
                        let expected = d.out[b].iter().any(|w| an.contains(w));
                        assert_eq!(
                            survives, expected,
                            "{d:?}, box {b}, W = {keep:?}: b in marginal(W).boxes on the left, \
                             an output of b in ancestors(W ∩ outs) = {an:?} on the right"
                        );
                    }
                }
            }
        }
    }
    lemma_27_control();
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.not_mem_marginal_boxes_iff
#[test]
fn witness_not_mem_marginal_boxes_iff() -> Result<()> {
    for n in 0..=4 {
        for d in dag_models(n) {
            assert!(d.is_pure_bloom(), "{d:?}: expected a pure bloom");
            for keep in sublists(&d.outs) {
                let an = d.ancestors(&keep);
                let marginal = d.marginal(&keep);
                for &b in &d.boxes {
                    let outside = d.out[b].iter().all(|w| !an.contains(w));
                    let discarded = !marginal.boxes.contains(&b);
                    assert_eq!(
                        outside, discarded,
                        "{d:?}, box {b}, W = {keep:?}: out(b) ∩ An(W) = ∅ with An(W) = {an:?} on \
                         the left, b not in marginal(W).boxes on the right"
                    );
                }
            }
        }
    }
    lemma_27_control();
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.classicalDSeparatesWalk_iff_classicalDSeparates
#[test]
fn witness_classical_d_separates_walk_iff_classical_d_separates() -> Result<()> {
    for n in 0..=4 {
        for d in dag_models(n) {
            let mut by_z: BTreeMap<Vec<usize>, BTreeSet<(usize, usize)>> = BTreeMap::new();
            for (x, y, z) in assignments(n) {
                let ends = by_z
                    .entry(z.clone())
                    .or_insert_with(|| unblocked_ends(&d, &z, Rule::def_26(2 * n)));
                let walks = no_end_joins(ends, &x, &y);
                let paths = c_sep("DAG model", &d, &x, &y, &z);
                assert_eq!(
                    paths,
                    walks,
                    "{d:?} ({x:?}, {y:?}, {z:?}): classical_d_separates on the left, no \
                     unblocked walk of at most {} wires on the right",
                    2 * n
                );
            }
        }
    }
    let chain4 = diagram(
        &[0, 1, 2, 3],
        &[0, 1, 2, 3],
        &[&[], &[0], &[1], &[2]],
        &[&[0], &[1], &[2], &[3]],
        &[],
        &[0, 1, 2, 3],
    );
    let paths = c_sep("chain of 4", &chain4, &[0], &[3], &[]);
    let short = no_end_joins(&unblocked_ends(&chain4, &[], Rule::def_26(3)), &[0], &[3]);
    assert!(
        !paths && short,
        "control, chain 0 → 1 → 2 → 3, ([0], [3], []): expected classical_d_separates false and \
         no unblocked walk of at most 3 wires, observed {paths} and {short}"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.dSeparates_iff_classicalDSeparates
#[test]
fn witness_d_separates_iff_classical_d_separates() -> Result<()> {
    let count = dag_models(4).len();
    assert_eq!(
        count, 64,
        "DAG models of 4 wires: count observed on the left, expected on the right"
    );
    for n in 0..=4 {
        for d in dag_models(n) {
            assert!(d.is_dag_model(), "{d:?}: expected a DAG model");
            for (x, y, z) in assignments(n) {
                let categorical = d_sep("DAG model", &d, &x, &y, &z);
                let classical = c_sep("DAG model", &d, &x, &y, &z);
                assert_eq!(
                    categorical, classical,
                    "{d:?} ({x:?}, {y:?}, {z:?}): d_separates on the left, \
                     classical_d_separates on the right"
                );
            }
        }
    }
    let d = collider();
    let paths = Rule {
        no_repeat: true,
        ..Rule::def_26(4)
    };
    let collider_rule = Rule {
        collider_in_z: true,
        ..paths
    };
    let categorical = d_sep("collider", &d, &[0], &[1], &[3]);
    let reference = no_end_joins(&unblocked_ends(&d, &[3], paths), &[0], &[1]);
    let control = no_end_joins(&unblocked_ends(&d, &[3], collider_rule), &[0], &[1]);
    assert!(
        !categorical && !reference && control,
        "control, collider ([X], [Y], [Z]) over paths: expected d_separates false, Def. 26 \
         false and Def. 26 with the collider test m ∉ Z true, observed {categorical}, \
         {reference} and {control}"
    );
    let inputs_rule = Rule {
        join_inputs: true,
        ..paths
    };
    let categorical = d_sep("collider", &d, &[0], &[1], &[]);
    let reference = no_end_joins(&unblocked_ends(&d, &[], paths), &[0], &[1]);
    let control = no_end_joins(&unblocked_ends(&d, &[], inputs_rule), &[0], &[1]);
    assert!(
        categorical && reference && !control,
        "control, collider ([X], [Y], []) over paths: expected d_separates true, Def. 26 true \
         and Def. 26 with two inputs of one box adjacent false, observed {categorical}, \
         {reference} and {control}"
    );
    Ok(())
}

/// Asserts that `d` is a DAG model and that `classical_d_separates(x, y, z)`
/// is `expected`, naming `call`.
#[track_caller]
fn classical_case(
    call: &str,
    d: &GsDiagram,
    x: &[usize],
    y: &[usize],
    z: &[usize],
    expected: bool,
) {
    assert!(
        d.is_dag_model(),
        "{call}: expected a DAG model, observed {d:?}"
    );
    let observed = c_sep(call, d, x, y, z);
    assert_eq!(
        observed, expected,
        "{call}.classical_d_separates({x:?}, {y:?}, {z:?}): observed on the left, expected on \
         the right"
    );
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.fork_classicalDSeparates
#[test]
fn witness_fork_classical_d_separates() -> Result<()> {
    classical_case("fork", &fork(), &[0], &[2], &[1], true);
    classical_case("control, fork", &fork(), &[0], &[2], &[], false);
    let input = fork_input();
    assert!(
        !input.is_dag_model(),
        "forkInput: expected no DAG model, observed is_dag_model true"
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.chain_classicalDSeparates
#[test]
fn witness_chain_classical_d_separates() -> Result<()> {
    classical_case("chain", &chain(), &[0], &[2], &[1], true);
    classical_case("control, chain", &chain(), &[0], &[2], &[], false);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_classicalDSeparates_Z
#[test]
fn witness_collider_not_classical_d_separates_z() -> Result<()> {
    classical_case("collider", &collider(), &[0], &[1], &[3], false);
    classical_case("control, collider", &collider(), &[0], &[1], &[], true);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_classicalDSeparates_W
#[test]
fn witness_collider_not_classical_d_separates_w() -> Result<()> {
    classical_case("collider", &collider(), &[0], &[1], &[2], false);
    classical_case("control, collider", &collider(), &[0], &[1], &[], true);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_not_classicalDSeparates_WZ
#[test]
fn witness_collider_not_classical_d_separates_wz() -> Result<()> {
    classical_case("collider", &collider(), &[0], &[1], &[2, 3], false);
    classical_case("control, collider", &collider(), &[0], &[1], &[], true);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.GsDiagram.collider_classicalDSeparates_empty
#[test]
fn witness_collider_classical_d_separates_empty() -> Result<()> {
    classical_case("collider", &collider(), &[0], &[1], &[], true);
    classical_case("control, collider", &collider(), &[0], &[1], &[3], false);
    Ok(())
}
