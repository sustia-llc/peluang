//! Gs-monoidal string diagrams as finite data (Fritz–Klingler,
//! arXiv:2207.05740 v3, Def. 4), their normalization (Def. 7), causal models
//! and pure blooms (Defs. 9, 10), the marginal `φ_W` and `Cut_Z` (p. 25),
//! undirected paths (Def. 23 (i)) and d-separation (Def. 24), DAG models
//! (Remark 11), the sets `An` and `Dec` (p. 28), classical d-separation
//! (Def. 26), box orders, and the joint kernel of a diagram at an object for
//! each wire and a kernel for each box. Wires and boxes are `usize` ids; a box
//! id `b` reads its ordered input and output wires at `inp[b]` and `out[b]`.

use std::collections::{BTreeMap, BTreeSet};

use crate::error::{Error, Result};
use crate::finset::{FinObj, reserve};
use crate::kernel::Kernel;
use crate::prob::Prob;

/// A gs-monoidal string diagram: the wires `wires`, the boxes `boxes`, the
/// ordered input wires `inp[b]` and output wires `out[b]` of each box id `b`,
/// the global inputs `ins` and the global outputs `outs`. Any values are
/// accepted; `GsDiagram::validate` states when they form a diagram of Def. 4.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GsDiagram {
    /// The wires.
    pub wires: BTreeSet<usize>,
    /// The boxes.
    pub boxes: BTreeSet<usize>,
    /// `inp[b]`: the ordered input wires of the box `b`.
    pub inp: Vec<Vec<usize>>,
    /// `out[b]`: the ordered output wires of the box `b`.
    pub out: Vec<Vec<usize>>,
    /// The global inputs, the leg `p`.
    pub ins: Vec<usize>,
    /// The global outputs, the leg `q`.
    pub outs: Vec<usize>,
}

impl GsDiagram {
    /// `inp[b]`, or the empty list when `b` is not below `inp.len()`.
    fn inputs_of(&self, b: usize) -> &[usize] {
        self.inp.get(b).map_or(&[], Vec::as_slice)
    }

    /// `out[b]`, or the empty list when `b` is not below `out.len()`.
    fn outputs_of(&self, b: usize) -> &[usize] {
        self.out.get(b).map_or(&[], Vec::as_slice)
    }

    /// The input wires, then the output wires, of the box `b`.
    fn ports(&self, b: usize) -> impl Iterator<Item = usize> + '_ {
        self.inputs_of(b).iter().chain(self.outputs_of(b)).copied()
    }

    /// Whether `wire` reaches itself by one or more arrows `A → C`, an arrow
    /// being a box of `boxes` with `A` among its inputs and `C` among its
    /// outputs.
    fn on_cycle(&self, wire: usize) -> bool {
        let mut seen = BTreeSet::new();
        let mut stack = vec![wire];
        while let Some(from) = stack.pop() {
            for &b in &self.boxes {
                if !self.inputs_of(b).contains(&from) {
                    continue;
                }
                for &to in self.outputs_of(b) {
                    if to == wire {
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

    /// `Ok` exactly when the diagram is a gs-monoidal string diagram of
    /// Def. 4 with its ports inside `wires`, for every value of the fields. A
    /// box id not below `inp.len()` has no input wire, and one not below
    /// `out.len()` has no output wire. The checks run in this order and the
    /// first failure is returned: `Error::WireOutOfDiagram` for the first wire
    /// not in `wires` among the input then output wires of the boxes of
    /// `boxes` in increasing order, then `ins`, then `outs`;
    /// `Error::DiagramCyclic` for the smallest wire that reaches itself by one
    /// or more arrows, an arrow `A → C` being a box of `boxes` with `A` among
    /// its inputs and `C` among its outputs (Def. 4 (i), with the
    /// multiplicities `≥ 1`); `Error::NotLeftMonogamous` for the smallest wire
    /// of `wires` whose count in `ins` plus its count in the output lists of
    /// the boxes of `boxes` is not 1 (Def. 4 (ii)).
    pub fn validate(&self) -> Result<()> {
        let box_ports = self.boxes.iter().flat_map(|&b| self.ports(b));
        let globals = self.ins.iter().chain(&self.outs).copied();
        if let Some(wire) = box_ports
            .chain(globals)
            .find(|wire| !self.wires.contains(wire))
        {
            return Err(Error::WireOutOfDiagram { wire });
        }
        if let Some(&wire) = self.wires.iter().find(|&&wire| self.on_cycle(wire)) {
            return Err(Error::DiagramCyclic { wire });
        }
        let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
        let producers = self
            .boxes
            .iter()
            .flat_map(|&b| self.outputs_of(b))
            .chain(&self.ins);
        for &wire in producers {
            *counts.entry(wire).or_default() += 1;
        }
        for &wire in &self.wires {
            let count = counts.get(&wire).copied().unwrap_or_default();
            if count != 1 {
                return Err(Error::NotLeftMonogamous { wire, count });
            }
        }
        Ok(())
    }

    /// Whether the box id `b` is eliminable (Def. 7), for every `b`, in
    /// `boxes` or not: no output wire of `b` is in `outs` or among the input
    /// wires of a box of `boxes`. A box id not below `out.len()` has no output
    /// wire and is eliminable.
    #[must_use]
    pub fn is_eliminable(&self, b: usize) -> bool {
        self.outputs_of(b).iter().all(|wire| {
            !self.outs.contains(wire)
                && self
                    .boxes
                    .iter()
                    .all(|&other| !self.inputs_of(other).contains(wire))
        })
    }

    /// Whether no box of `boxes` is eliminable (Def. 7).
    #[must_use]
    pub fn is_normalized(&self) -> bool {
        self.boxes.iter().all(|&b| !self.is_eliminable(b))
    }

    /// The diagram with every eliminable box of `boxes` removed from `boxes`
    /// and the output wires of those boxes removed from `wires`.
    fn step(&self) -> Self {
        let eliminable: BTreeSet<usize> = self
            .boxes
            .iter()
            .copied()
            .filter(|&b| self.is_eliminable(b))
            .collect();
        let removed: BTreeSet<usize> = eliminable
            .iter()
            .flat_map(|&b| self.outputs_of(b))
            .copied()
            .collect();
        Self {
            wires: self.wires.difference(&removed).copied().collect(),
            boxes: self.boxes.difference(&eliminable).copied().collect(),
            inp: self.inp.clone(),
            out: self.out.clone(),
            ins: self.ins.clone(),
            outs: self.outs.clone(),
        }
    }

    /// The normalized version (Def. 7), for every value of the fields,
    /// including one that `GsDiagram::validate` rejects: at each step every
    /// eliminable box of `boxes` is removed from `boxes` and its output wires
    /// from `wires`, until no box of `boxes` is eliminable; `inp`, `out`,
    /// `ins` and `outs` are unchanged. In this module a box id not below
    /// `inp.len()` has no input wire, and one not below `out.len()` has no
    /// output wire. A diagram with no eliminable box of `boxes` is returned
    /// unchanged.
    #[must_use]
    pub fn normalize(&self) -> Self {
        let mut diagram = self.clone();
        for _ in 0..self.boxes.len() {
            if diagram.is_normalized() {
                break;
            }
            diagram = diagram.step();
        }
        diagram
    }

    /// Whether the diagram is a generalized causal model (Def. 9):
    /// `GsDiagram::validate` returns `Ok`, the diagram is normalized, and no
    /// wire occurs twice in `outs`.
    #[must_use]
    pub fn is_causal_model(&self) -> bool {
        self.validate().is_ok() && self.is_normalized() && self.duplicate_output().is_none()
    }

    /// Whether the diagram is a pure bloom (Def. 10): a causal model whose
    /// wires are exactly the wires of `outs`.
    #[must_use]
    pub fn is_pure_bloom(&self) -> bool {
        self.is_causal_model() && self.outs.iter().copied().collect::<BTreeSet<_>>() == self.wires
    }

    /// The first wire of `outs` that occurs earlier in `outs`.
    fn duplicate_output(&self) -> Option<usize> {
        let mut seen = BTreeSet::new();
        self.outs.iter().copied().find(|&wire| !seen.insert(wire))
    }

    /// The marginal `φ_W` on the wires `keep` (p. 25), for every value of the
    /// fields and every `keep`: the diagram with the global outputs outside
    /// `keep` dropped from `outs`, the others in their order, normalized by
    /// `GsDiagram::normalize`.
    #[must_use]
    pub fn marginal(&self, keep: &[usize]) -> Self {
        let mut kept = self.clone();
        kept.outs.retain(|wire| keep.contains(wire));
        kept.normalize()
    }

    /// `Cut_Z` (p. 25), for every value of the fields and every `z`: `wires`
    /// without the wires of `z`; each list of `inp` and `out`, at every index,
    /// and `ins` and `outs` without the wires of `z`, the others in their
    /// order; `boxes` unchanged.
    #[must_use]
    pub fn cut(&self, z: &[usize]) -> Self {
        let filter = |list: &Vec<usize>| -> Vec<usize> {
            list.iter()
                .copied()
                .filter(|wire| !z.contains(wire))
                .collect()
        };
        Self {
            wires: self
                .wires
                .iter()
                .copied()
                .filter(|wire| !z.contains(wire))
                .collect(),
            boxes: self.boxes.clone(),
            inp: self.inp.iter().map(filter).collect(),
            out: self.out.iter().map(filter).collect(),
            ins: filter(&self.ins),
            outs: filter(&self.outs),
        }
    }

    /// Whether an undirected path joins the wires `a` and `c` (Def. 23 (i)),
    /// for every two wire ids: two wires are adjacent when some box of
    /// `boxes` has both among its input and output wires, and the result is
    /// whether `c` is reachable from `a` along adjacent wires. `u_path(a, a)`
    /// is `true` for every `a`.
    #[must_use]
    pub fn u_path(&self, a: usize, c: usize) -> bool {
        if a == c {
            return true;
        }
        let mut reached = BTreeSet::from([a]);
        let mut stack = vec![a];
        while let Some(wire) = stack.pop() {
            for &b in &self.boxes {
                if !self.ports(b).any(|port| port == wire) {
                    continue;
                }
                for port in self.ports(b) {
                    if port == c {
                        return true;
                    }
                    if reached.insert(port) {
                        stack.push(port);
                    }
                }
            }
        }
        false
    }

    /// Whether `z` d-separates `x` and `y` (Def. 24), for a causal model and
    /// three disjoint lists of its global outputs: no wire of `x` has an
    /// undirected path to a wire of `y` in
    /// `self.marginal(x ∪ y ∪ z).cut(z)`. Before that, in this order, the
    /// first failure is returned: the error of `GsDiagram::validate`;
    /// `Error::DiagramNotNormalized` with the smallest eliminable box of
    /// `boxes`; `Error::DuplicateOutput` with the first wire of `outs` that
    /// occurs earlier in `outs`; `Error::NotAnOutput` with the first wire of
    /// `x`, then of `y`, then of `z`, that is not in `outs`;
    /// `Error::WireSetsMeet` with the smallest wire in two of `x`, `y` and
    /// `z`. Returns `Error::TooLarge` when reserving the `Vec` capacity of
    /// `x.len() + y.len() + z.len()` wires fails; no other allocation reports
    /// an error.
    pub fn d_separates(&self, x: &[usize], y: &[usize], z: &[usize]) -> Result<bool> {
        self.check_causal_model()?;
        self.check_wire_sets(x, y, z)?;
        let mut keep = reserve(x.len() + y.len() + z.len(), 1)?;
        keep.extend(x.iter().chain(y).chain(z));
        let cut = self.marginal(&keep).cut(z);
        Ok(x.iter().all(|&a| y.iter().all(|&c| !cut.u_path(a, c))))
    }

    /// The first failure among: the error of `GsDiagram::validate`;
    /// `Error::DiagramNotNormalized` with the smallest eliminable box of
    /// `boxes`; `Error::DuplicateOutput` with the first wire of `outs` that
    /// occurs earlier in `outs`.
    fn check_causal_model(&self) -> Result<()> {
        self.validate()?;
        if let Some(&box_id) = self.boxes.iter().find(|&&b| self.is_eliminable(b)) {
            return Err(Error::DiagramNotNormalized { box_id });
        }
        if let Some(wire) = self.duplicate_output() {
            return Err(Error::DuplicateOutput { wire });
        }
        Ok(())
    }

    /// The first failure among: `Error::NotAnOutput` with the first wire of
    /// `x`, then of `y`, then of `z`, that is not in `outs`;
    /// `Error::WireSetsMeet` with the smallest wire in two of `x`, `y` and
    /// `z`.
    fn check_wire_sets(&self, x: &[usize], y: &[usize], z: &[usize]) -> Result<()> {
        if let Some(&wire) = x
            .iter()
            .chain(y)
            .chain(z)
            .find(|wire| !self.outs.contains(wire))
        {
            return Err(Error::NotAnOutput { wire });
        }
        let (xs, ys, zs): (BTreeSet<usize>, BTreeSet<usize>, BTreeSet<usize>) = (
            x.iter().copied().collect(),
            y.iter().copied().collect(),
            z.iter().copied().collect(),
        );
        let shared = xs
            .intersection(&ys)
            .chain(xs.intersection(&zs))
            .chain(ys.intersection(&zs))
            .min();
        if let Some(&wire) = shared {
            return Err(Error::WireSetsMeet { wire });
        }
        Ok(())
    }

    /// Whether the diagram is a DAG model of Remark 11, for every value of
    /// the fields: `GsDiagram::is_pure_bloom` holds, `ins` is empty, and
    /// every box of `boxes` has an output list of length 1. A box id not
    /// below `out.len()` has no output wire.
    #[must_use]
    pub fn is_dag_model(&self) -> bool {
        self.is_pure_bloom()
            && self.ins.is_empty()
            && self.boxes.iter().all(|&b| self.outputs_of(b).len() == 1)
    }

    /// Whether some box of `boxes` has `a` among its input wires and `c`
    /// among its output wires.
    fn arrow(&self, a: usize, c: usize) -> bool {
        self.boxes
            .iter()
            .any(|&b| self.inputs_of(b).contains(&a) && self.outputs_of(b).contains(&c))
    }

    /// The wire ids reached from the ids of `s` by zero or more arrows,
    /// each arrow `A → C` taken from `C` to `A` when `backward` and from `A`
    /// to `C` otherwise, an arrow being a box of `boxes` with `A` among its
    /// input wires and `C` among its output wires.
    fn reach(&self, s: &[usize], backward: bool) -> BTreeSet<usize> {
        let mut reached: BTreeSet<usize> = s.iter().copied().collect();
        let mut stack: Vec<usize> = reached.iter().copied().collect();
        while let Some(wire) = stack.pop() {
            for &b in &self.boxes {
                let (from, to) = if backward {
                    (self.outputs_of(b), self.inputs_of(b))
                } else {
                    (self.inputs_of(b), self.outputs_of(b))
                };
                if !from.contains(&wire) {
                    continue;
                }
                for &next in to {
                    if reached.insert(next) {
                        stack.push(next);
                    }
                }
            }
        }
        reached
    }

    /// `An(s)` (p. 28), for every value of the fields and every `s`: the
    /// wires `u` of `wires` with a chain of zero or more arrows from `u` to a
    /// wire id of `s`, an arrow `A → C` being a box of `boxes` with `A` among
    /// its input wires and `C` among its output wires (multiplicities
    /// `≥ 1`). Every wire of `s` in `wires` is in `An(s)`.
    #[must_use]
    pub fn ancestors(&self, s: &[usize]) -> BTreeSet<usize> {
        let reached = self.reach(s, true);
        self.wires.intersection(&reached).copied().collect()
    }

    /// `Dec(s)` (p. 28), for every value of the fields and every `s`: the
    /// wires `u` of `wires` with a chain of zero or more arrows from a wire
    /// id of `s` to `u`, an arrow `A → C` being a box of `boxes` with `A`
    /// among its input wires and `C` among its output wires (multiplicities
    /// `≥ 1`). Every wire of `s` in `wires` is in `Dec(s)`.
    #[must_use]
    pub fn descendants(&self, s: &[usize]) -> BTreeSet<usize> {
        let reached = self.reach(s, false);
        self.wires.intersection(&reached).copied().collect()
    }

    /// For each wire id that is a port of a box of `boxes`, the wire ids
    /// joined to it by an arrow in either direction.
    fn dag_adjacency(&self) -> BTreeMap<usize, BTreeSet<usize>> {
        let mut adjacent: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for &b in &self.boxes {
            for &a in self.inputs_of(b) {
                for &c in self.outputs_of(b) {
                    adjacent.entry(a).or_default().insert(c);
                    adjacent.entry(c).or_default().insert(a);
                }
            }
        }
        adjacent
    }

    /// Whether the consecutive wires `a, m, c` block a DAG path for `z`
    /// (Def. 26 (a)), `an_z` being `An(z)`: `m` is a collider, with an arrow
    /// from `a` to `m` and one from `c` to `m`, and is not in `an_z`; or `m`
    /// is no collider and is in `z`.
    fn blocks_at(
        &self,
        z: &BTreeSet<usize>,
        an_z: &BTreeSet<usize>,
        (a, m, c): (usize, usize, usize),
    ) -> bool {
        if self.arrow(a, m) && self.arrow(c, m) {
            !an_z.contains(&m)
        } else {
            z.contains(&m)
        }
    }

    /// Whether `z` d-separates `x` and `y` in the classical sense of Def. 26
    /// (p. 28), for a DAG model of Remark 11 and three disjoint lists of its
    /// global outputs: every DAG path from a wire of `x` to a wire of `y` has
    /// three consecutive wires `a, m, c` with `m` a collider (an arrow from
    /// `a` to `m` and an arrow from `c` to `m`) not in
    /// `GsDiagram::ancestors(z)`, or with `m` no collider and in `z`. A DAG
    /// path is a list of wires with no repeated wire whose consecutive wires
    /// are joined by an arrow in either direction, an arrow `A → C` being a
    /// box of `boxes` with `A` among its input wires and `C` among its output
    /// wires (multiplicities `≥ 1`, where the page prints `= 1`); the page's
    /// undirected path may repeat a wire. A chain is read in both directions
    /// along the path, and `An(z)` holds the wires of `z`, so a collider in
    /// `z` does not block. The DAG paths are enumerated by depth-first
    /// search. Before that, in this order, the first failure is returned: the
    /// error of `GsDiagram::validate`; `Error::DiagramNotNormalized` with the
    /// smallest eliminable box of `boxes`; `Error::DuplicateOutput` with the
    /// first wire of `outs` that occurs earlier in `outs`;
    /// `Error::NotPureBloom` with the smallest wire of `wires` not in `outs`;
    /// `Error::GlobalInput` with the first wire of `ins`;
    /// `Error::BoxOutputCount` with the smallest box of `boxes` whose output
    /// list does not have length 1, and its length; `Error::NotAnOutput`
    /// with the first wire of `x`, then of `y`, then of `z`, that is not in
    /// `outs`; `Error::WireSetsMeet` with the smallest wire in two of `x`,
    /// `y` and `z`. Returns `Error::TooLarge` when reserving the `Vec`
    /// capacity of `wires.len()` wires fails; no other allocation reports an
    /// error. Its running time grows exponentially with the wire count in
    /// the worst case.
    pub fn classical_d_separates(&self, x: &[usize], y: &[usize], z: &[usize]) -> Result<bool> {
        self.check_causal_model()?;
        self.check_dag_model()?;
        self.check_wire_sets(x, y, z)?;
        let mut path = reserve(self.wires.len(), 1)?;
        let targets: BTreeSet<usize> = y.iter().copied().collect();
        let zs: BTreeSet<usize> = z.iter().copied().collect();
        let an_z = self.ancestors(z);
        let adjacent = self.dag_adjacency();
        let neighbours = |wire: usize| -> Vec<usize> {
            adjacent
                .get(&wire)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default()
        };
        for &start in x {
            if targets.contains(&start) {
                return Ok(false);
            }
            path.clear();
            path.push(start);
            let mut frontier = vec![neighbours(start)];
            while let Some(open) = frontier.last_mut() {
                let Some(next) = open.pop() else {
                    frontier.pop();
                    path.pop();
                    continue;
                };
                if path.contains(&next) {
                    continue;
                }
                if let [.., a, m] = path[..]
                    && self.blocks_at(&zs, &an_z, (a, m, next))
                {
                    continue;
                }
                if targets.contains(&next) {
                    return Ok(false);
                }
                path.push(next);
                frontier.push(neighbours(next));
            }
        }
        Ok(true)
    }

    /// The first failure among: `Error::NotPureBloom` with the smallest wire
    /// of `wires` not in `outs`; `Error::GlobalInput` with the first wire of
    /// `ins`; `Error::BoxOutputCount` with the smallest box of `boxes` whose
    /// output list does not have length 1, and its length.
    fn check_dag_model(&self) -> Result<()> {
        if let Some(&wire) = self.wires.iter().find(|wire| !self.outs.contains(wire)) {
            return Err(Error::NotPureBloom { wire });
        }
        if let Some(&wire) = self.ins.first() {
            return Err(Error::GlobalInput { wire });
        }
        if let Some((box_id, count)) = self
            .boxes
            .iter()
            .map(|&b| (b, self.outputs_of(b).len()))
            .find(|&(_, count)| count != 1)
        {
            return Err(Error::BoxOutputCount { box_id, count });
        }
        Ok(())
    }

    /// Whether `z` d-separates `x` and `y` in the classical sense of Def. 26
    /// (p. 28), for a DAG model of Remark 11 and three disjoint lists of its
    /// global outputs, by the search Reachable of Koller–Friedman 2009,
    /// Alg. 3.1, over the states (wire, arrived from a child or from a
    /// parent). A parent of a wire `w` is a wire `A` with an arrow `A → w`,
    /// and a child of `w` a wire `C` with an arrow `w → C`, an arrow `A → C`
    /// being a box of `boxes` with `A` among its input wires and `C` among
    /// its output wires. The search starts at each wire of `x` as arrived
    /// from a child. A state at a wire not in `z` arrived from a child moves
    /// to each parent as arrived from a child and to each child as arrived
    /// from a parent; a state at a wire not in `z` arrived from a parent
    /// moves to each child as arrived from a parent; a state at a wire of
    /// `GsDiagram::ancestors(z)` arrived from a parent moves to each parent
    /// as arrived from a child. The result is `true` when no state at a wire
    /// of `y` is reached. Its answer equals that of
    /// `GsDiagram::classical_d_separates` as tested on every DAG model of at
    /// most 4 wires with every assignment of its wires to `x`, `y`, `z` or
    /// none with `x` and `y` nonempty; it equals that of
    /// `GsDiagram::d_separates` as tested on the DAG model of `n` wires with
    /// an arrow from each wire `i` to each wire `j` with `i < j < n − 1`, for
    /// `n = 6, 8, …, 20`, `x = [0]`, `y = [n − 1]` and `z` empty or
    /// `[n / 2]`. Before the search, the checks of
    /// `GsDiagram::classical_d_separates` run in its order and the first
    /// failure is returned. Returns `Error::TooLarge` when reserving the
    /// `Vec` capacity of `2 · wires.len()` states fails; no other allocation
    /// reports an error.
    pub fn bayes_ball_d_separates(&self, x: &[usize], y: &[usize], z: &[usize]) -> Result<bool> {
        self.check_causal_model()?;
        self.check_dag_model()?;
        self.check_wire_sets(x, y, z)?;
        let mut stack: Vec<(usize, Arrival)> = reserve(self.wires.len(), 2)?;
        let mut parents: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        let mut children: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &b in &self.boxes {
            for &a in self.inputs_of(b) {
                for &c in self.outputs_of(b) {
                    parents.entry(c).or_default().push(a);
                    children.entry(a).or_default().push(c);
                }
            }
        }
        let parents_of = |wire: usize| parents.get(&wire).map_or(&[][..], Vec::as_slice);
        let children_of = |wire: usize| children.get(&wire).map_or(&[][..], Vec::as_slice);
        let targets: BTreeSet<usize> = y.iter().copied().collect();
        let zs: BTreeSet<usize> = z.iter().copied().collect();
        let an_z = self.ancestors(z);
        let mut visited: BTreeSet<(usize, Arrival)> = BTreeSet::new();
        for &start in x {
            if visited.insert((start, Arrival::FromChild)) {
                stack.push((start, Arrival::FromChild));
            }
        }
        while let Some((wire, arrival)) = stack.pop() {
            if targets.contains(&wire) {
                return Ok(false);
            }
            let in_z = zs.contains(&wire);
            let mut next: Vec<(usize, Arrival)> = Vec::new();
            match arrival {
                Arrival::FromChild => {
                    if !in_z {
                        next.extend(parents_of(wire).iter().map(|&p| (p, Arrival::FromChild)));
                        next.extend(children_of(wire).iter().map(|&c| (c, Arrival::FromParent)));
                    }
                }
                Arrival::FromParent => {
                    if !in_z {
                        next.extend(children_of(wire).iter().map(|&c| (c, Arrival::FromParent)));
                    }
                    if an_z.contains(&wire) {
                        next.extend(parents_of(wire).iter().map(|&p| (p, Arrival::FromChild)));
                    }
                }
            }
            for state in next {
                if visited.insert(state) {
                    stack.push(state);
                }
            }
        }
        Ok(true)
    }

    /// A box order of the diagram, for every diagram that
    /// `GsDiagram::validate` accepts: a list of the boxes of `boxes`, each
    /// once, each after the boxes that make its input wires, with at each
    /// step the smallest box id not yet listed whose input wires are all in
    /// `ins` or among the output wires of the boxes listed before it.
    /// Returns the error of `GsDiagram::validate` otherwise; no allocation
    /// reports an error.
    pub fn box_order(&self) -> Result<Vec<usize>> {
        self.validate()?;
        let mut made: BTreeSet<usize> = self.ins.iter().copied().collect();
        let mut left = self.boxes.clone();
        let mut order = Vec::new();
        while !left.is_empty() {
            let next = left
                .iter()
                .copied()
                .find(|&b| self.is_runnable(b, &made))
                .expect("invariant: some box left in an accepted diagram has its inputs made");
            left.remove(&next);
            made.extend(self.outputs_of(next));
            order.push(next);
        }
        Ok(order)
    }

    /// Whether every input wire of the box `b` is in `made`.
    fn is_runnable(&self, b: usize, made: &BTreeSet<usize>) -> bool {
        self.inputs_of(b).iter().all(|wire| made.contains(wire))
    }

    /// Whether `order` lists the boxes of `boxes`, each once, each with its
    /// input wires in `ins` or among the output wires of the boxes before it.
    fn is_box_order(&self, order: &[usize]) -> bool {
        let mut made: BTreeSet<usize> = self.ins.iter().copied().collect();
        let mut left = self.boxes.clone();
        for &b in order {
            if !left.remove(&b) || !self.is_runnable(b, &made) {
                return false;
            }
            made.extend(self.outputs_of(b));
        }
        left.is_empty()
    }

    /// For a diagram that `GsDiagram::validate` accepts, the first failure
    /// among: `Error::WireWithoutObject` with the smallest wire of `wires`
    /// not below `objects.len()`; `Error::BoxWithoutKernel` with the smallest
    /// box of `boxes` not below `kernels.len()`; `Error::BoxKernelMismatch`
    /// with the smallest box of `boxes` whose kernel does not go from the
    /// tensor of the objects of its input wires to that of its output wires.
    /// It computes no tensor.
    fn check_objects_and_kernels<P: Prob>(
        &self,
        objects: &[FinObj],
        kernels: &[Kernel<P>],
    ) -> Result<()> {
        if let Some(&wire) = self.wires.range(objects.len()..).next() {
            return Err(Error::WireWithoutObject { wire });
        }
        if let Some(&box_id) = self.boxes.range(kernels.len()..).next() {
            return Err(Error::BoxWithoutKernel { box_id });
        }
        let is_tensor_over = |object: &FinObj, wires: &[usize]| {
            let factors = wires.iter().flat_map(|&wire| objects[wire].factors());
            object.factors().iter().eq(factors)
        };
        let mismatched = self.boxes.iter().find(|&&b| {
            !is_tensor_over(kernels[b].dom(), self.inputs_of(b))
                || !is_tensor_over(kernels[b].cod(), self.outputs_of(b))
        });
        match mismatched {
            Some(&box_id) => Err(Error::BoxKernelMismatch { box_id }),
            None => Ok(()),
        }
    }

    /// The joint kernel of the diagram along the box order `order`, with
    /// `objects[w]` the object of the wire `w`, of any number of factors, and
    /// `kernels[b]` the kernel of the box `b`, for every diagram that
    /// `GsDiagram::validate` accepts: the kernel from the tensor of the
    /// objects of `ins` to that of the objects of `outs`, each in list order
    /// with the first factor major, whose weight of output `y` on input `x`
    /// is the sum, through `prob::sum`, over the elements of the objects of
    /// all wires that agree with `x` on `ins` and with `y` on `outs`, of the
    /// product over the boxes of the weight of the kernel of the box at its
    /// output wires on its input wires. A wire can occur in `outs` any number
    /// of times; an output that gives one wire two different elements has
    /// weight `P::zero()`. The boxes are applied in the order of `order`.
    /// Entries of `objects` and `kernels` at an id not in `wires` or `boxes`
    /// are not read. The checks run in this order, before any weight is
    /// computed, and the first failure is returned: the error of
    /// `GsDiagram::validate`; `Error::WireWithoutObject` with the smallest
    /// wire of `wires` not below `objects.len()`; `Error::BoxWithoutKernel`
    /// with the smallest box of `boxes` not below `kernels.len()`;
    /// `Error::BoxKernelMismatch` with the smallest box of `boxes` whose
    /// kernel does not go from the tensor of the objects of its input wires
    /// to that of its output wires; `Error::NotABoxOrder` with `order` when
    /// it is not a list of the boxes of `boxes`, each once, each after the
    /// boxes that make its input wires. Then `Error::TooLarge` when a product
    /// of cardinalities overflows `usize` or reserving a `Vec` capacity
    /// fails; no other allocation reports an error. The products include that
    /// of the cardinalities of all wires, those not in `outs` included.
    /// `prob::sum` states the effect of a parallel run on `f64` weights.
    pub fn interp_in_order<P: Prob>(
        &self,
        objects: &[FinObj],
        kernels: &[Kernel<P>],
        order: &[usize],
    ) -> Result<Kernel<P>> {
        self.validate()?;
        self.check_objects_and_kernels(objects, kernels)?;
        if !self.is_box_order(order) {
            return Err(Error::NotABoxOrder {
                order: order.to_vec(),
            });
        }
        let mut made = self.ins.clone();
        let dom = made.iter().try_fold(FinObj::unit(), |object, &wire| {
            object.tensor(&objects[wire])
        })?;
        let mut joint = Kernel::identity(&dom)?;
        for &b in order {
            let read = factors_of(objects, &made, self.inputs_of(b))?;
            joint = append_outputs(&joint, &read, &kernels[b])?;
            made.extend_from_slice(self.outputs_of(b));
        }
        joint.select(&factors_of(objects, &made, &self.outs)?)
    }

    /// `GsDiagram::interp_in_order` at the order of `GsDiagram::box_order`,
    /// for the same `objects` and `kernels` and under its errors other than
    /// `Error::NotABoxOrder`, in its order.
    pub fn interp<P: Prob>(&self, objects: &[FinObj], kernels: &[Kernel<P>]) -> Result<Kernel<P>> {
        self.interp_in_order(objects, kernels, &self.box_order()?)
    }
}

/// For `made` a list of wires with no repeats and `wires` a list of wires of
/// `made`, in any order and with repeats: the indices of the factors of the
/// objects of `wires`, in list order, among the factors of the tensor of the
/// objects of `made`, or `Error::TooLarge` when reserving a `Vec` capacity
/// fails.
fn factors_of(objects: &[FinObj], made: &[usize], wires: &[usize]) -> Result<Vec<usize>> {
    let count = |list: &[usize]| {
        list.iter().fold(0_usize, |total, &wire| {
            total.saturating_add(objects[wire].factors().len())
        })
    };
    let mut indices = reserve(count(wires), 1)?;
    for wire in wires {
        let position = made
            .iter()
            .position(|other| other == wire)
            .expect("invariant: each wire read has been made");
        let start = count(&made[..position]);
        indices.extend(start..start + objects[*wire].factors().len());
    }
    Ok(indices)
}

/// For `joint : A → S`, a list `read` of indices into the factors of `S`, in
/// any order and with repeats, and `f` from the object of those factors, in
/// list order, to `Y`: the kernel `A → S ⊗ Y` whose weight of output `(s, y)`
/// on input `a` is `joint(s | a) · f(y | s at read)`, multiplied in that
/// order, with the first factor major, or `Error::TooLarge` when a product of
/// cardinalities overflows `usize` or reserving a `Vec` capacity fails.
fn append_outputs<P: Prob>(joint: &Kernel<P>, read: &[usize], f: &Kernel<P>) -> Result<Kernel<P>> {
    let cod = joint.cod().tensor(f.cod())?;
    let (inputs, states) = (joint.dom().card(), joint.cod().card());
    let mut data = reserve(inputs, cod.card())?;
    if inputs == 0 {
        return Ok(Kernel::from_parts(joint.dom().clone(), cod, data));
    }
    let factors = joint.cod().factors();
    let mut digits = reserve(factors.len(), 1)?;
    digits.resize(factors.len(), 0_usize);
    let mut read_at = reserve(states, 1)?;
    for s in 0..states {
        let mut rest = s;
        for (digit, factor) in digits.iter_mut().zip(factors).rev() {
            *digit = rest % factor.card();
            rest /= factor.card();
        }
        read_at.push(read.iter().fold(0_usize, |index, &factor| {
            index * factors[factor].card() + digits[factor]
        }));
    }
    for a in 0..inputs {
        for (s, &x) in read_at.iter().enumerate() {
            let weight = joint.weight(a, s);
            data.extend((0..f.cod().card()).map(|y| weight.mul(f.weight(x, y))));
        }
    }
    Ok(Kernel::from_parts(joint.dom().clone(), cod, data))
}

/// How the search of `GsDiagram::bayes_ball_d_separates` arrived at a wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Arrival {
    /// Against an arrow, from a child of the wire.
    FromChild,
    /// Along an arrow, from a parent of the wire.
    FromParent,
}
