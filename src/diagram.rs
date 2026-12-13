//! Gs-monoidal string diagrams as finite data (Fritz–Klingler,
//! arXiv:2207.05740 v3, Def. 4), their normalization (Def. 7), causal models
//! and pure blooms (Defs. 9, 10), the marginal `φ_W` and `Cut_Z` (p. 25),
//! undirected paths (Def. 23 (i)) and d-separation (Def. 24). Wires and boxes
//! are `usize` ids; a box id `b` reads its ordered input and output wires at
//! `inp[b]` and `out[b]`.

use std::collections::{BTreeMap, BTreeSet};

use crate::error::{Error, Result};
use crate::finset::reserve;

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
    /// Def. 4 with its ports inside `wires`, for every value of the fields.
    /// The checks run in this order and the first failure is returned:
    /// `Error::BoxOutOfRange` for the smallest box of `boxes` whose id is not
    /// below `inp.len()` or not below `out.len()`; `Error::WireOutOfDiagram`
    /// for the first wire not in `wires` among the input then output wires of
    /// the boxes of `boxes` in increasing order, then `ins`, then `outs`;
    /// `Error::DiagramCyclic` for the smallest wire that reaches itself by one
    /// or more arrows, an arrow `A → C` being a box of `boxes` with `A` among
    /// its inputs and `C` among its outputs (Def. 4 (i), with the
    /// multiplicities `≥ 1`); `Error::NotLeftMonogamous` for the smallest wire
    /// of `wires` whose count in `ins` plus its count in the output lists of
    /// the boxes of `boxes` is not 1 (Def. 4 (ii)).
    pub fn validate(&self) -> Result<()> {
        if let Some(&box_id) = self
            .boxes
            .iter()
            .find(|&&b| b >= self.inp.len() || b >= self.out.len())
        {
            return Err(Error::BoxOutOfRange {
                box_id,
                inp_len: self.inp.len(),
                out_len: self.out.len(),
            });
        }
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

    /// The marginal `φ_W` on the wires `keep` (p. 25, D6): the diagram with
    /// `outs` reduced to its wires in `keep`, in their order, then
    /// `GsDiagram::normalize`, for every value of the fields and every `keep`.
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
        self.validate()?;
        if let Some(&box_id) = self.boxes.iter().find(|&&b| self.is_eliminable(b)) {
            return Err(Error::DiagramNotNormalized { box_id });
        }
        if let Some(wire) = self.duplicate_output() {
            return Err(Error::DuplicateOutput { wire });
        }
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
        let mut keep = reserve(x.len() + y.len() + z.len(), 1)?;
        keep.extend(x.iter().chain(y).chain(z));
        let cut = self.marginal(&keep).cut(z);
        Ok(x.iter().all(|&a| y.iter().all(|&c| !cut.u_path(a, c))))
    }
}
