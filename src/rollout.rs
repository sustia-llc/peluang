//! Rollouts of a start kernel along a list of kernels, and the table of the
//! outcome states of a list of models under a list of policies.

use crate::error::{Error, Result};
use crate::finset::{FinObj, reserve};
use crate::kernel::Kernel;
use crate::markov::Compose;
use crate::prob::Prob;

/// One model of `table`, as references: the start state `FinObj::unit() → S`,
/// the transitions `S → S` with the transition of action `u` at index `u`, and
/// the observation kernel `S → O`.
pub type ModelRefs<'a, P> = (&'a Kernel<P>, &'a [Kernel<P>], &'a Kernel<P>);

/// The kernels `s_0, …, s_T` for `T = steps.len()`: entry `0` equals `start`,
/// and entry `i` is `start` followed by the first `i` kernels of `steps`, one
/// `Compose::compose` of entry `i - 1` with `steps[i - 1]`. Returns
/// `Error::NotComposable` at the first `i` where the domain of `steps[i]`
/// differs from the codomain of the kernel before it, which is `start` for
/// `i = 0` and `steps[i - 1]` otherwise, with no kernel built, then
/// `Error::TooLarge` when a product overflows `usize` or reserving a `Vec`
/// capacity fails; no other allocation reports an error. `prob::sum` states
/// the effect of a parallel run on `f64` weights.
pub fn trajectory<P: Prob>(start: &Kernel<P>, steps: &[&Kernel<P>]) -> Result<Vec<Kernel<P>>> {
    let mut cod = start.cod();
    for step in steps {
        cod = follow(cod, step)?;
    }
    let mut states = reserve(steps.len() + 1, 1)?;
    states.push(start.try_clone()?);
    for step in steps {
        let next = states[states.len() - 1].compose(step)?;
        states.push(next);
    }
    Ok(states)
}

/// The kernel `models_obj ⊗ policies_obj → outcomes` whose column at input
/// `(k, π)`, at index `k * policies_obj.card() + π`, is the last entry of
/// `trajectory` from the start state of `models[k]` along its transitions at
/// the actions of `policies[π]`, in the order of the policy, followed by its
/// observation kernel. A policy with no action gives the start state followed
/// by the observation kernel. The columns are joined through
/// `Kernel::from_states`, which runs no column test of `Kernel::new`. Returns
/// the first failure of these tests in this order, each one before
/// `Error::TooLarge` with no kernel built. `Error::StateCount` when
/// `models.len()` is not `models_obj.card()`. `Error::StateCount` when
/// `policies.len()` is not `policies_obj.card()`. Then, at the first pair
/// `(k, π)` in index order that fails one of them: `Error::NotAState` when
/// the domain of the start state is not `FinObj::unit()`; else, at the first
/// action of the policy that fails one of the two, `Error::NoSuchAction` when
/// the action is not below the count of transitions of the model, else
/// `Error::NotComposable` when the domain of its transition differs from the
/// codomain of the kernel before it; else `Error::NotComposable` when the
/// domain of the observation kernel differs from the codomain of the kernel
/// before it; else `Error::NotParallel` when the codomain of the observation
/// kernel is not `outcomes`. Then `Error::TooLarge` when a product overflows
/// `usize` or reserving a `Vec` capacity fails; no other allocation reports
/// an error. With no policy, no model is tested. The `Error::NotParallel`
/// holds in `fst` `FinObj::unit()` and the codomain of the observation
/// kernel, and in `snd` `FinObj::unit()` and `outcomes`. `prob::sum` states
/// the effect of a parallel run on `f64` weights.
pub fn table<P: Prob>(
    models_obj: &FinObj,
    policies_obj: &FinObj,
    outcomes: &FinObj,
    models: &[ModelRefs<'_, P>],
    policies: &[&[usize]],
) -> Result<Kernel<P>> {
    count(models_obj, models.len())?;
    count(policies_obj, policies.len())?;
    for model in models {
        for policy in policies {
            column_shape(model, policy, outcomes)?;
        }
    }
    let index = models_obj.tensor(policies_obj)?;
    let longest = policies.iter().map(|policy| policy.len()).max();
    let mut steps = reserve(longest.unwrap_or(0), 1)?;
    let mut columns = reserve(models.len(), policies.len())?;
    for &(start, transitions, observation) in models {
        for policy in policies {
            steps.clear();
            steps.extend(policy.iter().map(|&action| &transitions[action]));
            let states = trajectory(start, &steps)?;
            columns.push(states[states.len() - 1].compose(observation)?);
        }
    }
    Kernel::from_states(&index, outcomes, &columns)
}

/// `Ok` exactly when `found` is `index.card()`; otherwise `Error::StateCount`
/// with `index.card()` and `found`.
fn count(index: &FinObj, found: usize) -> Result<()> {
    if found == index.card() {
        Ok(())
    } else {
        Err(Error::StateCount {
            expected: index.card(),
            found,
        })
    }
}

/// The codomain of `step`, or `Error::NotComposable` with `cod` and the
/// domain of `step` when they differ.
fn follow<'a, P: Prob>(cod: &FinObj, step: &'a Kernel<P>) -> Result<&'a FinObj> {
    if cod == step.dom() {
        Ok(step.cod())
    } else {
        Err(Error::NotComposable {
            codomain: cod.clone(),
            domain: step.dom().clone(),
        })
    }
}

/// The tests of `table` on the column of `model` under `policy`, in the order
/// that `table` states: `Ok` exactly when the start state has the domain
/// `FinObj::unit()`, each action of `policy` is below the count of
/// transitions, the start state, the transitions at those actions and the
/// observation kernel compose in that order, and the codomain of the
/// observation kernel is `outcomes`.
fn column_shape<P: Prob>(
    model: &ModelRefs<'_, P>,
    policy: &[usize],
    outcomes: &FinObj,
) -> Result<()> {
    let &(start, transitions, observation) = model;
    let unit = FinObj::unit();
    if *start.dom() != unit {
        return Err(Error::NotAState {
            domain: start.dom().clone(),
        });
    }
    let mut cod = start.cod();
    for &action in policy {
        let step = transitions.get(action).ok_or(Error::NoSuchAction {
            action,
            actions: transitions.len(),
        })?;
        cod = follow(cod, step)?;
    }
    let cod = follow(cod, observation)?;
    if cod == outcomes {
        Ok(())
    } else {
        Err(Error::NotParallel {
            fst: Box::new((unit.clone(), cod.clone())),
            snd: Box::new((unit, outcomes.clone())),
        })
    }
}
