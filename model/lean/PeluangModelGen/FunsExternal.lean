-- Written by hand from the template `FunsExternal_Template.lean` that Aeneas generates.
-- [peluang]: external functions.
module
public import Aeneas
public import PeluangModelGen.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open peluang

/-- [core::iter::traits::iterator::Iterator::fold]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 2680:4-2683:64
    Name pattern: [core::iter::traits::iterator::Iterator::fold]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::fold"]
def core.iter.traits.iterator.Iterator.fold.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFPairBInst : core.ops.function.FnMut F (B × Clause0_Item)
  B) :
  Self → B → F → Result B :=
  fun self init f =>
    loop
      (fun (self1, acc, f1) => do
        let (o, self2) ← IteratorInst.next self1
        match o with
        | none => ok (done acc)
        | some x =>
          let (acc1, f2) ← opsfunctionFnMutFPairBInst.call_mut f1 (acc, x)
          ok (cont (self2, acc1, f2)))
      (self, init, f)

/-- [core::option::{impl core::fmt::Debug for core::option::Option<T>}::fmt]:
    Source: '/rustc/library/core/src/option.rs', lines 592:15-592:20
    Name pattern: [core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt]
    Visibility: public -/
@[rust_fun "core::option::{core::fmt::Debug<core::option::Option<@T>>}::fmt"]
def core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type _} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter) :=
  fun _ fmt => ok (core.result.Result.Ok (), fmt)

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone]:
    Source: '/rustc/library/core/src/option.rs', lines 2278:4-2278:27
    Name pattern: [core::option::{core::clone::Clone<core::option::Option<@T>>}::clone]
    Visibility: public -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
  {T : Type _} (cloneCloneInst : core.clone.Clone T) :
  Option T → Result (Option T) :=
  fun o =>
    match o with
    | none => ok none
    | some x => do
      let x1 ← cloneCloneInst.clone x
      ok (some x1)

/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Source: '/rustc/library/core/src/option.rs', lines 2441:4-2441:38
    Name pattern: [core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq]
    Visibility: public -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun a b =>
    match a, b with
    | none, none => ok true
    | some x, some y => cmpPartialEqInst.eq x y
    | _, _ => ok false

/-- The left fold of `call_mut` over a list. Each step passes the accumulator and the closure
that the step before returned. -/
def foldCallMut {T : Type _} {B : Type _} {F : Type _}
    (fnMutInst : core.ops.function.FnMut F (B × T) B) :
    List T → B → F → Result B
  | [], acc, _ => ok acc
  | x :: xs, acc, f => do
    let (acc', f') ← fnMutInst.call_mut f (acc, x)
    foldCallMut fnMutInst xs acc' f'

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::fold]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 254:12-256:49; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::fold]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::fold"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold
  {T : Type _} {B : Type _} {F : Type _} (opsfunctionFnMutFPairBSharedATBInst :
  core.ops.function.FnMut F (B × T) B) :
  core.slice.iter.Iter T → B → F → Result B :=
  fun it init f =>
    foldCallMut opsfunctionFnMutFPairBSharedATBInst (it.slice.val.drop it.i) init f

/-- [alloc::string::{impl core::cmp::PartialEq<alloc::string::String> for alloc::string::String}::eq]:
    Source: '/rustc/library/alloc/src/string.rs', lines 354:9-354:18
    Name pattern: [alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq
  : String → String → Result Bool :=
  fun a b => ok (decide (a = b))

/-- [alloc::string::{impl core::clone::Clone for alloc::string::String}::clone]:
    Source: '/rustc/library/alloc/src/string.rs', lines 2433:4-2433:27
    Name pattern: [alloc::string::{core::clone::Clone<alloc::string::String>}::clone]
    Visibility: public -/
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone : String → Result String :=
  fun s => ok s

/-- [alloc::vec::{alloc::vec::Vec<T>}::try_reserve_exact]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 1493:4-1493:89
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::try_reserve_exact"]
noncomputable def alloc.vec.Vec.try_reserve_exact :
    ∀ {T : Type _} (A : Type _),
      alloc.vec.Vec T → Std.Usize → Result ((core.result.Result Unit
        alloc.collections.TryReserveError) × (alloc.vec.Vec T)) :=
  Classical.arbitrary _

/-- [alloc::vec::{alloc::vec::Vec<T>}::clear]:
    Source: '/rustc/library/alloc/src/vec/mod.rs', lines 3133:4-3133:27
    Name pattern: [alloc::vec::{alloc::vec::Vec<@T>}::clear]
    Visibility: public -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
def alloc.vec.Vec.clear
  {T : Type _} (A : Type _) : alloc.vec.Vec T → Result (alloc.vec.Vec T) :=
  fun _ => ok (alloc.vec.Vec.new T)

/-- [peluang::prob::Prob::is_normalized]:
    Source: 'src/prob.rs', lines 49:4-54:5
    Visibility: public -/
@[trait_default]
def prob.Prob.is_normalized.default
  {Self : Type _} {I : Type _} {Clause1_IntoIter : Type _} (ProbInst :
  prob.Prob Self) (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Self Clause1_IntoIter) :
  I → Result Bool :=
  fun terms => do
    let iter ← coreitertraitscollectIntoIteratorInst.into_iter terms
    let zero ← ProbInst.zero
    let total ←
      loop
        (fun (iter1, acc) => do
          let (o, iter2) ←
            coreitertraitscollectIntoIteratorInst.iteratorInst.next iter1
          match o with
          | none => ok (done acc)
          | some term =>
            let acc1 ← ProbInst.add acc term
            ok (cont (iter2, acc1)))
        (iter, zero)
    let one ← ProbInst.one
    ProbInst.approx_eq total one

