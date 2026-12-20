import Lean

/-!
Fuse adjacent equality steps before exporting the packed proof. Each rule
uses an ordinary theorem. The kernel checks the rebuilt callers, including
the types and universe instantiations of the new applications.
-/
namespace PrimeRootPacking.Fusion
open Lean

theorem transport.{u} {α : Sort u} {x y : α} (P : α → Prop) (h : x = y) (p : P x) : P y :=
  h ▸ p

theorem transportBack.{u} {α : Sort u} {x y : α} (P : α → Prop) (h : x = y) (p : P y) : P x :=
  h.symm ▸ p

theorem mapTrans.{u,v} {α : Sort u} {β : Sort v} {x y z : α} (f : α → β)
    (h : x = y) (k : y = z) : f x = f z :=
  congrArg f (h.trans k)

theorem mapSymm.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β)
    (h : x = y) : f y = f x :=
  congrArg f h.symm

theorem twice.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w} {x y : α}
    (f : α → β) (g : β → γ) (h : x = y) : g (f x) = g (f y) :=
  congrArg g (congrArg f h)

theorem mapThen.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β) {z : β}
    (h : x = y) (k : f y = z) : f x = z :=
  (congrArg f h).trans k

theorem thenMap.{u,v} {α : Sort u} {β : Sort v} {x y : α} (f : α → β) {z : β}
    (h : z = f x) (k : x = y) : z = f y :=
  h.trans (congrArg f k)

theorem leftInv.{u} {α : Sort u} {x y z : α} (h : y = x) (k : y = z) : x = z :=
  h.symm.trans k

theorem rightInv.{u} {α : Sort u} {x y z : α} (h : x = y) (k : z = y) : x = z :=
  h.trans k.symm

/-- A simplifier proof ending with reflexivity already contains a proof
of the original equality. Recover it directly from the two congruences. -/
private def closingEq (h : Expr) : Option Expr := do
  if h.isAppOfArity `RHRed.Rewrite.mapLeft 8 then
    guard ((h.getArg! 3 8).isAppOfArity ``Eq 1)
    return h.appArg!
  if h.isAppOfArity `RHRed.Rewrite.mapBoth 10 then
    let eq := h.getArg! 3 10
    guard (eq.isAppOfArity ``Eq 1)
    return mkApp6 (mkConst ``rightInv eq.getAppFn.constLevels!) eq.appArg!
      (h.getArg! 4 10) (h.getArg! 5 10) (h.getArg! 6 10) (h.getArg! 8 10) h.appArg!
  if h.isAppOfArity ``congrArg 6 then
    let eq := h.getArg! 4 6
    guard (eq.isAppOfArity ``Eq 2)
    return mkApp4 (mkConst ``Eq.symm eq.getAppFn.constLevels!) (h.getArg! 0 6)
      (h.getArg! 2 6) (h.getArg! 3 6) h.appArg!
  none

/-- Eliminate repeated intermediate endpoints of transitivity and congruence.
No type inference or unfolding is needed to recognize these patterns. -/
def fuse (e : Expr) : Expr := Id.run do
  let .app fn k := e | return e
  let .const n us := e.getAppFn | return e
  if n == ``congrArg && e.getAppNumArgs == 6 then
    let f := fn.appArg!
    if k.isAppOfArity ``Eq.trans 6 then
      return mkApp8 (mkConst ``mapTrans us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (k.getArg! 2 6) (e.getArg! 3 6) f (k.getArg! 4 6) k.appArg!
    if k.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``mapSymm us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 3 6) (e.getArg! 2 6) f k.appArg!
    if k.isAppOfArity ``congrArg 6 then
      let [u, _] := k.getAppFn.constLevels! | return e
      return mkApp8 (mkConst ``twice (u :: us)) (k.getArg! 0 6) (e.getArg! 0 6)
        (e.getArg! 1 6) (k.getArg! 2 6) (k.getArg! 3 6) (k.getArg! 4 6) f k.appArg!
  if (n == ``Eq.mp || n == ``Eq.mpr) && e.getAppNumArgs == 4 then
    let h := fn.appArg!
    if h.isAppOfArity ``congrArg 6 then
      -- Eq.mp and Eq.mpr can move data as well as proofs. The transport
      -- lemmas here only cover congruences of Prop-valued predicates.
      unless h.getArg! 1 6 == mkSort .zero do return e
      let [u, _] := h.getAppFn.constLevels! | return e
      let rule := if n == ``Eq.mp then ``transport else ``transportBack
      return mkApp6 (mkConst rule [u]) (h.getArg! 0 6) (h.getArg! 2 6) (h.getArg! 3 6)
        (h.getArg! 4 6) h.appArg! k
  if n == ``of_eq_true && e.getAppNumArgs == 2 && k.isAppOfArity ``eq_true 2 then
    return k.appArg!
  if n == ``Eq.trans && e.getAppNumArgs == 6 then
    let h := fn.appArg!
    if k.isAppOfArity ``eq_self 2 then
      if let some p := closingEq h then
        return mkApp2 (mkConst ``eq_true) (e.getArg! 1 6) p
    if h.isAppOfArity ``congrArg 6 then
      return mkApp8 (mkConst ``mapThen h.getAppFn.constLevels!) (h.getArg! 0 6)
        (h.getArg! 1 6) (h.getArg! 2 6) (h.getArg! 3 6) (h.getArg! 4 6)
        (e.getArg! 3 6) h.appArg! k
    if k.isAppOfArity ``congrArg 6 then
      return mkApp8 (mkConst ``thenMap k.getAppFn.constLevels!) (k.getArg! 0 6)
        (k.getArg! 1 6) (k.getArg! 2 6) (k.getArg! 3 6) (k.getArg! 4 6)
        (e.getArg! 1 6) h k.appArg!
    if h.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``leftInv us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (e.getArg! 3 6) h.appArg! k
    if k.isAppOfArity ``Eq.symm 4 then
      return mkApp6 (mkConst ``rightInv us) (e.getArg! 0 6) (e.getArg! 1 6)
        (e.getArg! 2 6) (e.getArg! 3 6) h k.appArg!
  return e

end PrimeRootPacking.Fusion
