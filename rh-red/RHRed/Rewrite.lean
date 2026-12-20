import Lean

/-! Compact proof terms for equality reasoning in the arithmetic proof.
    All replacements are terms. The kernel checks the resulting theorems. -/

namespace RHRed.Rewrite
open Lean

theorem chain.{u} {α : Sort u} {a b c d : α}
    (h : a = b) (i : b = c) (j : c = d) : a = d :=
  h.trans (i.trans j)

theorem mapBoth.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ) {x y : α} {a b : β} (p : x = y) (q : a = b) :
    f x a = f y b :=
  congr (congrArg f p) q

theorem mapLeft.{u,v,w} {α : Sort u} {β : Sort v} {γ : Sort w}
    (f : α → β → γ) {x y : α} (a : β) (p : x = y) : f x a = f y a :=
  congrFun' (congrArg f p) a

private def compactTrans (e : Expr) (us : List Level) : Expr := Id.run do
  let a := e.getArg! 1 6
  let b := e.getArg! 2 6
  let c := e.getArg! 3 6
  let h := e.getArg! 4 6
  let k := e.appArg!
  if a == b || h.isAppOfArity ``Eq.refl 2 then return k
  if b == c || k.isAppOfArity ``Eq.refl 2 then return h
  let α := e.getArg! 0 6
  if a == c then return mkApp2 (mkConst ``Eq.refl us) α a
  if k.isAppOfArity ``Eq.trans 6 then
    return mkApp8 (mkConst ``chain us) α a b (k.getArg! 2 6) c h (k.getArg! 4 6) k.appArg!
  if h.isAppOfArity ``Eq.trans 6 then
    return mkApp8 (mkConst ``chain us) α a (h.getArg! 2 6) b c (h.getArg! 4 6) h.appArg! k
  return e

private def compactCongr (e : Expr) (us : List Level) (both : Bool) : Expr := Id.run do
  let n := if both then 8 else 6
  let h := e.appFn!.appArg!
  unless h.isAppOfArity ``congrArg 6 do return e
  let [u, _] := h.getAppFn.constLevels! | return e
  let f := h.getArg! 4 6
  let α := h.getArg! 0 6
  let β := e.getArg! 0 n
  let γ := e.getArg! 1 n
  let x := h.getArg! 2 6
  let y := h.getArg! 3 6
  if both then
    return mkApp10 (mkConst ``mapBoth (u :: us)) α β γ f x y
      (e.getArg! 4 n) (e.getArg! 5 n) h.appArg! e.appArg!
  return mkApp8 (mkConst ``mapLeft (u :: us)) α β γ f x y e.appArg! h.appArg!

private def simplify (e : Expr) : Expr := Id.run do
  let .app fn arg := e | return e
  let .const name us := e.getAppFn | return e
  if name == ``id && e.getAppNumArgs == 2 then return arg
  if name == ``Eq.trans && e.getAppNumArgs == 6 then return compactTrans e us
  if name == ``congr && e.getAppNumArgs == 8 then return compactCongr e us true
  if name == ``congrFun' && e.getAppNumArgs == 6 then return compactCongr e us false
  if name == ``Eq.symm && e.getAppNumArgs == 4 then
    if arg.isAppOfArity ``Eq.symm 4 then return arg.appArg!
    if arg.isAppOfArity ``Eq.refl 2 then return arg
  if (name == ``Eq.mp || name == ``Eq.mpr) && e.getAppNumArgs == 4 then
    let eq := fn.appArg!
    let a := e.getArg! 0 4
    let b := e.getArg! 1 4
    if a == b || eq.isAppOfArity ``Eq.refl 2 then return arg
    if eq.isAppOfArity ``propext 3 then
      let rule := if name == ``Eq.mp then ``Iff.mp else ``Iff.mpr
      return mkApp4 (mkConst rule) a b eq.appArg! arg
  if e.getAppNumArgs == 2 then
    if (name == ``of_eq_true && arg.isAppOfArity ``eq_true 2) ||
        (name == ``of_eq_false && arg.isAppOfArity ``eq_false 2) then
      return arg.appArg!
  return e

abbrev Renames := Std.HashMap Name Name

/-- Only use syntax, so the same subterm can be reused under different binders. -/
private partial def visit (names : Renames) (e : Expr) :
    StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const n us =>
    if let some n' := names[n]? then return .const n' us
    return e
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let r := simplify (← e.traverseChildren (visit names))
    modify fun cache => cache.insert e r
    return r

def shrink (names : Renames) (body : Expr) : Expr :=
  (visit names body).run' {}

def redirect (names : Renames) (body : Expr) : Expr :=
  body.replace fun e => match e with
    | .const n us => (names[n]?).map fun n' => .const n' us
    | _ => none

end RHRed.Rewrite
