import Lean

/-!
Local contractions adapted from RHRedDiscNextPack.Contract for the PrimeRoot traversal. The input is a well-typed
subterm, possibly under binders. No rule opens a binder, looks up a declaration
or substitutes into a child. The enclosing pass checks every rebuilt theorem.
-/

namespace PrimeRootPacking.Contract
open Lean

private def isIffRefl (h : Expr) : Bool :=
  h.isAppOfArity ``Iff.rfl 1 || h.isAppOfArity ``Iff.refl 1

/-- These constructors all take two parameters and then the two fields. -/
private def project (e : Expr) (s : Name) (i : Nat) (v : Expr) : Expr := Id.run do
  if i > 1 then return e
  let ctor :=
    if s == ``And then ``And.intro
    else if s == ``Iff then ``Iff.intro
    else if s == ``Prod then ``Prod.mk
    else if s == ``Sigma then ``Sigma.mk
    else if s == ``Subtype then ``Subtype.mk
    else Name.anonymous
  if ctor == Name.anonymous || !v.isAppOfArity ctor 4 then return e
  return if i == 0 then v.appFn!.appArg! else v.appArg!

/-- Handle partial applications too. In a postorder traversal the function
    in `(h.symm.mp hp)` is visited before the complete application. -/
private def iffElim (e : Expr) (forward : Bool) (arity : Nat) : Expr := Id.run do
  unless arity == 3 || arity == 4 do return e
  let part := if arity == 3 then e else e.appFn!
  let p := part.getArg! 0 3
  let q := part.getArg! 1 3
  let h := part.appArg!
  if arity == 4 && (p == q || isIffRefl h) then return e.appArg!
  if h.isAppOfArity ``Iff.intro 4 then
    let r := if forward then h.appFn!.appArg! else h.appArg!
    return if arity == 3 then r else mkApp r e.appArg!
  if h.isAppOfArity ``Iff.symm 3 then
    let n := if forward then ``Iff.mpr else ``Iff.mp
    let r := mkApp3 (mkConst n) q p h.appArg!
    return if arity == 3 then r else mkApp r e.appArg!
  return e

/-- `congr h rfl` and `congr rfl k` have smaller, one-sided witnesses.
    All three heads use the same domain and codomain universe order. -/
private def congrBoth (e : Expr) (us : List Level) : Expr := Id.run do
  let h := e.appFn!.appArg!
  let k := e.appArg!
  let f := e.getArg! 2 8
  let g := e.getArg! 3 8
  let x := e.getArg! 4 8
  let y := e.getArg! 5 8
  let left := f == g || h.isAppOfArity ``Eq.refl 2
  let right := x == y || k.isAppOfArity ``Eq.refl 2
  unless left || right do return e
  let [_, v] := us | return e
  let α := e.getArg! 0 8
  let β := e.getArg! 1 8
  if left && right then return mkApp2 (mkConst ``Eq.refl [v]) β (mkApp f x)
  if left then return mkApp6 (mkConst ``congrArg us) α β x y f k
  return mkApp6 (mkConst ``congrFun' us) α β f g h x

private def congrOne (e : Expr) (n : Name) (us : List Level) : Expr := Id.run do
  let [_, v] := us | return e
  let a := e.getArg! 2 6
  let b := e.getArg! 3 6
  let β := e.getArg! 1 6
  let h := e.appFn!.appArg!
  let k := e.appArg!
  if n == ``congrArg then
    if h.isAppOfArity ``id 1 then return k
    if let .lam _ _ body _ := h then
      if body == mkBVar 0 then return k
      if !body.hasLooseBVars then return mkApp2 (mkConst ``Eq.refl [v]) β body
    if a == b || k.isAppOfArity ``Eq.refl 2 then
      return mkApp2 (mkConst ``Eq.refl [v]) β (mkApp h a)
  else
    if h.isAppOfArity ``funext 5 then return mkApp h.appArg! k
    if a == b || h.isAppOfArity ``Eq.refl 2 then
      let cod := if n == ``congrFun then mkApp β k else β
      return mkApp2 (mkConst ``Eq.refl [v]) cod (mkApp a k)
  return e

/-- The first pass may already have combined two congruences. Recover a
    unary congruence without introducing a reference to another packed lemma.
    In the last case the two closed terms can move under a fresh lambda. -/
private def packedCongr (e : Expr) (us : List Level) (both : Bool) : Expr := Id.run do
  let [u, v, w] := us | return e
  let arity := if both then 10 else 8
  let f := e.getArg! 3 arity
  let x := e.getArg! 4 arity
  let y := e.getArg! 5 arity
  let a := e.getArg! 6 arity
  let h := if both then e.appFn!.appArg! else e.appArg!
  let left := x == y || h.isAppOfArity ``Eq.refl 2
  let right := !both || e.getArg! 7 arity == a || e.appArg!.isAppOfArity ``Eq.refl 2
  let γ := e.getArg! 2 arity
  if left && right then return mkApp2 (mkConst ``Eq.refl [w]) γ (mkApp2 f x a)
  if left then
    return mkApp6 (mkConst ``congrArg [v, w]) (e.getArg! 1 arity) γ a
      (e.getArg! 7 arity) (mkApp f x) e.appArg!
  if both && right && !f.hasLooseBVars && !a.hasLooseBVars then
    let α := e.getArg! 0 arity
    let g := mkLambda `_ BinderInfo.default α (mkApp2 f (mkBVar 0) a)
    return mkApp6 (mkConst ``congrArg [u, w]) α γ x y g h
  return e

/-- Contract a single normalized node. The four-argument proof eliminators
    return proofs. For transport between general sorts we only use the
    computation rule of the equality recursor. -/
def reduce (e : Lean.Expr) : Lean.Expr := Id.run do
  if let .proj s i v := e then return project e s i v
  let .app fn k := e | return e
  let .const n us := e.getAppFn | return e
  let arity := e.getAppNumArgs
  if n == ``Iff.mp || n == ``Iff.mpr then return iffElim e (n == ``Iff.mp) arity
  if arity == 2 then
    if (n == ``eq_true && k.isAppOfArity ``of_eq_true 2) ||
        (n == ``eq_false && k.isAppOfArity ``of_eq_false 2) then return k.appArg!
  if arity == 3 then
    if (n == ``And.left || n == ``And.right) && k.isAppOfArity ``And.intro 4 then
      return if n == ``And.left then k.appFn!.appArg! else k.appArg!
    if (n == ``Prod.fst || n == ``Prod.snd) && k.isAppOfArity ``Prod.mk 4 then
      return if n == ``Prod.fst then k.appFn!.appArg! else k.appArg!
    if (n == ``Sigma.fst || n == ``Sigma.snd) && k.isAppOfArity ``Sigma.mk 4 then
      return if n == ``Sigma.fst then k.appFn!.appArg! else k.appArg!
    if (n == ``Subtype.val || n == ``Subtype.property) && k.isAppOfArity ``Subtype.mk 4 then
      return if n == ``Subtype.val then k.appFn!.appArg! else k.appArg!
    if n == ``Iff.symm then
      if k.isAppOfArity ``Iff.symm 3 then return k.appArg!
      if isIffRefl k || e.getArg! 0 3 == fn.appArg! then return k
    if n == ``propext && (isIffRefl k || e.getArg! 0 3 == fn.appArg!) then
      return mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkSort Level.zero) (e.getArg! 0 3)
  if arity == 4 then
    let h := fn.appArg!
    if n == ``Eq.symm then
      if k.isAppOfArity ``Eq.symm 4 then return k.appArg!
      if k.isAppOfArity ``Eq.refl 2 then return k
      if e.getArg! 1 4 == h then return mkApp2 (mkConst ``Eq.refl us) (e.getArg! 0 4) h
    if n == ``Iff.intro then
      if e.getArg! 0 4 == e.getArg! 1 4 then return mkApp (mkConst ``Iff.rfl) (e.getArg! 0 4)
      if h.isAppOfArity ``Iff.mp 3 then return h.appArg!
      if k.isAppOfArity ``Iff.mpr 3 then return k.appArg!
    if (n == ``Eq.mp || n == ``Eq.mpr) && (us.isEmpty || us == [Level.zero]) then
      let p := e.getArg! 0 4
      let q := e.getArg! 1 4
      if p == q || h.isAppOfArity ``Eq.refl 2 then return k
      if h.isAppOfArity ``Eq.symm 4 then
        let rev := if n == ``Eq.mp then ``Eq.mpr else ``Eq.mp
        return mkApp4 (mkConst rev us) q p h.appArg! k
      if h.isAppOfArity ``propext 3 then
        let f := if n == ``Eq.mp then ``Iff.mp else ``Iff.mpr
        return iffElim (mkApp4 (mkConst f) p q h.appArg! k) (n == ``Eq.mp) 4
  if arity == 5 && n == ``Iff.trans then
    let p := e.getArg! 0 5
    let q := e.getArg! 1 5
    let r := e.getArg! 2 5
    if p == q || isIffRefl fn.appArg! then return k
    if q == r || isIffRefl k then return fn.appArg!
    if p == r then return mkApp (mkConst ``Iff.rfl) p
  if arity == 6 then
    if n == ``congrArg || n == ``congrFun || n == ``congrFun' then return congrOne e n us
    if (n == ``Eq.rec || n == ``Eq.ndrec) && k.isAppOfArity ``Eq.refl 2 then
      return e.getArg! 3 6
  if arity == 8 && n == ``congr then return congrBoth e us
  if arity == 8 && n == `RHRed.Rewrite.mapLeft then return packedCongr e us false
  if arity == 10 && n == `RHRed.Rewrite.mapBoth then return packedCongr e us true
  return e

-- Check the universe order and positions used above at arbitrary sorts.
section
universe u v
variable {α : Sort u} {β : Sort v} {f g : α → β} {x y : α}

example (h : f = g) (k : x = y) : f x = g y := @congr.{u,v} α β f g x y h k
example (k : x = y) : f x = f y := @congrArg.{u,v} α β x y f k
example (h : f = g) : f x = g x := @congrFun'.{u,v} α β f g h x
example {B : α → Sort v} {F G : ∀ a, B a} (h : F = G) : F x = G x :=
  @congrFun.{u,v} α B F G h x
end

run_cmd do
  let p := mkConst ``True
  let hp := mkConst ``True.intro
  let q := mkApp2 (mkConst ``And) p p
  let hq := mkApp4 (mkConst ``And.intro) p p hp hp
  let pair := mkApp4 (mkConst ``And.intro) p q hp hq
  unless reduce (mkApp3 (mkConst ``And.left) p q pair) == hp &&
      reduce (.proj ``And 1 pair) == hq do throwError "And projection contraction failed"
  let r := mkApp (mkConst ``Iff.rfl) p
  unless reduce (mkApp4 (mkConst ``Iff.mp) p p r hp) == hp &&
      reduce (mkApp4 (mkConst ``Iff.mpr) p p r hp) == hp do
    throwError "Iff identity contraction failed"

end PrimeRootPacking.Contract
