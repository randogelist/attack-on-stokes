import RHRed.Rewrite
import PrimeRootPacking.Fusion

/-! Further postorder contractions for the PrimeRoot proof.
Use after RHRed.Rewrite.shrink, on the rebuilt application v, as
`Fusion.fuse (Extra.reduce v)`. Each match consumes an existing subproof.
The new helpers use the same domain and codomain universe order as the
original congruences. No metavariables or type inference are needed. -/

namespace PrimeRootPacking.Extra
open Lean

section Binary
universe u v w
variable {α : Sort u} {β : Sort v} {γ : Sort w}

theorem leftCast (f : α → β → Prop) {x y : α} (a : β)
    (h : x = y) (p : f x a) : f y a :=
  Eq.mp (RHRed.Rewrite.mapLeft f a h) p

theorem leftBack (f : α → β → Prop) {x y : α} (a : β)
    (h : x = y) (p : f y a) : f x a :=
  Eq.mpr (RHRed.Rewrite.mapLeft f a h) p

theorem bothCast (f : α → β → Prop) {x y : α} {a b : β}
    (h : x = y) (i : a = b) (p : f x a) : f y b :=
  Eq.mp (RHRed.Rewrite.mapBoth f h i) p

theorem bothBack (f : α → β → Prop) {x y : α} {a b : β}
    (h : x = y) (i : a = b) (p : f y b) : f x a :=
  Eq.mpr (RHRed.Rewrite.mapBoth f h i) p

theorem leftThen (f : α → β → γ) {x y : α} (a : β) {z : γ}
    (h : x = y) (k : f y a = z) : f x a = z :=
  (RHRed.Rewrite.mapLeft f a h).trans k

theorem thenLeft (f : α → β → γ) {x y : α} (a : β) {z : γ}
    (h : x = y) (k : z = f x a) : z = f y a :=
  k.trans (RHRed.Rewrite.mapLeft f a h)

theorem bothThen (f : α → β → γ) {x y : α} {a b : β} {z : γ}
    (h : x = y) (i : a = b) (k : f y b = z) : f x a = z :=
  (RHRed.Rewrite.mapBoth f h i).trans k

theorem thenBoth (f : α → β → γ) {x y : α} {a b : β} {z : γ}
    (h : x = y) (i : a = b) (k : z = f x a) : z = f y b :=
  k.trans (RHRed.Rewrite.mapBoth f h i)

end Binary

theorem four.{u} {α : Sort u} {a b c d e : α}
    (h : a = b) (i : b = c) (j : c = d) (k : d = e) : a = e :=
  (RHRed.Rewrite.chain h i j).trans k

theorem five.{u} {α : Sort u} {a b c d e f : α}
    (h : a = b) (i : b = c) (j : c = d) (k : d = e) (l : e = f) : a = f :=
  (RHRed.Rewrite.chain h i j).trans (k.trans l)

theorem twoCast {p q r : Prop} (h : p = q) (i : q = r) (a : p) : r :=
  Eq.mp (h.trans i) a

theorem twoBack {p q r : Prop} (h : p = q) (i : q = r) (a : r) : p :=
  Eq.mpr (h.trans i) a

theorem threeCast {p q r s : Prop} (h : p = q) (i : q = r) (j : r = s) (a : p) : s :=
  Eq.mp (RHRed.Rewrite.chain h i j) a

theorem threeBack {p q r s : Prop} (h : p = q) (i : q = r) (j : r = s) (a : s) : p :=
  Eq.mpr (RHRed.Rewrite.chain h i j) a

/-- A binary congruence already supplies both endpoints of the cast.
Do not use the Prop lemmas for higher-sort casts. -/
private def castStep (e : Expr) (forward : Bool) : Expr := Id.run do
  let h := e.appFn!.appArg!
  let p := e.appArg!
  if h.isAppOfArity ``RHRed.Rewrite.mapLeft 8 then
    unless h.getArg! 2 8 == mkSort .zero do return e
    let [u, v, _] := h.getAppFn.constLevels! | return e
    let n := if forward then ``leftCast else ``leftBack
    return mkApp8 (mkConst n [u, v]) (h.getArg! 0 8) (h.getArg! 1 8)
      (h.getArg! 3 8) (h.getArg! 4 8) (h.getArg! 5 8) (h.getArg! 6 8) h.appArg! p
  if h.isAppOfArity ``RHRed.Rewrite.mapBoth 10 then
    unless h.getArg! 2 10 == mkSort .zero do return e
    let [u, v, _] := h.getAppFn.constLevels! | return e
    let n := if forward then ``bothCast else ``bothBack
    return mkApp10 (mkConst n [u, v]) (h.getArg! 0 10) (h.getArg! 1 10)
      (h.getArg! 3 10) (h.getArg! 4 10) (h.getArg! 5 10) (h.getArg! 6 10)
      (h.getArg! 7 10) (h.getArg! 8 10) h.appArg! p
  if h.isAppOfArity ``Eq.trans 6 && h.getArg! 0 6 == mkSort .zero then
    let n := if forward then ``twoCast else ``twoBack
    return mkApp6 (mkConst n) (h.getArg! 1 6) (h.getArg! 2 6)
      (h.getArg! 3 6) (h.getArg! 4 6) h.appArg! p
  if h.isAppOfArity ``RHRed.Rewrite.chain 8 && h.getArg! 0 8 == mkSort .zero then
    let n := if forward then ``threeCast else ``threeBack
    return mkApp8 (mkConst n) (h.getArg! 1 8) (h.getArg! 2 8) (h.getArg! 3 8)
      (h.getArg! 4 8) (h.getArg! 5 8) (h.getArg! 6 8) h.appArg! p
  return e

/-- Fuse either endpoint of a transitivity proof with a binary congruence. -/
private def adjacent (h k z : Expr) (first : Bool) : Option Expr := do
  if h.isAppOfArity ``RHRed.Rewrite.mapLeft 8 then
    let n := if first then ``leftThen else ``thenLeft
    return mkApp10 (mkConst n h.getAppFn.constLevels!) (h.getArg! 0 8)
      (h.getArg! 1 8) (h.getArg! 2 8) (h.getArg! 3 8) (h.getArg! 4 8)
      (h.getArg! 5 8) (h.getArg! 6 8) z h.appArg! k
  if h.isAppOfArity ``RHRed.Rewrite.mapBoth 10 then
    let n := if first then ``bothThen else ``thenBoth
    return mkAppN (mkConst n h.getAppFn.constLevels!) #[
      h.getArg! 0 10, h.getArg! 1 10, h.getArg! 2 10, h.getArg! 3 10,
      h.getArg! 4 10, h.getArg! 5 10, h.getArg! 6 10, h.getArg! 7 10,
      z, h.getArg! 8 10, h.appArg!, k]
  none

private def transStep (e : Expr) (us : List Level) : Expr := Id.run do
  let h := e.getArg! 4 6
  let k := e.appArg!
  if h.isAppOfArity ``congrArg 6 && k.isAppOfArity ``congrArg 6 &&
      h.getArg! 4 6 == k.getArg! 4 6 && h.getArg! 3 6 == k.getArg! 2 6 &&
      h.getArg! 0 6 == k.getArg! 0 6 && h.getArg! 1 6 == k.getArg! 1 6 then
    return mkApp8 (mkConst ``Fusion.mapTrans h.getAppFn.constLevels!)
      (h.getArg! 0 6) (h.getArg! 1 6) (h.getArg! 2 6) (h.getArg! 3 6)
      (k.getArg! 3 6) (h.getArg! 4 6) h.appArg! k.appArg!
  if h.isAppOfArity ``RHRed.Rewrite.chain 8 then
    return mkApp10 (mkConst ``four us) (e.getArg! 0 6) (e.getArg! 1 6)
      (h.getArg! 2 8) (h.getArg! 3 8) (e.getArg! 2 6) (e.getArg! 3 6)
      (h.getArg! 5 8) (h.getArg! 6 8) h.appArg! k
  if k.isAppOfArity ``RHRed.Rewrite.chain 8 then
    return mkApp10 (mkConst ``four us) (e.getArg! 0 6) (e.getArg! 1 6)
      (e.getArg! 2 6) (k.getArg! 2 8) (k.getArg! 3 8) (e.getArg! 3 6)
      h (k.getArg! 5 8) (k.getArg! 6 8) k.appArg!
  -- Leave final equality-to-True contractions to Fusion.closingEq.
  if k.isAppOfArity ``eq_self 2 then return e
  if let some v := adjacent h k (e.getArg! 3 6) true then return v
  if let some v := adjacent k h (e.getArg! 1 6) false then return v
  return e

/-- After Rewrite.shrink, long chains have nested triples. Expand only
one such triple. Their shared endpoint is already a parent argument. -/
private def chainStep (e : Expr) (us : List Level) : Expr := Id.run do
  let h := e.getArg! 5 8
  let i := e.getArg! 6 8
  let j := e.appArg!
  if h.isAppOfArity ``RHRed.Rewrite.chain 8 then
    return mkAppN (mkConst ``five us) #[
      e.getArg! 0 8, e.getArg! 1 8, h.getArg! 2 8, h.getArg! 3 8,
      e.getArg! 2 8, e.getArg! 3 8, e.getArg! 4 8,
      h.getArg! 5 8, h.getArg! 6 8, h.appArg!, i, j]
  if j.isAppOfArity ``RHRed.Rewrite.chain 8 then
    return mkAppN (mkConst ``five us) #[
      e.getArg! 0 8, e.getArg! 1 8, e.getArg! 2 8, e.getArg! 3 8,
      j.getArg! 2 8, j.getArg! 3 8, e.getArg! 4 8,
      h, i, j.getArg! 5 8, j.getArg! 6 8, j.appArg!]
  if i.isAppOfArity ``RHRed.Rewrite.chain 8 then
    return mkAppN (mkConst ``five us) #[
      e.getArg! 0 8, e.getArg! 1 8, e.getArg! 2 8, i.getArg! 2 8,
      i.getArg! 3 8, e.getArg! 3 8, e.getArg! 4 8,
      h, i.getArg! 5 8, i.getArg! 6 8, i.appArg!, j]
  return e

def reduce (e : Expr) : Expr := Id.run do
  let .app _ k := e | return e
  let .const n us := e.getAppFn | return e
  if n == ``Eq.trans && e.getAppNumArgs == 6 then return transStep e us
  if n == ``RHRed.Rewrite.chain && e.getAppNumArgs == 8 then return chainStep e us
  if (n == ``Eq.mp || n == ``Eq.mpr) && e.getAppNumArgs == 4 then
    return castStep e (n == ``Eq.mp)
  if n == ``Eq.symm && e.getAppNumArgs == 4 && k.isAppOfArity ``congrArg 6 then
    return mkApp6 (mkConst ``Fusion.mapSymm k.getAppFn.constLevels!)
      (k.getArg! 0 6) (k.getArg! 1 6) (k.getArg! 2 6) (k.getArg! 3 6)
      (k.getArg! 4 6) k.appArg!
  if (n == ``Eq.rec || n == ``Eq.ndrec) && e.getAppNumArgs == 6 &&
      e.getArg! 1 6 == e.getArg! 4 6 then
    return e.getArg! 3 6
  return e

end PrimeRootPacking.Extra
