import GL2EligibleCriterion.Spine.Continuation
import GL2EligibleCriterion.Spine.Convolution
import GL2EligibleCriterion.Spine.Diagonal
import GL2EligibleCriterion.Spine.Origin

/-! BX09. The analytic input concerns scalar functions on arbitrary
constituent classes. The missing series and residues are proved here. -/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open GL2Improvement GL2Improvement.Boundary GL2PairingData Filter
open scoped Topology Classical

variable {V : Type*} {I : Type*} {R : Places V} {f : I → V × ℕ → ℝ} {ok : I → Prop}

/-- Only far-right Euler identities are requested. For the diagonal the
ordinary coefficients of −L′ dominate the logarithmic ones. Off the
diagonal the auxiliary product allows a zero at one before the proof. -/
structure RankinFamily (R : Places V) (f : I → V × ℕ → ℝ) (ok : I → Prop) where
  L : I → I → ℂ → ℂ
  hol : ∀ a b, ok a → ok b → AnalyticOnNhd ℂ (L a b) {s : ℂ | 1 < s.re}
  diagonal : ∀ a, ok a → OrdinaryDiagonal R (f a) (L a a)
  off : ∀ a b, ok a → ok b → a ≠ b → ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    L a b s ≠ 0 ∧ HasSum (term R (f a) (f b) s) (negLog (L a b) s)
  simple : ∀ a, ok a → LocalShape (L a a) 0 1 0
  regular : ∀ a b, ok a → ok b → a ≠ b → AnalyticAt ℂ (L a b) 1
  auxiliary : ∀ a b, ok a → ok b → a ≠ b → Auxiliary (L a b)
  line : ∀ a b, ok a → ok b → ∀ t : ℝ, t ≠ 0 → AnalyticAt ℂ (L a b) (edge t)

namespace RankinFamily
variable (P : RankinFamily R f ok) {a b : I}

include P in
theorem summable (ha : ok a) (hb : ok b) (s : ℂ) (hs : 1 < s.re) :
    Summable (term R (f a) (f b) s) :=
  signed_sum
    (diagonal_sum (P.hol a a ha ha).deriv.neg (P.diagonal a ha).majorant s hs)
    (diagonal_sum (P.hol b b hb hb).deriv.neg (P.diagonal b hb).majorant s hs)

theorem far (ha : ok a) (hb : ok b) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re →
      P.L a b s ≠ 0 ∧ negLog (P.L a b) s = ∑' i, term R (f a) (f b) s i := by
  by_cases e : a = b
  · subst b
    exact (P.diagonal a ha).far
  obtain ⟨c, hc⟩ := P.off a b ha hb e
  refine ⟨c, ?_⟩
  intro s hs
  obtain ⟨hn, he⟩ := hc s hs
  exact ⟨hn, he.tsum_eq.symm⟩

theorem identity (ha : ok a) (hb : ok b) (s : ℂ) (hs : 1 < s.re) :
    P.L a b s ≠ 0 ∧ negLog (P.L a b) s = ∑' i, term R (f a) (f b) s i := by
  obtain ⟨c, hc⟩ := P.far ha hb
  exact continue_log (P.hol a b ha hb) (sum_analytic (P.summable ha hb)) hc s hs

theorem series (ha : ok a) (hb : ok b) :
    Expansion (grouped R (f a) (f b)) (negLog (P.L a b)) := by
  apply expansion_of_places
  intro s hs
  rw [(P.identity ha hb s hs).2]
  exact (P.summable ha hb s hs).hasSum

theorem mixed_unit (ha : ok a) (hb : ok b) (hne : a ≠ b) :
    LocalShape (P.L a b) 0 0 0 := by
  have hh := P.regular a b ha hb hne
  have hu := origin_nonzero (P.auxiliary a b ha hb hne) hh
  refine shape_of_unit (V := P.L a b) ?_ ?_ ?_
  · simpa only [edge, Complex.ofReal_zero, zero_mul, add_zero] using hh
  · simpa only [edge, Complex.ofReal_zero, zero_mul, add_zero] using hu
  · exact Eventually.of_forall fun z _ => by rw [pow_zero, mul_one]

/-- Orders are chosen from the local analytic extensions. At t = 0
the separate origin argument supplies the residue. -/
theorem order_exists (ha : ok a) (hb : ok b) (t : ℝ) :
    ∃ k : ℕ, t ≠ 0 → LocalShape (P.L a b) t 0 k := by
  by_cases ht : t = 0
  · exact ⟨0, fun ne => (ne ht).elim⟩
  obtain ⟨k, hk⟩ := shape_of_extension (L := P.L a b) (P.line a b ha hb t ht)
    (Eventually.of_forall fun _ _ => rfl) (fun s hs => (P.identity ha hb s hs).1)
  exact ⟨k, fun _ => hk⟩

def raw (ha : ok a) (hb : ok b) {m : ℕ} (hm : LocalShape (P.L a b) 0 m 0) :
    Factor R (f a) (f b) m where
  H := negLog (P.L a b)
  order t := Classical.choose (P.order_exists ha hb t)
  expansion := P.series ha hb
  origin := by simpa only [Nat.cast_zero, sub_zero] using pole_of_shape hm
  other t ht := by
    simpa only [Nat.cast_zero, zero_sub] using
      pole_of_shape (Classical.choose_spec (P.order_exists ha hb t) ht)

end RankinFamily

section
variable {u v : V × ℕ → ℝ} {m : ℕ}

/-- Each mixed zero occurs twice, so it would contribute at least
eight to a left hand side bounded by six. -/
theorem mixed_order (A : Record R u 1) (B : Record R v 1) (C : Factor R u v 0)
    (t : ℝ) (ht : t ≠ 0) : C.order t = 0 := by
  have h := (toSeries (pairRecord A B C)).order_bound t ht
  change 4 * (A.order t + B.order t + 2 * C.order t) +
    (A.order (2*t) + B.order (2*t) + 2 * C.order (2*t)) ≤ 3 * 2 at h
  omega

def rightPart (H : ℂ → ℂ) (z : ℂ) : ℂ := if 1 < z.re then H z else 0

theorem pole_right {H : ℂ → ℂ} {t r : ℝ} (h : PoleAt H t r) :
    PoleAt (rightPart H) t r := by
  obtain ⟨g, hg, he⟩ := h
  refine ⟨g, hg, ?_⟩
  filter_upwards [he] with z hz
  intro hr
  rw [rightPart, if_pos hr, hz hr]

def normalize (C : Factor R u v m) (hz : ∀ t, t ≠ 0 → C.order t = 0) :
    Factor R u v m where
  H := rightPart C.H
  order := fun _ => 0
  expansion := by
    intro s hs
    rw [rightPart, if_pos hs]
    exact C.expansion s hs
  origin := pole_right C.origin
  other t ht := by
    have h := pole_right (C.other t ht)
    rw [hz t ht] at h
    exact h
end

namespace RankinFamily
variable (P : RankinFamily R f ok) {a b : I}

def selfFactor (ha : ok a) : Record R (f a) 1 :=
  let A := P.raw ha ha (P.simple a ha)
  normalize A (GL2PairingData.single_regular A)

def crossFactor (ha : ok a) (hb : ok b) (hne : a ≠ b) : Factor R (f a) (f b) 0 :=
  let C := P.raw ha hb (P.mixed_unit ha hb hne)
  normalize C (mixed_order (P.selfFactor ha) (P.selfFactor hb) C)

end RankinFamily

/-- The factor, its total function and its entire order function are specified. -/
theorem BX09 (P : RankinFamily R f ok) {a b : I} (ha : ok a) (hb : ok b) :
    ∃ C : Factor R (f a) (f b) (if a = b then 1 else 0),
      C.H = rightPart (negLog (P.L a b)) ∧ C.order = (fun _ => 0) := by
  by_cases e : a = b
  · subst b
    rw [if_pos rfl]
    exact ⟨P.selfFactor ha, rfl, rfl⟩
  · rw [if_neg e]
    exact ⟨P.crossFactor ha hb e, rfl, rfl⟩

end GL2RankinSelbergProducts.Forward
end
