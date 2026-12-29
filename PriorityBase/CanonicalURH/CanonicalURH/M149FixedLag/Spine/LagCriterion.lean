import CanonicalURH.M149FixedLag.Spine.LagComparison

/-! Discrete and limiting implications. Separation suffices to rule out
the failure case. The rate in the successful case is used only for recovery. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag
open Filter

def LateValid (a : ArrayRow) : Prop := ∀ᶠ n in atTop, valid a n
def ZeroCost (a : ArrayRow) : Prop := Tendsto (energy a) atTop (nhds 0)
def Separated (a : ArrayRow) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ energy a n
def Small (a : ArrayRow) : Prop :=
  Tendsto (fun n => (ell n : ℝ) * energy a n) atTop (nhds 0)

/-- Only the bounds from the paper enter here. No claim is made that every
input table is attached to the appropriate cuspidal function. -/
structure Lower (a : ArrayRow) (law : Prop) : Prop where
  regular : LateValid a
  gap : ¬law → Separated a

structure Bounds (a : ArrayRow) (law : Prop) : Prop extends Lower a law where
  rate : law → Small a

theorem ell_gt (m n : ℕ) (h : 2^m < n) : m < ell n :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < (2 : ℕ))).mpr h

theorem small_tail (a : ArrayRow) (hv : LateValid a) (hs : Small a) : DetTail a := by
  unfold Small at hs
  unfold LateValid at hv
  unfold DetTail
  have he : ∀ᶠ n in atTop, (ell n : ℝ) * energy a n < 1 :=
    hs.eventually (gt_mem_nhds zero_lt_one)
  apply eventually_atTop.mp
  filter_upwards [hv, he] with n hn h
  exact (pass_iff a n).mpr ⟨hn,h⟩

theorem small_zero (a : ArrayRow) (hv : LateValid a) (hs : Small a) : ZeroCost a := by
  unfold Small at hs
  unfold LateValid at hv
  unfold ZeroCost
  rw [Metric.tendsto_nhds] at hs ⊢
  intro ε hε
  filter_upwards [hv, eventually_ge_atTop (2 : ℕ), hs ε hε] with n hn h2 he
  have h₀ : 0 < ell n := ell_gt 0 n (show (2 : ℕ)^0 < n from h2)
  have h1 : (1 : ℝ) ≤ ell n := by exact_mod_cast (show 1 ≤ ell n from h₀)
  have hnn := energy_nonneg a hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [Real.dist_eq, sub_zero] at he
  exact lt_of_le_of_lt ((le_mul_of_one_le_left hnn h1).trans (le_abs_self _)) he

theorem separated_not_zero (a : ArrayRow) (h : Separated a) : ¬ ZeroCost a := by
  obtain ⟨δ,hδ,he⟩ := h
  intro hz
  unfold ZeroCost at hz
  have hs : ∀ᶠ n in atTop, energy a n < δ := hz.eventually (gt_mem_nhds hδ)
  obtain ⟨n,hlo,hhi⟩ := (he.and hs).exists
  exact (not_lt_of_ge hlo) hhi

theorem separated_not_cofinal (a : ArrayRow) (h : Separated a) : ¬ DetCofinal a := by
  obtain ⟨δ,hδ,he⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  intro hpass
  obtain ⟨n,hn,hp⟩ := hpass (max N (2^m + 1))
  have hl := hN n ((le_max_left _ _).trans hn)
  have hmn : 2^m < n := (le_max_right _ _).trans hn
  have hm' : (m : ℝ) < ell n := by exact_mod_cast ell_gt m n hmn
  have hh : (1 : ℝ) < (ell n : ℝ) * δ := (div_lt_iff₀ hδ).mp (hm.trans hm')
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (ell n)))
  exact (not_lt_of_ge hh'.le) ((pass_iff a n).mp hp).2

theorem Lower.of_cofinal {a : ArrayRow} {law : Prop} (h : Lower a law)
    (ht : DetCofinal a) : law := by
  by_contra hn
  exact separated_not_cofinal a (h.gap hn) ht

theorem Lower.of_fixed {a : ArrayRow} {law : Prop} (h : Lower a law)
    (ref : ∃ q, ReferenceFilter a q) (hl : LagZero (lags a)) : law := by
  obtain ⟨q,hq⟩ := ref
  by_contra hn
  exact separated_not_zero a (h.gap hn) (energy_zero_of_reference a q h.regular hq hl)

theorem Bounds.cofinal_iff {a : ArrayRow} {law : Prop} (h : Bounds a law) :
    DetCofinal a ↔ law :=
  ⟨h.toLower.of_cofinal, fun hl => tail_cofinal (small_tail a h.regular (h.rate hl))⟩

theorem Bounds.tail_iff {a : ArrayRow} {law : Prop} (h : Bounds a law) :
    DetTail a ↔ law :=
  ⟨fun ht => h.toLower.of_cofinal (tail_cofinal ht), fun hl => small_tail a h.regular (h.rate hl)⟩

theorem Bounds.fixed_iff {a : ArrayRow} {law : Prop} (h : Bounds a law)
    (ref : ∃ q, ReferenceFilter a q) : LagZero (lags a) ↔ law :=
  ⟨h.toLower.of_fixed ref, fun hl => lags_of_energy_zero a h.regular
    (small_zero a h.regular (h.rate hl))⟩

theorem Bounds.det_iff_lags {a : ArrayRow} {law : Prop} (h : Bounds a law)
    (ref : ∃ q, ReferenceFilter a q) :
    DetCofinal a ↔ LagZero (lags a) :=
  h.cofinal_iff.trans (h.fixed_iff ref).symm

end UniversalRHTransfer.FixedLag
end
