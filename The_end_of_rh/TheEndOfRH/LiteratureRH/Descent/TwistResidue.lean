import TheEndOfRH.LiteratureRH.Descent.TwistMean
import TheEndOfRH.LiteratureRH.Descent.TwistBalance
import Mathlib.NumberTheory.LSeries.Linearity

/-! No continuation or boundary regularity of Dedekind zeta is assumed here.
The ideal counting asymptotic implies zero radial residue off the real axis. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.TwistResidue
open Filter Asymptotics NumberField Ideal TwistMean UnitaryTwists
open scoped Topology

theorem twist_term (a : ℕ → ℂ) (s z : ℂ) :
    LSeries.term (fun n => a n * (n : ℂ) ^ (-z)) s = LSeries.term a (s+z) := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    Complex.cpow_add (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem centered (a : ℕ → ℂ) (l : ℂ)
    (ha : Tendsto (fun n => S a n / n) atTop (𝓝 l)) :
    Tendsto (fun n => S (a - l • (1 : ℕ → ℂ)) n / n) atTop (𝓝 0) := by
  have ht := ha.sub_const l
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [S, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ h]

theorem vertical (a : ℕ → ℂ) (l : ℂ)
    (ha : Tendsto (fun n => S a n / n) atTop (𝓝 l))
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s)
    (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun x : ℝ => PoleBalance.dx x * LSeries a (shift u x))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  let z : ℂ := (u : ℂ) * Complex.I
  let b := a - l • (1 : ℕ → ℂ)
  let c (n : ℕ) := b n * (n : ℂ) ^ (-z)
  have hc : Tendsto (fun n => (∑ k ∈ Finset.Icc 1 n, c k) / (n : ℂ)) atTop (𝓝 0) := by
    simp only [← sum_eq]
    exact mean_zero b (centered a l ha) (-z) (by simp [z, Complex.mul_I_re])
  have hone (s : ℂ) (h : 1 < s.re) : LSeriesSummable (1 : ℕ → ℂ) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp) h
  have hsum (x : ℝ) (hx : 1 < x) : LSeriesSummable c x := by
    change Summable (LSeries.term (fun n => b n * (n : ℂ) ^ (-z)) x)
    rw [twist_term]
    have h : 1 < (shift u x).re := by simpa using hx
    exact (hs _ h).sub ((hone _ h).smul l)
  have ht := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div hc hsum
  have hz : shift u 1 ≠ 1 := by
    intro he
    exact hu (by simpa [shift, Complex.mul_I_im] using congrArg Complex.im he)
  have hv : Tendsto (fun x : ℝ => shift u x) (𝓝[>] (1 : ℝ)) (𝓝 (shift u 1)) :=
    PoleBalance.right.add_const _
  have hw := PoleBalance.dx_zero.mul
    (((differentiableAt_riemannZeta hz).continuousAt.tendsto.comp hv).const_mul l)
  rw [zero_mul] at hw
  have hl := ht.add hw
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : 1 < (shift u x).re := by simpa using (show 1 < x from hx)
  have he : LSeries c x = LSeries b (shift u x) :=
    congrArg (fun v : ℕ → ℂ => ∑' n, v n) (twist_term b x z)
  have hb : LSeries b (shift u x) = LSeries a (shift u x) - l * riemannZeta (shift u x) := by
    rw [show b = a - l • (1 : ℕ → ℂ) from rfl, LSeries_sub (hs _ h) ((hone _ h).smul l),
      LSeries_smul, LSeries_one_eq_riemannZeta h]
  simp only [he, hb, Function.comp_apply, PoleBalance.dx, Complex.ofReal_sub, Complex.ofReal_one] <;> ring

variable (K : Type) [Field K] [NumberField K]

def ideals (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}

theorem mean :
    Tendsto (fun n => (∑ k ∈ Finset.Icc 1 n, ideals K k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  unfold ideals
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem off_axis (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun x : ℝ => PoleBalance.dx x * dedekindZeta K (shift u x))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hm := mean K
  have ht : Tendsto (fun n => S (fun k => (ideals K k : ℂ)) n / n) atTop
      (𝓝 (dedekindZeta_residue K : ℂ)) :=
    hm.ofReal.congr fun n => by simp [sum_eq]
  have hs (s : ℂ) (h : 1 < s.re) : LSeriesSummable (fun k => (ideals K k : ℂ)) s := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
      (fun k => show 0 ≤ ideals K k from Nat.cast_nonneg _) zero_le_one h
    exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hm)
  simpa only [dedekindZeta, ideals, Complex.ofReal_natCast] using vertical _ _ ht hs u hu

#print axioms vertical
#print axioms off_axis
end TheEndOfRH.LiteratureRH.Descent.TwistResidue
