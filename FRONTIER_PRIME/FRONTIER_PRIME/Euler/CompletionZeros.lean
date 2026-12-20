import FRONTIER_PRIME.ExpandedBoundary

/-! Any continuous symmetric completion with the required agreement
has no zeros outside the open strip, including the two endpoints.
The real residue limit determines its nonzero value at one. -/

namespace FrontierPrime.Expanded
open Filter TheEndOfRH NumberField
open scoped Topology
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K]
variable (F : DedekindContinuation K) {Q : ℂ → ℂ} {r c : ℕ} {δ : ℝ}

noncomputable def regularFactor (r c : ℕ) (δ : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (z * ((δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ))) *
    Complex.Gamma (z / 2) ^ r * Complex.Gamma z ^ c

private theorem completion_factor (r c : ℕ) (δ : ℝ) (z : ℂ) :
    completed r c δ F.value z = regularFactor r c δ z * ((z - 1) * F.value z) := by
  unfold completed regularFactor
  ring

private theorem regularFactor_ne (r c : ℕ) (δ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    regularFactor r c δ z ≠ 0 := by
  have hn : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hhalf : 0 < (z / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hz (by norm_num)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn (Complex.exp_ne_zero _))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos hhalf)))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos hz))

private theorem regularFactor_cont (r c : ℕ) (δ : ℝ) :
    ContinuousAt (regularFactor r c δ) 1 := by
  have hg {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply Complex.differentiableAt_Gamma
    intro k hk
    rw [hk, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) hz
  have hh : ContinuousAt (fun z : ℂ => Complex.Gamma (z / 2)) 1 :=
    (hg (z := (1 : ℂ) / 2) (by rw [Complex.div_ofNat_re, Complex.one_re]; norm_num)).comp
      (f := fun z : ℂ => z / 2) 1 (by fun_prop)
  let a := (δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ)
  have hp : ContinuousAt (fun z : ℂ => z * Complex.exp (z * a)) 1 := by fun_prop
  exact (hp.mul (hh.pow r)).mul
    ((hg (z := 1) (by norm_num)).pow c)

theorem completion_at_one (ha : ContinuousAt Q 1)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z = completed r c δ F.value z) :
    Q 1 = regularFactor r c δ 1 * (dedekindZeta_residue K : ℂ) := by
  have hcast : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  refine tendsto_nhds_unique (ha.tendsto.comp hcast) ?_
  refine (((regularFactor_cont r c δ).tendsto.comp hcast).mul
    (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < x at hx
  have h : 1 < (x : ℂ).re := hx
  have hn : (x : ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  simp only [Function.comp_apply, hc _ (zero_lt_one.trans h) hn,
    completion_factor, F.euler_agreement _ h]

theorem completion_zero_iff (ha : ContinuousAt Q 1)
    (hc : ∀ z : ℂ, 0 < z.re → z ≠ 1 → Q z = completed r c δ F.value z)
    (hs : ∀ z : ℂ, Q (1 - z) = Q z) (z : ℂ) :
    Q z = 0 ↔ InCriticalStrip z ∧ F.value z = 0 := by
  have hn (w : ℂ) (hw : 1 ≤ w.re) : Q w ≠ 0 := by
    by_cases hw1 : w = 1
    · rw [hw1, completion_at_one F ha hc]
      exact mul_ne_zero (regularFactor_ne r c δ (by norm_num))
        (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
    have hw0 := zero_lt_one.trans_le hw
    rw [hc w hw0 hw1, completion_factor]
    exact mul_ne_zero (regularFactor_ne r c δ hw0)
      (mul_ne_zero (sub_ne_zero.mpr hw1) (continuation_nonzero_ge_one K F hw hw1))
  have hz (h : InCriticalStrip z) : Q z = 0 ↔ F.value z = 0 := by
    have hz1 : z ≠ 1 := by
      intro he
      have hh := h.2
      rw [he, Complex.one_re] at hh
      exact lt_irrefl _ hh
    rw [hc z h.1 hz1, completion_factor, mul_eq_zero,
      or_iff_right (regularFactor_ne r c δ h.1), mul_eq_zero, or_iff_right (sub_ne_zero.mpr hz1)]
  refine ⟨fun h => ?_, fun h => (hz h.1).mpr h.2⟩
  have hlo : 0 < z.re := by
    by_contra! hle
    exact hn (1 - z) (by rw [Complex.sub_re, Complex.one_re]; linarith) ((hs z).trans h)
  have hhi : z.re < 1 := lt_of_not_ge (fun hge => hn z hge h)
  exact ⟨⟨hlo,hhi⟩, (hz ⟨hlo,hhi⟩).mp h⟩

end FrontierPrime.Expanded
