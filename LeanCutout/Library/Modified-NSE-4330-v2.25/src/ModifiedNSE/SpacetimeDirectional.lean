import ModifiedNSE.FourierRapid
import ModifiedNSE.PhysicalFourierSynthesis
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod

/-! On the closed forward half-space, differentiation of a rapid Fourier series
in a joint time-space direction gives its two differentiated Fourier series. -/
set_option autoImplicit false

namespace ModifiedNSE.SpacetimeDirectional
noncomputable section

open Set Filter
open PhysicalFourierSynthesis (phase phaseConstant fourierCharacter)
open LatticeMoments (wienerWeight)
open scoped Topology BigOperators

variable {d : ℕ}

def forward (d : ℕ) : Set (ℝ × Periodic.Space d) := Ici (0 : ℝ) ×ˢ univ

def synthesis (c : ℝ → Coeff d) (i : Fin d) (r : Mode d → ℂ) (z : ℝ × Periodic.Space d) : ℂ :=
  PhysicalFourierSynthesis.scalar (fun k => r k * c z.1 k i) (Periodic.quotientPoint z.2)

private def reflect (b : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0 ≤ t then b t else b 0 + b 0 - b (-t)

private theorem reflect_deriv (b v : ℝ → ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt b (v t) (Ici 0) t) (t : ℝ) :
    HasDerivAt (reflect b) (v |t|) t := by
  have hr (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (reflect b) (v s) (Ici 0) s :=
    (h s hs).congr_of_mem (fun x hx => if_pos hx) hs
  have hl (s : ℝ) (hs : s ≤ 0) : HasDerivWithinAt (reflect b) (v (-s)) (Iic 0) s := by
    have hn := (h (-s) (neg_nonneg.mpr hs)).scomp s (hasDerivAt_neg' s).hasDerivWithinAt
      (show MapsTo (fun x : ℝ => -x) (Iic 0) (Ici 0) from by
        intro x hx
        change x ≤ 0 at hx
        change 0 ≤ -x
        exact neg_nonneg.mpr hx)
    have hd : HasDerivWithinAt (fun x => b 0 + b 0 - b (-x)) (v (-s)) (Iic 0) s := by
      simpa only [Function.comp_apply, neg_smul, one_smul, neg_neg] using hn.const_sub (b 0 + b 0)
    apply hd.congr_of_mem _ hs
    intro x hx
    change x ≤ 0 at hx
    rcases eq_or_lt_of_le hx with h0 | hneg
    · subst x
      simp [reflect]
    · simp only [reflect, if_neg hneg.not_ge]
  rcases lt_trichotomy t 0 with hn | h0 | hp
  · rw [abs_of_neg hn]
    exact (hl t hn.le).hasDerivAt (Iic_mem_nhds hn)
  · subst t
    have hu := (hl 0 le_rfl)
    simp only [neg_zero] at hu
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ, abs_zero] using hu.union (hr 0 le_rfl)
  · rw [abs_of_pos hp]
    exact (hr t hp.le).hasDerivAt (Ici_mem_nhds hp)

private theorem reflected_bound (c : ℝ → Coeff d) (hc : FourierRapid.RapidOn c)
    (i : Fin d) (r : Mode d → ℂ) (v : Mode d → ℝ) (hv : ∀ k, 0 ≤ v k)
    (m : ℕ) (A : ℝ) (hA : 0 ≤ A) (hr : ∀ k, v k * ‖r k‖ ≤ A * wienerWeight m k) :
    ∃ D : Mode d → ℝ, Summable D ∧ ∀ k t,
      v k * ‖reflect (fun s => r k * c s k i) t‖ ≤ D k := by
  obtain ⟨B, hB, hb⟩ := FourierRapid.coefficient_majorant hc m
  let f := fun k : Mode d => (wienerWeight (d + 1) k)⁻¹
  let D := fun k => A * (B * f k)
  have hs : Summable D := ((FourierEvolutionLimit.inverse_weight_summable d).mul_left B).mul_left A
  have hD (k : Mode d) : 0 ≤ D k := mul_nonneg hA (mul_nonneg hB (inv_nonneg.mpr
    (LatticeMoments.weight_nonneg _ _)))
  have hnorm (k : Mode d) (t : ℝ) (ht : 0 ≤ t) : v k * ‖r k * c t k i‖ ≤ D k := by
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hr k) (norm_nonneg _)).trans
      (by simpa only [D, mul_assoc] using mul_le_mul_of_nonneg_left (hb t ht k i) hA)
  refine ⟨fun k => D k + D k + D k, (hs.add hs).add hs, ?_⟩
  intro k t
  by_cases ht : 0 ≤ t
  · rw [reflect, if_pos ht]
    linarith only [hnorm k t ht, hD k]
  · rw [reflect, if_neg ht]
    have hi : ‖r k * c 0 k i + r k * c 0 k i - r k * c (-t) k i‖ ≤
        ‖r k * c 0 k i‖ + ‖r k * c 0 k i‖ + ‖r k * c (-t) k i‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h := mul_le_mul_of_nonneg_left hi (hv k)
    rw [mul_add, mul_add] at h
    exact h.trans (add_le_add (add_le_add (hnorm k 0 le_rfl) (hnorm k 0 le_rfl))
      (hnorm k (-t) (neg_nonneg.mpr (le_of_not_ge ht))))

private theorem phase_multiplier (r : Mode d → ℂ) (m : ℕ) (A : ℝ)
    (hA : 0 ≤ A) (hr : ∀ k, ‖r k‖ ≤ A * wienerWeight m k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖phase k‖ * ‖r k‖ ≤ B * wienerWeight (m+1) k := by
  have hC : 0 ≤ phaseConstant d := by
    unfold PhysicalFourierSynthesis.phaseConstant
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨phaseConstant d * A, mul_nonneg hC hA, ?_⟩
  intro k
  have hP : ‖phase k‖ ≤ phaseConstant d * wienerWeight 1 k := by
    simpa only [LatticeMoments.wienerWeight, pow_one] using PhysicalFourierSynthesis.phase_norm_le k
  have ht := mul_le_mul hP (hr k) (norm_nonneg _) (mul_nonneg hC (LatticeMoments.weight_nonneg _ _))
  rw [FourierRapid.weight_orders_add]
  calc
    _ ≤ _ := ht
    _ = _ := by ring

theorem directional_multiplier (r : Mode d → ℂ) (m : ℕ) (A : ℝ)
    (hA : 0 ≤ A) (hr : ∀ k, ‖r k‖ ≤ A * wienerWeight m k) (v : Periodic.Space d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖phase k v * r k‖ ≤ B * wienerWeight (m+1) k := by
  obtain ⟨B, hB, hb⟩ := phase_multiplier r m A hA hr
  refine ⟨‖v‖ * B, mul_nonneg (norm_nonneg _) hB, ?_⟩
  intro k
  rw [norm_mul]
  calc
    _ ≤ (‖phase k‖ * ‖v‖) * ‖r k‖ := mul_le_mul_of_nonneg_right ((phase k).le_opNorm v) (norm_nonneg _)
    _ = ‖v‖ * (‖phase k‖ * ‖r k‖) := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb k) (norm_nonneg v)

private abbrev Domain (d : ℕ) := ℝ × Periodic.Space d
private def timeMap (d : ℕ) : Domain d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (Periodic.Space d))
private def spaceMap (d : ℕ) := ContinuousLinearMap.snd ℝ ℝ (Periodic.Space d)

private def derivTerm (k : Mode d) (b v : ℝ → ℂ) (z : Domain d) : Domain d →L[ℝ] ℂ :=
  (fourierCharacter k z.2 * v |z.1|) • timeMap d +
    (fourierCharacter k z.2 * reflect b z.1) • ((phase k).comp (spaceMap d))

private theorem term_deriv (k : Mode d) (b v : ℝ → ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt b (v t) (Ici 0) t) (z : Domain d) :
    HasFDerivAt (fun z : Domain d => fourierCharacter k z.2 * reflect b z.1)
      (derivTerm k b v z) z := by
  have hF := (PhysicalFourierSynthesis.fourierCharacter_hasFDerivAt k z.2).comp z hasFDerivAt_snd
  have hB := ((reflect_deriv b v h z.1).hasFDerivAt).comp z hasFDerivAt_fst
  refine (hF.mul hB).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  simp only [derivTerm, timeMap, spaceMap, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, Function.comp_apply]
  ring

private theorem derivTerm_bound (k : Mode d) (b v : ℝ → ℂ) (z : Domain d) :
    ‖derivTerm k b v z‖ ≤ ‖v |z.1|‖ * ‖timeMap d‖ +
      (‖phase k‖ * ‖reflect b z.1‖) * ‖spaceMap d‖ := by
  unfold derivTerm
  apply (norm_add_le _ _).trans
  simp only [norm_smul, norm_mul, PhysicalFourierSynthesis.fourierCharacter_norm, one_mul]
  apply add_le_add le_rfl
  calc
    _ ≤ ‖reflect b z.1‖ * (‖phase k‖ * ‖spaceMap d‖) :=
      mul_le_mul_of_nonneg_left ((phase k).opNorm_comp_le _) (norm_nonneg _)
    _ = _ := by ring

theorem directional (c c' : ℝ → Coeff d) (hc : FourierRapid.RapidOn c) (hc' : FourierRapid.RapidOn c')
    (hder : ∀ k i t, 0 ≤ t → HasDerivWithinAt (fun s => c s k i) (c' t k i) (Ici 0) t)
    (i : Fin d) (r : Mode d → ℂ) (m : ℕ) (A : ℝ)
    (hA : 0 ≤ A) (hr : ∀ k, ‖r k‖ ≤ A * wienerWeight m k) :
    DifferentiableOn ℝ (synthesis c i r) (forward d) ∧ ∀ z ∈ forward d, ∀ y : ℝ × Periodic.Space d,
      fderivWithin ℝ (synthesis c i r) (forward d) z y =
        (y.1 : ℂ) * synthesis c' i r z + synthesis c i (fun k => phase k y.2 * r k) z := by
  let b := fun k t => r k * c t k i
  let v := fun k t => r k * c' t k i
  let ch := fun k (z : Domain d) => fourierCharacter k z.2
  obtain ⟨D₀, hD₀, hb₀⟩ := reflected_bound c hc i r (fun _ => 1) (fun _ => zero_le_one)
    m A hA (fun k => by simpa only [one_mul] using hr k)
  obtain ⟨D₁, hD₁, hb₁⟩ := reflected_bound c' hc' i r (fun _ => 1) (fun _ => zero_le_one)
    m A hA (fun k => by simpa only [one_mul] using hr k)
  obtain ⟨P, hP, hpr⟩ := phase_multiplier r m A hA hr
  obtain ⟨Dₓ, hDₓ, hbₓ⟩ := reflected_bound c hc i r (fun k => ‖phase k‖) (fun _ => norm_nonneg _)
    (m+1) P hP hpr
  have hu (k : Mode d) (t : ℝ) : ‖reflect (b k) t‖ ≤ D₀ k := by
    simpa only [one_mul] using hb₀ k t
  have hv (k : Mode d) (t : ℝ) : ‖v k |t|‖ ≤ D₁ k := by
    simpa only [one_mul, reflect, if_pos (abs_nonneg t)] using hb₁ k |t|
  let D := fun k => D₁ k * ‖timeMap d‖ + Dₓ k * ‖spaceMap d‖
  have hD : Summable D := (hD₁.mul_right _).add (hDₓ.mul_right _)
  have hdiff (k : Mode d) (z : Domain d) : HasFDerivAt (fun w => ch k w * reflect (b k) w.1)
      (derivTerm k (b k) (v k) z) z := by
    apply term_deriv
    intro t ht
    exact (hder k i t ht).const_mul (r k)
  have hdb (k : Mode d) (z : Domain d) : ‖derivTerm k (b k) (v k) z‖ ≤ D k :=
    (derivTerm_bound k _ _ z).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hv k z.1) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hbₓ k z.1) (norm_nonneg _)))
  have hval (z : Domain d) : Summable (fun k => ch k z * reflect (b k) z.1) :=
    hD₀.of_norm_bounded (fun k => by
      simpa only [ch, norm_mul, PhysicalFourierSynthesis.fourierCharacter_norm, one_mul] using hu k z.1)
  have hsum (z : Domain d) (hz : z ∈ forward d) :
      HasFDerivWithinAt (synthesis c i r)
        (∑' k, derivTerm k (b k) (v k) z) (forward d) z := by
    have ha := (hasFDerivAt_tsum hD hdiff hdb (hval (0 : Domain d)) z).hasFDerivWithinAt (s := forward d)
    apply ha.congr' _ hz
    intro w hw
    have hw0 : 0 ≤ w.1 := Set.mem_Ici.mp hw.1
    unfold synthesis PhysicalFourierSynthesis.scalar
    apply tsum_congr
    intro k
    simp only [ch, b, PhysicalFourierSynthesis.character_eq_torus, reflect, if_pos hw0]
  refine ⟨fun z hz => (hsum z hz).differentiableWithinAt, ?_⟩
  intro z hz y
  have hz0 : 0 ≤ z.1 := Set.mem_Ici.mp hz.1
  have hUD : UniqueDiffOn ℝ (forward d) := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  rw [(hsum z hz).fderivWithin (hUD z hz)]
  have hDs : Summable (fun k => derivTerm k (b k) (v k) z) :=
    hD.of_norm_bounded (fun k => hdb k z)
  have hE := (ContinuousLinearMap.apply ℝ ℂ y).map_tsum hDs
  change (∑' k, derivTerm k (b k) (v k) z) y = _
  calc
    _ = ∑' k, (derivTerm k (b k) (v k) z) y := hE
    _ = ∑' k, ((y.1 : ℂ) * (ch k z * v k z.1) + ch k z * (phase k y.2 * b k z.1)) := by
      apply tsum_congr
      intro k
      simp only [derivTerm, timeMap, spaceMap, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul, ch, reflect,
        if_pos hz0, abs_of_nonneg hz0]
      ring
    _ = _ := by
      have htime : Summable (fun k => ch k z * v k z.1) :=
        hD₁.of_norm_bounded (fun k => by
          simpa only [ch, norm_mul, PhysicalFourierSynthesis.fourierCharacter_norm, one_mul,
            abs_of_nonneg hz0] using hv k z.1)
      have hspace : Summable (fun k => ch k z * (phase k y.2 * b k z.1)) := by
        apply (hDₓ.mul_right ‖y.2‖).of_norm_bounded
        intro k
        rw [norm_mul, show ‖ch k z‖ = 1 from PhysicalFourierSynthesis.fourierCharacter_norm _ _,
          one_mul, norm_mul]
        have hs := hbₓ k z.1
        rw [reflect, if_pos hz0] at hs
        calc
          _ ≤ (‖phase k‖ * ‖y.2‖) * ‖b k z.1‖ :=
            mul_le_mul_of_nonneg_right ((phase k).le_opNorm _) (norm_nonneg _)
          _ = (‖phase k‖ * ‖b k z.1‖) * ‖y.2‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      rw [(htime.mul_left (y.1 : ℂ)).tsum_add hspace, tsum_mul_left]
      unfold synthesis PhysicalFourierSynthesis.scalar
      simp only [ch, b, v, PhysicalFourierSynthesis.character_eq_torus, mul_assoc]

end
end ModifiedNSE.SpacetimeDirectional
