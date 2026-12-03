import Spine.Bridges.GraphEnergyBalance
namespace AttackOnStokes.Bridges.CriticalBarrier
open MeasureTheory Set
open scoped ENNReal Interval
noncomputable section

/-- Integrated small-data barrier. The positive dissipation density may only
be L¹ in time. No continuity of the high Sobolev norm is needed. -/
theorem budget {T ν D μ : ℝ} (hD : 0 ≤ D) (hμ : 0 ≤ μ) (small : D*μ<ν)
    (a B N : ℝ → ℝ) (hc : ContinuousOn a (Icc 0 T)) (ha : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hB : IntegrableOn B (Icc 0 T)) (hN : IntegrableOn N (Icc 0 T))
    (pos : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ B r)
    (diag : ∀ᵐ r ∂volume.restrict (Icc 0 T), N r ≤ D*a r*B r)
    (balance : ∀ t ∈ Icc 0 T, (a t)^2-μ^2 = ∫ r in Icc 0 t, 2*(-ν*B r+N r)) :
    ∀ t ∈ Icc 0 T, (a t)^2+2*(ν-D*μ)*(∫ r in Icc 0 t, B r) ≤ μ^2 := by
  have sublevel (t : ℝ) (ht : t ∈ Icc 0 T) (L : ℝ) (level : ∀ᵐ r ∂volume.restrict (Icc 0 t), D*a r≤D*L) :
      (a t)^2+2*(ν-D*L)*(∫ r in Icc 0 t, B r) ≤ μ^2 := by
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hb := hB.mono_set hs
    have hi := ((hb.const_mul (-ν)).add (hN.mono_set hs)).const_mul 2
    have h := integral_mono_ae hi (hb.const_mul (-2*(ν-D*L))) (by
      filter_upwards [level,ae_mono (Measure.restrict_mono hs le_rfl) diag,ae_mono (Measure.restrict_mono hs le_rfl) pos] with r hl hn hp
      dsimp only [Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply] at *
      nlinarith [mul_le_mul_of_nonneg_right hl hp])
    change (∫ r in Icc 0 t, 2*(-ν*B r + N r)) ≤ ∫ r in Icc 0 t, (-2*(ν-D*L))*B r at h
    rw [← balance t ht,integral_const_mul] at h; linarith
  by_cases h : D=0
  · intro t ht; exact sublevel t ht μ (.of_forall fun _ => by simp [h])
  have dpos := lt_of_le_of_ne hD (Ne.symm h)
  let L := (μ+ν/D)/2
  have hL : μ<L := by dsimp [L]; linarith [(lt_div_iff₀ dpos).mpr (by linarith : μ*D<ν)]
  have margin : 0<ν-D*L := by
    have H : D*(ν/D)=ν := mul_div_cancel₀ _ (by assumption)
    dsimp [L]; nlinarith
  have bpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ ∫ r in Icc 0 t, B r :=
    integral_nonneg_of_ae (ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) pos)
  have supL : ∀ t ∈ Icc 0 T, a t < L := by
    by_contra! hbad
    obtain ⟨t,ht,hexit⟩ := hbad
    let bad := {r ∈ Icc 0 T | L ≤ a r}
    have closed : IsClosed bad := isClosed_Icc.isClosed_le continuousOn_const hc
    have compact : IsCompact bad := isCompact_Icc.of_isClosed_subset closed (fun _ hx => hx.1)
    obtain ⟨r,hr⟩ := compact.exists_isLeast ⟨t,ht,hexit⟩
    have hpre : ∀ᵐ z ∂volume.restrict (Icc 0 r), D*a z ≤ D*L := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_mono Measure.restrict_le_self (volume.ae_ne r)] with z hz hne
      have ltz := lt_of_le_of_ne hz.2 hne
      have less : a z<L := by
        by_contra! hza
        exact ltz.not_ge (hr.2 (show z∈bad from ⟨⟨hz.1,hz.2.trans hr.1.1.2⟩,hza⟩))
      exact mul_le_mul_of_nonneg_left less.le hD
    have hh := sublevel r hr.1.1 L hpre
    have nonneg := mul_nonneg (by positivity : 0 ≤ 2*(ν-D*L)) (bpos r hr.1.1)
    have gr : μ<a r := hL.trans_le hr.1.2
    nlinarith [mul_pos (sub_pos.mpr gr) (show 0<a r+μ by linarith)]
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : a t≤μ := by
    have hh := sublevel t ht L (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      exact mul_le_mul_of_nonneg_left (supL z ⟨hz.1,hz.2.trans ht.2⟩).le hD)
    have nn := mul_nonneg (by positivity : 0 ≤ 2*(ν-D*L)) (bpos t ht)
    nlinarith [ha t ht]
  intro t ht
  apply sublevel t ht μ; filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact mul_le_mul_of_nonneg_left (bound z ⟨hz.1,hz.2.trans ht.2⟩) hD

#print axioms budget
end
end AttackOnStokes.Bridges.CriticalBarrier