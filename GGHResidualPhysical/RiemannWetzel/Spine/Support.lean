import RiemannWetzel.Spine.Rigidity
import RiemannWetzel.Spine.Maxima

/-! BX15–16. The sharp support test, cardinal maxima and concentration. -/
noncomputable section
namespace RiemannWetzel
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D : Spectrum} {U : Set ℝ}

theorem infinite_windows {E : Fn} (he : Exact E) (ht : TailAlignment E)
    (h : RW U) : (J U).Infinite := by
  intro hj
  obtain ⟨S,hu,hs,hpc⟩ := h
  exact hu (bx14_tail he.1 ht hpc (fun f hf => (hs f hf).1)
    (fun f hf => same_tail_of_finite he (hs f hf) hj))

theorem bx15 (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.Blocks)
    (ht : TailAlignment D.ref) (U : Set ℝ) :
    (RWjet U ↔ RW U) ∧ (RW U ↔ CH ∧ (J U).Infinite) := by
  have hn : RW U → CH ∧ (J U).Infinite := fun h =>
    ⟨bx11 (P := Confined U) (fun _ hf => hf.1.entire) h,
      infinite_windows (Spectrum.ref_exact hg hx) ht h⟩
  have hs : CH ∧ (J U).Infinite → RWjet U :=
    fun h => Spectrum.jet_family hg hx hb h.1 h.2
  exact ⟨⟨fun h => jet_to_wetzel h, fun h => hs (hn h)⟩,
    ⟨hn, fun h => jet_to_wetzel (hs h)⟩⟩

theorem bx16_sharp (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.Blocks)
    (ha : D.ExactExpansion) (ht : TailAlignment D.ref) (U : Set ℝ) :
    (J U = ∅ → IsGreatest (PCSizes U) 1) ∧
    ((J U).Nonempty → (J U).Finite → IsGreatest (PCSizes U) Cardinal.aleph0) ∧
    ((J U).Infinite → ¬ CH → IsGreatest (PCSizes U) Cardinal.aleph0) ∧
    (CH → (J U).Infinite → IsGreatest (PCSizes U) (Cardinal.aleph 1)) ∧
    ((J U).Nonempty → Cardinal.mk {f : Fn | Confined U f} = Cardinal.continuum) :=
  bx16 U (Spectrum.unique_if_empty hg hx ha) (Spectrum.many hg hx) (bx15 hg hx hb ht U).2

theorem finite_windows_of_bounded (hu : BddAbove U) : (J U).Finite := by
  obtain ⟨M, hM⟩ := hu
  refine ((xi_finiteBands M).image Complex.im).subset ?_
  rintro t ⟨⟨ht, z, hz, he⟩, u, htu, hsub⟩
  have hm : t ≤ M := hM (hsub (show t ∈ Ico t u from ⟨le_rfl,htu⟩))
  exact ⟨z, ⟨hz, by rw [he]; exact ht, he.trans_le hm⟩, he⟩

theorem no_bounded_support {E : Fn} (he : Exact E) (ht : TailAlignment E)
    (hu : BddAbove U) : ¬ RW U :=
  fun h => infinite_windows he ht h (finite_windows_of_bounded hu)

theorem exact_of_subunit {f : Fn} (h : Admissible f) {τ : ℝ} (ht : τ < 1)
    (hsmall : ∀ t : ℝ, 0 < t → (count xi t : ℝ) - count f t ≤ τ) : Exact f := by
  refine ⟨h,?_⟩
  intro t hp
  apply le_antisymm (h.discrepancy t hp).1
  apply le_of_not_gt
  intro hl
  have hNat : count f t + 1 ≤ count xi t := hl
  have hR : (count f t : ℝ) + 1 ≤ count xi t := by exact_mod_cast hNat
  linarith [hsmall t hp]

/-- At each selected height, take an interval inside the open cover,
inside the gap to the next height and shorter than a given positive cap. -/
theorem local_window (hx : D.XiExpansion) {t : ℝ} (ht : Height t)
    {O : Set ℝ} (ho : IsOpen O) (hm : t ∈ O) {cap : ℝ} (hc : 0 < cap) :
    ∃ v, t < v ∧ v < t + cap ∧ Ico t v ⊆ O ∧
      ∀ y, Height y → t < y → v < y := by
  obtain ⟨eps,heps,hball⟩ := Metric.isOpen_iff.mp ho t hm
  obtain ⟨i,hi,hu⟩ : ∃ i, D.g i ≤ t ∧ t < D.g (i+1) := by
    rcases D.cutoff t with h|h
    · obtain ⟨j,hj⟩ := ((Spectrum.bx03 hx).heights t).mp ht
      exact (h.not_ge ((D.sorted (Nat.zero_le j)).trans_eq hj)).elim
    exact h
  obtain ⟨v,hv,hv'⟩ := exists_between
    (lt_min (show t < t+cap by linarith) (lt_min (show t < t+eps by linarith) hu))
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv'
  obtain ⟨hv₃,hv₄⟩ := lt_min_iff.mp hv₂
  refine ⟨v,hv,hv₁,?_,?_⟩
  · rintro x ⟨h₁,h₂⟩
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith
  · intro y hy hty
    obtain ⟨j,hj⟩ := ((Spectrum.bx03 hx).heights y).mp hy
    have hij : i < j := lt_of_not_ge fun h => hty.not_ge
      (hj.symm.trans_le ((D.sorted h).trans hi))
    exact hv₄.trans_le ((D.sorted (Nat.succ_le_of_lt hij)).trans_eq hj)

/-- A common set of arbitrarily small measure with precisely the selected
heights as permitted windows. Outer regularity removes the need to sum widths. -/
theorem bx16_concentration (hg : XiRayGrowth) (hx : D.XiExpansion) (hb : D.Blocks)
    (hc : CH) (S : Set ℝ) (hs : S.Infinite) (hh : ∀ t ∈ S, Height t)
    (cap : ℝ → ℝ) (hp : ∀ t ∈ S, 0 < cap t) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (U : Set ℝ) (v : S → ℝ),
      U = (⋃ t : S, Ico (t : ℝ) (v t)) ∧
      (∀ t : S, (t : ℝ) < v t ∧ v t < (t : ℝ) + cap t) ∧
      (∀ t u : S, (t : ℝ) < u → v t < u) ∧
      J U = S ∧ volume U < ε ∧ RWjet U := by
  classical
  have hsc : S.Countable := (countable_range D.g).mono
    (fun t ht => ((Spectrum.bx03 hx).heights t).mp (hh t ht))
  have hz : volume S = 0 := hsc.measure_zero _
  obtain ⟨O,hso,ho,hvol⟩ := S.exists_isOpen_lt_of_lt ε
    (show volume S < ε by rw [hz]; exact he)
  choose v hv hlo hin hgap using (fun t : S =>
    local_window hx (hh t t.property) ho (hso t.property) (hp t t.property))
  let V := ⋃ t : S, Ico (t : ℝ) (v t)
  have heq : J V = S := by
    ext x
    constructor
    · rintro ⟨ht,y,hy,hw⟩
      obtain ⟨t,hxt⟩ := mem_iUnion.mp (hw (show x ∈ Ico x y from ⟨le_rfl,hy⟩))
      change (t : ℝ) ≤ x ∧ x < v t at hxt
      rcases hxt.1.eq_or_lt with he'|hl
      · exact he' ▸ t.property
      · exact (hxt.2.not_ge (hgap t x ht hl).le).elim
    · intro h
      exact ⟨hh x h, v ⟨x,h⟩, hv ⟨x,h⟩,
        subset_iUnion (fun t : S => Ico (t : ℝ) (v t)) ⟨x,h⟩⟩
  have hsub : V ⊆ O := iUnion_subset hin
  exact ⟨V,v,rfl,fun t => ⟨hv t,hlo t⟩,fun t u h => hgap t u (hh u u.property) h,
    heq, (measure_mono hsub).trans_lt hvol,
    Spectrum.jet_family hg hx hb hc (by rw [heq]; exact hs)⟩

end RiemannWetzel
end
