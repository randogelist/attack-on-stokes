import Spine.WXCut
import Spine.HalfSector
import Spine.HalfBox

/-! Local saturation of the sharp moving partition. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem wx_cell_bound_of_rate {Γ : Set ℝ} (hm : MeasurableSet Γ) (p : TrigPoly)
    {a b t c : ℝ} (hab : a < b) (hw : HalfWeight (sectorWeight Γ a b) t)
    (hz : (∫ x in a..b, diskDensity Γ x * trigEval p x) = 0)
    (hc : 0 ≤ c) (hr : ∀ (v : ℕ → ℝ) (N : ℕ), ∃ d : ℝ,
      halfMass (sectorWeight Γ a b) (fun x => halfSeries v N x - d) ≤ c * halfCost v N) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x)^2) ≤
      (b-a)*c/Real.pi * ∫ x in a..b, angularEnergy p x := by
  let f (x : ℝ) := trigEval p (a + (b-a)/Real.pi * x)
  have hf : Continuous f := (analyticOnNhd_trigEval p).continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have hs (g : ℝ → ℝ) :
      (∫ x in a..b, g x) = (b-a)/Real.pi * ∫ x in (0 : ℝ)..Real.pi,
        g (a + (b-a)/Real.pi * x) := by
    rw [half_angular_substitution, div_mul_cancel₀ _ Real.pi_pos.ne',
      add_comm a (b-a), sub_add_cancel]
  rw [hs] at hz
  have hz' := (mul_eq_zero.mp hz).resolve_left (div_pos (sub_pos.mpr hab) Real.pi_pos).ne'
  have he : halfMass (sectorWeight Γ a b) f ≤ c * ∫ x in a..b, angularEnergy p x := by
    apply halfTransfer hw hf hz'
    intro N
    obtain ⟨d, hd⟩ := hr (halfCoeff f) N
    exact ⟨d, hd.trans (mul_le_mul_of_nonneg_left (halfTrace_sector p hab N) hc)⟩
  rw [hs, show (b-a) * c / Real.pi = (b-a) / Real.pi * c by ring,
    mul_assoc ((b-a) / Real.pi) c]
  exact mul_le_mul_of_nonneg_left he (div_pos (sub_pos.mpr hab) Real.pi_pos).le

namespace WXCut

variable {k : ℕ} {Γ : Set ℝ} {α q : ℝ} (C : WXCut k Γ α q)

noncomputable def cutPoint (z : ℝ) (i : ℕ) : ℝ := C.X (z + (i : ℝ) * q)

theorem cutPoint_succ (z : ℝ) (i : ℕ) :
    C.cutPoint z (i + 1) = C.X (z + (i : ℝ) * q + q) := by
  unfold cutPoint
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem cutPoint_lt (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cutPoint z i < C.cutPoint z (i + 1) := by
  rw [cutPoint_succ]
  exact C.strictMono (lt_add_of_pos_right _ hq)

theorem cutPoint_lt_period (hk : 0 < k) (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cutPoint z (i + 1) < C.cutPoint z i + 2 * Real.pi := by
  rw [cutPoint_succ, cutPoint, ← C.period]
  apply C.strictMono
  apply add_lt_add_right
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [add_mul, one_mul]
  exact lt_add_of_pos_left _ (mul_pos hk' hq)

noncomputable def cellWidth (z : ℝ) (i : ℕ) : ℝ :=
  C.cutPoint z (i + 1) - C.cutPoint z i

noncomputable def cellFraction (z : ℝ) (i : ℕ) : ℝ :=
  (q / C.cellWidth z i - C.d) / C.s

theorem cellFraction_spec (hq : 0 < q) (z : ℝ) (i : ℕ) :
    C.cellFraction z i ∈ Icc (0 : ℝ) 1 ∧
    (∫ x in C.cutPoint z i..C.cutPoint z (i+1), diskDensity Γ x) =
      C.cellWidth z i * C.cellFraction z i ∧
    C.cellWidth z i * (C.d + C.s * C.cellFraction z i) = q := by
  obtain ⟨t, ht, hm, he⟩ := C.step (z + (i : ℝ) * q)
  have he' : C.cellWidth z i * (C.d + C.s * t) = q := by
    rw [cellWidth, cutPoint_succ]
    exact he
  have hw : 0 < C.cellWidth z i := sub_pos.mpr (C.cutPoint_lt hq z i)
  have h : q / C.cellWidth z i = C.d + C.s * t :=
    (div_eq_iff hw.ne').mpr (by rw [mul_comm, he'])
  have ht' : C.cellFraction z i = t := by
    rw [cellFraction, h, add_sub_cancel_left, mul_div_cancel_left₀ _ C.hs.ne']
  rw [ht']
  refine ⟨ht, ?_, he'⟩
  rw [cellWidth, cutPoint_succ]
  exact hm

theorem tendsto_cutPoint (i : ℕ) :
    Tendsto (fun j => C.cutPoint (C.z j) i) atTop (𝓝 (C.cutPoint C.z₀ i)) :=
  (C.continuous.tendsto (C.z₀ + (i : ℝ) * q)).comp (C.tendsto_phase.add_const ((i : ℝ) * q))

theorem tendsto_cellWidth (i : ℕ) :
    Tendsto (fun j => C.cellWidth (C.z j) i) atTop (𝓝 (C.cellWidth C.z₀ i)) :=
  (C.tendsto_cutPoint (i+1)).sub (C.tendsto_cutPoint i)

theorem tendsto_cellFraction (hq : 0 < q) (i : ℕ) :
    Tendsto (fun j => C.cellFraction (C.z j) i) atTop (𝓝 (C.cellFraction C.z₀ i)) := by
  have hw : 0 < C.cellWidth C.z₀ i := sub_pos.mpr (C.cutPoint_lt hq C.z₀ i)
  have hq' : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  exact ((hq'.div (C.tendsto_cellWidth i) hw.ne').sub_const C.d).div_const C.s

noncomputable def cellEnergy (j : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
    angularEnergy (C.p j) x

noncomputable def cellMass (j : ℕ) (i : Fin (k+1)) : ℝ :=
  ∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
    diskDensity Γ x * (trigEval (C.p j) x) ^ 2

noncomputable def deficit (j : ℕ) (i : Fin (k+1)) : ℝ :=
  q / Real.pi * C.cellEnergy j i - C.cellMass j i

theorem cellEnergy_nonneg (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) :
    0 ≤ C.cellEnergy j i :=
  intervalIntegral.integral_nonneg_of_forall (C.cutPoint_lt hq (C.z j) i.val).le
    (angularEnergy_nonneg (C.p j))

theorem sum_cellEnergy (j : ℕ) :
    ∑ i, C.cellEnergy j i = dirichletEnergy (C.p j) := by
  unfold cellEnergy
  simp only [cutPoint_succ]
  exact (sum_cut_integrals C.period (continuous_angularEnergy (C.p j)).intervalIntegrable
    (angularEnergy_periodic (C.p j)) (C.z j)).trans (angularEnergy_total (C.p j))

theorem sum_cellMass (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (j : ℕ) : ∑ i, C.cellMass j i = 1 := by
  have hg : Continuous (fun x => (trigEval (C.p j) x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval (C.p j)).continuous
  have hp : Function.Periodic (fun x => diskDensity Γ x * (trigEval (C.p j) x) ^ 2)
      (2 * Real.pi) := by
    intro x
    exact congrArg₂ (· * ·) (diskDensity_periodic Γ x)
      (congrArg (fun r : ℝ => r ^ 2) (trigEval_periodic (C.p j) x))
  unfold cellMass
  simp only [cutPoint_succ]
  exact (sum_cut_integrals C.period (diskDensity_mul_integrable hm hg) hp (C.z j)).trans
    ((diskDensity_bdryL2 hΓ hm (C.p j)).trans (C.mass j))

theorem cell_zero (j : ℕ) (i : Fin (k+1)) :
    (∫ x in C.cutPoint (C.z j) i.val..C.cutPoint (C.z j) (i.val+1),
      diskDensity Γ x * trigEval (C.p j) x) = 0 := by
  rw [cutPoint_succ]
  exact C.zero j i

theorem cell_halfWeight (hm : MeasurableSet Γ) (hq : 0 < q) (z : ℝ) (i : ℕ) :
    HalfWeight (sectorWeight Γ (C.cutPoint z i) (C.cutPoint z (i+1)))
      (C.cellFraction z i) := by
  have hab := C.cutPoint_lt hq z i
  apply sectorWeight_half hm hab
  have hh := (C.cellFraction_spec hq z i).2.1
  unfold cellWidth at hh
  rw [integral_mirrorArg hab _ (diskDensity_integrable hm), hh, ← mul_assoc,
    div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

private theorem local_bound {Γ : Set ℝ} (hm : MeasurableSet Γ)
    (h : MirrorInequality Γ) (p : TrigPoly)
    {a b t : ℝ} (hab : a < b) (hlen : b < a + 2 * Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) (hmass : (∫ x in a..b, diskDensity Γ x) = (b-a)*t)
    (hmean : (∫ x in a..b, diskDensity Γ x * trigEval p x) = 0) :
    (∫ x in a..b, diskDensity Γ x * (trigEval p x)^2) ≤
      (b-a)*oddCosRecip t/Real.pi * ∫ x in a..b, angularEnergy p x := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · rw [← ht0, mul_zero] at hmass
    rw [← ht0, oddCosRecip_zero, mul_zero, zero_div, zero_mul]
    exact emptySector_mass_le hm p hab hmass
  have hL := sub_pos.mpr hab
  have hm' := integral_mirrorArg hab (diskDensity Γ) (diskDensity_integrable hm)
  rw [hmass, ← mul_assoc, div_mul_cancel₀ _ hL.ne'] at hm'
  have hz := integral_mirrorArg hab (fun x => diskDensity Γ x * trigEval p x)
    (trialColumn_integrable (diskDensity_integrable hm) p)
  rw [hmean, mul_zero] at hz
  have hs := h p a b t hab hlen ⟨ht0, ht.2⟩ hm' hz
  have hg : Continuous (fun x => (trigEval p x) ^ 2) :=
    (continuous_pow 2).comp (analyticOnNhd_trigEval p).continuous
  have hi := integral_mirrorArg hab (fun x => diskDensity Γ x * (trigEval p x) ^ 2)
    (diskDensity_mul_integrable hm hg)
  refine le_of_mul_le_mul_left ?_ (div_pos Real.two_pi_pos hL)
  rw [mirror_scale hL, ← hi]
  exact hs

theorem cellMass_le (hm : MeasurableSet Γ) (hmr : MirrorInequality Γ)
    (hk : 0 < k) (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) :
    C.cellMass j i ≤ C.cellWidth (C.z j) i.val *
      oddCosRecip (C.cellFraction (C.z j) i.val) / Real.pi * C.cellEnergy j i := by
  obtain ⟨ht, hv, _⟩ := C.cellFraction_spec hq (C.z j) i.val
  exact local_bound hm hmr (C.p j) (C.cutPoint_lt hq (C.z j) i.val)
    (C.cutPoint_lt_period hk hq (C.z j) i.val) ht hv (C.cell_zero j i)

theorem deficit_nonneg (hm : MeasurableSet Γ) (hmr : MirrorInequality Γ)
    (hk : 0 < k) (hq : 0 < q) (j : ℕ) (i : Fin (k+1)) : 0 ≤ C.deficit j i := by
  obtain ⟨ht, _, he⟩ := C.cellFraction_spec hq (C.z j) i.val
  have hw : 0 < C.cellWidth (C.z j) i.val := sub_pos.mpr (C.cutPoint_lt hq (C.z j) i.val)
  have hc := (mul_le_mul_of_nonneg_left (C.support _ ht) hw.le).trans he.le
  exact sub_nonneg.mpr ((C.cellMass_le hm hmr hk hq j i).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc Real.pi_pos.le)
      (C.cellEnergy_nonneg hq j i)))

theorem tendsto_deficit (hm : MeasurableSet Γ) (hΓ : Γ ⊆ Ico (0 : ℝ) (2 * Real.pi))
    (hmr : MirrorInequality Γ) (hk : 0 < k) (hq : 0 < q) (i : Fin (k+1)) :
    Tendsto (fun j => C.deficit j i) atTop (𝓝 0) := by
  have ht := (C.tendsto_energy.const_mul (q / Real.pi)).sub_const 1
  have he : q / Real.pi * (Real.pi / q) - 1 = 0 := by
    rw [← mul_div_assoc, div_mul_cancel₀ _ Real.pi_pos.ne', div_self hq.ne', sub_self]
  rw [he] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => C.deficit_nonneg hm hmr hk hq j i) ?_
  intro j
  have hsum : ∑ l, C.deficit j l = q / Real.pi * dirichletEnergy (C.p j) - 1 := by
    unfold deficit
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, C.sum_cellEnergy, C.sum_cellMass hm hΓ]
  exact (Finset.single_le_sum (f := C.deficit j)
    (fun l _ => C.deficit_nonneg hm hmr hk hq j l) (Finset.mem_univ i)).trans hsum.le

end WXCut

#print axioms wx_cell_bound_of_rate
#print axioms WXCut.tendsto_deficit

end SteklovOdd
