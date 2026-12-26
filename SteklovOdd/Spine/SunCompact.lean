import Spine.WXNonzero
import Spine.EnergyPair
import Spine.TraceMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences

/-! Compactness modulo constants for the finite trigonometric energy ball.
A diagonal subsequence controls each fixed nonzero mode. The energy bound
controls the remaining tail uniformly, making the traces Cauchy in L². -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sunCompact_eval (p q : TrigPoly) (x : ℝ) :
    trigEval (p-q) x - (p-q).1 0 =
      (trigEval p x - p.1 0) - (trigEval q x - q.1 0) := by
  let u : Fin 2 → TrigPoly := fun i => if i = 0 then p else q
  let c : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have he : trigEval (p-q) x = trigEval p x - trigEval q x := by
    have hh := trigEval_trialSum (k := 1) u c x
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hh
    change trigEval ((1 : ℝ) • p + (-1 : ℝ) • q) x =
      1 * trigEval p x + -1 * trigEval q x at hh
    rw [neg_one_smul ℝ q] at hh
    simpa only [one_smul, one_mul, neg_mul, sub_eq_add_neg] using hh
  change trigEval (p-q) x - (p.1-q.1) 0 = _
  rw [he, Finsupp.sub_apply]
  ring

private theorem sunCompact_energy (p q : TrigPoly) :
    dirichletEnergy (p-q) ≤ 2 * dirichletEnergy p + 2 * dirichletEnergy q := by
  have ha (v : TrigPoly) : energyPair (p+q) v = energyPair p v + energyPair q v := by
    have h₁ : (p+q).1 = p.1 + q.1 := rfl
    have h₂ : (p+q).2 = p.2 + q.2 := rfl
    simp only [energyPair, h₁, h₂, Finsupp.add_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]
    ring
  have hs (v : TrigPoly) : energyPair (p-q) v = energyPair p v - energyPair q v := by
    have h₁ : (p-q).1 = p.1 - q.1 := rfl
    have h₂ : (p-q).2 = p.2 - q.2 := rfl
    simp only [energyPair, h₁, h₂, Finsupp.sub_apply, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
    ring
  have h : 0 ≤ energyPair (p+q) (p+q) := by
    rw [energyPair_self, wx_energy]
    exact mul_nonneg Real.pi_pos.le (Finset.sum_nonneg fun n _ =>
      mul_nonneg (Nat.cast_nonneg _) (wxMode_nonneg _ n))
  rw [ha, energyPair_comm p (p+q), ha, energyPair_comm q (p+q), ha] at h
  rw [← energyPair_self (p-q), hs, energyPair_comm p (p-q), hs,
    energyPair_comm q (p-q), hs, ← energyPair_self p, ← energyPair_self q]
  linarith only [h]

private theorem sunCompact_modes {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, n ≠ 0 →
      Tendsto (fun z : ℕ × ℕ => wxMode (p (φ z.1) - p (φ z.2)) n) atTop (𝓝 0) := by
  let B := C / Real.pi + 1
  let U (i n : ℕ) : ℝ × ℝ := ((p i).1 (n+1), (p i).2 n)
  let K := Icc (-B) B ×ˢ Icc (-B) B
  have hk : IsCompact {v : ℕ → ℝ × ℝ | ∀ n, v n ∈ K} :=
    isCompact_pi_infinite (s := fun _ : ℕ => K) (fun _ => isCompact_Icc.prod isCompact_Icc)
  have hu (i : ℕ) : U i ∈ {v : ℕ → ℝ × ℝ | ∀ n, v n ∈ K} := by
    intro n
    have h : ((p i).1 (n+1))^2 + ((p i).2 n)^2 ≤ C / Real.pi := by
      have hmode := (wxMode_le (p i) (Nat.succ_pos n)).trans
        (div_le_div_of_nonneg_right (hb i) Real.pi_pos.le)
      rw [wxMode, sineCoeff, if_neg (Nat.succ_ne_zero n), show n.succ - 1 = n by omega] at hmode
      exact hmode
    have hmem (t : ℝ) (ht : t^2 ≤ C / Real.pi) : t ∈ Icc (-B) B := by
      unfold B
      constructor <;> linarith only [ht, sq_nonneg (t-1), sq_nonneg (t+1)]
    exact ⟨hmem _ ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
      hmem _ ((le_add_of_nonneg_left (sq_nonneg _)).trans h)⟩
  obtain ⟨v, _, φ, hφ, hlim⟩ := hk.tendsto_subseq hu
  have h₁ : Tendsto (fun z : ℕ × ℕ => z.1) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hz => hz.1
  have h₂ : Tendsto (fun z : ℕ × ℕ => z.2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop (n,n)).mono fun _ hz => hz.2
  refine ⟨φ, hφ, ?_⟩
  rintro (_ | n) hn
  · exact (hn rfl).elim
  have hv := tendsto_pi_nhds.mp hlim n
  have hc := ((hv.fst_nhds.comp h₁).sub (hv.fst_nhds.comp h₂)).pow 2
  have hs := ((hv.snd_nhds.comp h₁).sub (hv.snd_nhds.comp h₂)).pow 2
  have hz := hc.add hs
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hz
  change Tendsto (fun z : ℕ × ℕ =>
    ((p (φ z.1)).1 - (p (φ z.2)).1) (n+1) ^ 2 +
      ((p (φ z.1)).2 - (p (φ z.2)).2) n ^ 2) atTop (𝓝 0)
  simp only [Finsupp.sub_apply]
  exact hz

private theorem sunCompact_dist {μ : Measure ℝ} {F G : Lp ℝ 2 μ} {f g : ℝ → ℝ}
    (hf : ⇑F =ᵐ[μ] f) (hg : ⇑G =ᵐ[μ] g) :
    dist F G ^ 2 = ∫ x, (f x - g x)^2 ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub F G, hf, hg] with x hx hfx hgx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx, Pi.sub_apply, hfx, hgx]

private theorem sunCompact_cut {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C)
    (ht : ∀ n : ℕ, n ≠ 0 → Tendsto (fun z : ℕ × ℕ =>
      wxMode (p z.1 - p z.2) n) atTop (𝓝 0))
    {F : ℕ → Lp ℝ 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi)))}
    (hf : ∀ i, ⇑(F i) =ᵐ[volume.restrict (Ico (0 : ℝ) (2*Real.pi))]
      (fun x => trigEval (p i) x - (p i).1 0)) :
    CauchySeq F := by
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have he : 0 < ε^2 := sq_pos_of_pos hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi * (4*C/Real.pi) / ε^2)
  have hlt : 2 * Real.pi * (4*C/Real.pi) < (N : ℝ) * ε^2 := (div_lt_iff₀ he).mp hN
  let S := (Finset.range N).erase 0
  let d (z : ℕ × ℕ) := p z.1 - p z.2
  have hm : Tendsto (fun z => ∑ n ∈ S, wxMode (d z) n) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum (f := fun n z => wxMode (d z) n) (a := fun _ => (0 : ℝ))
      S (fun n hn => ht n (Finset.mem_erase.mp hn).1)
    simpa only [Finset.sum_const_zero] using hh
  have hconst : Tendsto (fun _ : ℕ × ℕ => 4*C/Real.pi) atTop (𝓝 (4*C/Real.pi)) :=
    tendsto_const_nhds
  have hu := ((hm.const_mul (N : ℝ)).add hconst).const_mul (2 * Real.pi)
  have hb' : 2 * Real.pi * ((N : ℝ) * 0 + 4*C/Real.pi) < (N : ℝ) * ε^2 := by
    simpa only [mul_zero, zero_add] using hlt
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hu.eventually (eventually_lt_nhds hb'))
  refine ⟨max a.1 a.2, ?_⟩
  intro i hi j hj
  have haj := ha (i,j) ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hj⟩
  have ht' := wx_trace_bound (p i - p j)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at ht'
  simp only [sunCompact_eval] at ht'
  have he' : dirichletEnergy (p i - p j) ≤ 4*C := by
    linarith only [sunCompact_energy (p i) (p j), hb i, hb j]
  have hcut := (WXCut.cut_off_modes (p i - p j) N).trans
    (add_le_add le_rfl (div_le_div_of_nonneg_right he' Real.pi_pos.le))
  rw [← sq_lt_sq₀ dist_nonneg hε.le, sunCompact_dist (hf i) (hf j)]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hv := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [mul_left_comm (N : ℝ) (2 * Real.pi)] at hv
  exact (hv.trans (mul_le_mul_of_nonneg_left hcut Real.two_pi_pos.le)).trans_lt haj

theorem sun_compact {p : ℕ → TrigPoly} {C : ℝ}
    (hb : ∀ i, dirichletEnergy (p i) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℝ → ℝ, Measurable f ∧
      MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))) ∧
      Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
        ((trigEval (p (φ n)) x - (p (φ n)).1 0) - f x)^2) atTop (𝓝 0) := by
  let μ := volume.restrict (Ico (0 : ℝ) (2*Real.pi))
  obtain ⟨φ, hφ, ht⟩ := sunCompact_modes hb
  let g (i : ℕ) (x : ℝ) := trigEval (p (φ i)) x - (p (φ i)).1 0
  have hg (i : ℕ) : MemLp (g i) 2 μ := by
    have hc : Continuous (g i) := (analyticOnNhd_trigEval (p (φ i))).continuous.sub continuous_const
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  let F (i : ℕ) : Lp ℝ 2 μ := (hg i).toLp (g i)
  have hf (i : ℕ) : ⇑(F i) =ᵐ[μ] g i := (hg i).coeFn_toLp
  have hF : CauchySeq F := sunCompact_cut (p := p ∘ φ) (fun i => hb (φ i)) ht hf
  obtain ⟨f, hlim⟩ := cauchySeq_tendsto_of_complete hF
  refine ⟨φ, hφ, f, (Lp.stronglyMeasurable f).measurable, Lp.memLp f, ?_⟩
  have hdist : Tendsto (fun i => dist (F i) f ^ 2) atTop (𝓝 0) := by
    simpa only [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hlim.dist (tendsto_const_nhds (x := f))).pow 2
  exact hdist.congr' (Eventually.of_forall fun i => sunCompact_dist (hf i)
    (show ⇑f =ᵐ[μ] ⇑f from EventuallyEq.rfl))

#print axioms sun_compact

end SteklovOdd
