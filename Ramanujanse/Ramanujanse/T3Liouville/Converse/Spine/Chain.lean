import Ramanujanse.T3Liouville.Converse.Spine.Tests

/-! Chain rules at and after zero. The same projection and sign convention
are used as in the actual Galerkin equation. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open MethbokeAddon.WeakFouriermanB AttackOnStokes.XRegular
open scoped Topology

namespace T3Liouville.Converse
variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ)

private theorem axis_right (t : ℝ) (ht : 0 ≤ t) (i : Axis) :
    HasDerivWithinAt (fun s => readAxis (state ν hν a n s) i)
      (fieldAxis ν n (state ν hν a n t) i) (Ici 0) t := by
  let g := canonicalFamily ν hν a n
  unfold fieldAxis
  by_cases hk : i.1 ∈ cutoffModes (n + 1)
  · rw [if_pos hk]
    have hd := g.equation t ht i.1 hk i.2.1
    by_cases hb : i.2.2 = true
    · simp only [readAxis, if_pos hb]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hd
    · simp only [readAxis, if_neg hb]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd
  · rw [if_neg hk]
    have hz : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici 0) t :=
      (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    refine hz.congr_of_mem ?_ ht
    intro s hs
    change readAxis (g.coeff s) i = 0
    simp [readAxis, g.mode_support s hs i.1 hk i.2.1]

theorem test_right (P : Poly Axis) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => P.eval (readAxis (state ν hν a n s)))
      ((native ν).L n P (state ν hν a n t)) (Ici 0) t := by
  induction P with
  | scalar b => exact (hasDerivAt_const t b).hasDerivWithinAt
  | coord i => exact axis_right ν hν a n t ht i
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

theorem level_right (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => level n (state ν hν a n s))
      (production ν n (state ν hν a n t) * level n (state ν hν a n t) ^ 2)
        (Ici 0) t := by
  have hg := zero_lt_one.trans_le (one_le_level n (state ν hν a n t))
  unfold production
  rw [div_mul_cancel₀ _ (pow_pos hg 2).ne']
  have hd : HasDerivWithinAt (canonicalD ν hν a n)
      (coefficientEnstrophyRate ν (n+1) (state ν hν a n t)) (Ici 0) t :=
    (canonicalFamily ν hν a n).coefficientDissipation_hasDerivWithinAt ht
  exact (hd.div_const 2).const_add (1 : ℝ)

def gauged (c : ℝ) (P : Poly Axis) (s : ℝ) : ℝ :=
  level n (state ν hν a n s) ^ c * P.eval (readAxis (state ν hν a n s))

theorem gauge_right (c : ℝ) (P : Poly Axis) (t : ℝ) (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt (gauged ν hν a n c P) d (Ici 0) t ∧
      let x := state ν hν a n t
      let g := level n x
      discount n * weight52 g * gauged ν hν a n c P t - d =
        g ^ c * (discount n * weight52 g * P.eval (readAxis x) -
          (native ν).L n P x - c * g * production ν n x * P.eval (readAxis x)) := by
  have hg := zero_lt_one.trans_le (one_le_level n (state ν hν a n t))
  have hd := (level_right ν hν a n t ht).rpow_const (p := c) (Or.inl hg.ne')
  exact ⟨_, hd.mul (test_right ν hν a n P t ht), conjugate hg⟩

theorem test_bounded (P : Poly Axis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → |P.eval (readAxis (state ν hν a n t))| ≤ C := by
  let u := fun s : ℝ => readAxis (state ν hν a n s)
  let f := fun s : ℝ => P.eval (u s)
  have hc : ContinuousOn f (Ici 0) :=
    fun t ht => P.eval_tendsto (l := 𝓝[Ici (0 : ℝ)] t) (u := u) (x := u t)
      (fun i => axis_continuous ν hν a n i t ht)
  have hl : Tendsto f atTop (𝓝 (P.eval 0)) :=
    P.eval_tendsto (u := u) (x := 0) (l := atTop) (axis_decay ν hν a n)
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hl.abs.eventually (gt_mem_nhds (lt_add_one |P.eval 0|)))
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_bound_of_continuousOn
    (hc.mono (fun _ ht => ht.1))
  refine ⟨max B (|P.eval 0| + 1), le_trans (show 0 ≤ |P.eval 0| + 1 by positivity)
    (le_max_right _ _), ?_⟩
  intro t ht
  rcases le_total t T with h | h
  · have hb := hB t ⟨ht, h⟩
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  · exact (le_of_lt (hT t h)).trans (le_max_right _ _)

end T3Liouville.Converse
end
