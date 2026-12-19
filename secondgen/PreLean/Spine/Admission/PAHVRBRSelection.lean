import PreLean.Spine.Admission.PAHVRBRCentered

/-!
# Centered selection with constraints from earlier choices

At stage N the excluded rational subspace may depend on the first N indices
already selected. Zero extension supplies a full sequence to the constraint
while the locality hypothesis makes the remaining entries irrelevant.
-/

namespace Secondgen.Admission

open Filter

theorem CX_BR.centered_selection (h : CX_BR)
    (W : ℕ → (ℕ → ℕ) → Submodule ℚ ℂ)
    (hW : ∀ N u, FiniteDimensional ℚ (W N u))
    (hloc : ∀ N u v, (∀ i < N, u i = v i) → W N u = W N v)
    (δ : ℕ → ℝ) (hδ : ∀ N, 0 < δ N) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ N, Irrational (zetaJet (k N, 0)).re ∧
      evalP (brCentered (k N)) ∉ W N k ∧ ‖evalP (brCentered (k N))‖ < δ N := by
  have hex (N : ℕ) (u : ℕ → ℕ) :
      ∃ j : ℕ, u (N - 1) < j ∧ Irrational (zetaJet (j, 0)).re ∧
        evalP (brCentered j) ∉ W N u ∧ ‖evalP (brCentered j)‖ < δ N := by
    obtain ⟨v, hv, hgood, ht⟩ :=
      h.centered_sequence (fun _ => W N u) (fun _ => hW N u)
    obtain ⟨m, hm, hsmall⟩ := ((hv.tendsto_atTop.eventually_gt_atTop (u (N - 1))).and
      (Metric.tendsto_nhds.mp ht (δ N) (hδ N))).exists
    exact ⟨v m, hm, (hgood m).1, (hgood m).2, by simpa only [dist_zero_right] using hsmall⟩
  choose pick hpick using hex
  let extend (N : ℕ) (prev : (i : ℕ) → i < N → ℕ) (i : ℕ) :=
    if hi : i < N then prev i hi else 0
  let step (N : ℕ) (prev : (i : ℕ) → i < N → ℕ) := pick N (extend N prev)
  let k : ℕ → ℕ := fun N => Nat.strongRecOn (motive := fun _ => ℕ) N step
  let prior (N : ℕ) := extend N (fun i _ => k i)
  have hk (N : ℕ) : k N = pick N (prior N) :=
    Nat.strongRecOn_eq (motive := fun _ => ℕ) step N
  have hprior (N i : ℕ) (hi : i < N) : prior N i = k i := by
    simp only [prior, extend, dif_pos hi]
  refine ⟨k, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro N
    have hlt := (hpick (N + 1) (prior (N + 1))).1
    rw [Nat.add_sub_cancel, hprior _ _ (Nat.lt_succ_self N), ← hk (N + 1)] at hlt
    exact hlt
  · intro N
    have hgood := (hpick N (prior N)).2
    rw [← hk N, hloc N (prior N) k (hprior N)] at hgood
    exact hgood

end Secondgen.Admission
