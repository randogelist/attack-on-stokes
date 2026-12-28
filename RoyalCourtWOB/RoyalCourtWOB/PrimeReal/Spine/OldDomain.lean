import RoyalCourtWOB.PrimeReal.Spine.BX37

/-! Density of H₀, discontinuity on H and distinctness on H. -/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section
universe u

variable {O V : Family} {z : Set ℕ → ℝ}

theorem rational_near (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℚ, dist x (q : ℝ) < ε := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨q,?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem BX37_dense (O : Family) (z : Set ℕ → ℝ) :
    Dense {x | OldPoint O z x} := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨q,hq⟩ := rational_near x he
  exact ⟨(q : ℝ),⟨q,[],by simp [OldList],by simp [eval]⟩,hq⟩

theorem BX37_old_embedding (O : Family) (hz : Function.Injective z) :
    ∃ e : {A : Set ℕ // O A} → {x : ℝ // OldPoint O z x}, Function.Injective e := by
  have old (A : {A : Set ℕ // O A}) : OldPoint O z (z A.val) := by
    refine ⟨0,[(1,A.val)],?_,by simp [eval]⟩
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact A.property
  refine ⟨fun A => ⟨z A.val,old A⟩,?_⟩
  intro A B h
  have he : z A.val = z B.val := congrArg Subtype.val h
  exact Subtype.ext (hz he)

theorem BX36_discontinuous {f : ℝ → ℚ} (hf : Functional z f) :
    ¬ ContinuousWithinAt f {x | InDomain z x} (z Set.univ) := by
  intro hc
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
  obtain ⟨q,hq⟩ := rational_near (z Set.univ) hd
  have h : dist (f (q : ℝ)) (f (z Set.univ)) < 1 := by
    apply hδ
    · exact InDomain.rational z q
    · rw [dist_comm]; exact hq
  rw [hf.rational,hf.total] at h
  simp at h

theorem BX37_distinct {ι : Type u} {f : ι → ℝ → ℚ}
    (apart : ∀ i j, i ≠ j → ¬ BelowRK (Decodes z (f i)) (Decodes z (f j))) :
    ∀ i j, i ≠ j → ¬ Set.EqOn (f i) (f j) {x | InDomain z x} := by
  intro i j hij he
  apply apart i j hij
  refine ⟨id,?_⟩
  have h : Decodes z (f i) = Decodes z (f j) := by
    funext A
    unfold Decodes
    rw [he (InDomain.code z A)]
  exact h.symm

end
end RoyalCourtWOB.PrimeReal
