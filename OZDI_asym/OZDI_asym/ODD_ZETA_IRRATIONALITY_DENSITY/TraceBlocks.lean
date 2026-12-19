import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchoredTransfer
import PreLean.Spine.Admission.PAHVRBRSummable

/-!
Each return to the past modulo a fixed space W consumes one rational dimension
of W, provided the new observation escapes the past itself. W may be chosen
after observing the entire block. The estimate is independent of its length.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter MvPolynomial
open scoped Classical

variable (u : ℕ → ℂ) (W : Submodule ℚ ℂ)

def assisted (n : ℕ) : Prop := u n ∈ brPast u n ⊔ W

def hits (L m : ℕ) : ℕ :=
  ((Finset.range m).filter fun i => assisted u W (L+i)).card

private theorem past_step (n : ℕ) : brPast u n ≤ brPast u (n+1) := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, lt_trans (show i < n from hi) (Nat.lt_succ_self n), rfl⟩

private theorem past_now (n : ℕ) : u n ∈ brPast u (n+1) :=
  Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩

private theorem intersection_step (n : ℕ) :
    W ⊓ brPast u n ≤ W ⊓ brPast u (n+1) :=
  inf_le_inf le_rfl (past_step u n)

/-- An assisted return puts a new vector of W into the observed span. -/
theorem rank_step [FiniteDimensional ℚ W] (n : ℕ)
    (hout : u n ∉ brPast u n) (hin : assisted u W n) :
    Module.finrank ℚ (W ⊓ brPast u n : Submodule ℚ ℂ) <
      Module.finrank ℚ (W ⊓ brPast u (n+1) : Submodule ℚ ℂ) := by
  let _ : FiniteDimensional ℚ (W ⊓ brPast u (n+1) : Submodule ℚ ℂ) :=
    Submodule.finiteDimensional_of_le (S₂ := W) inf_le_left
  by_contra! h
  have he := Submodule.eq_of_le_of_finrank_le (intersection_step u W n) h
  obtain ⟨y, hy, z, hz, heq⟩ := Submodule.mem_sup.mp hin
  have hz' : z ∈ W ⊓ brPast u (n+1) := by
    refine ⟨hz, ?_⟩
    rw [eq_sub_of_add_eq' heq]
    exact (brPast u (n+1)).sub_mem (past_now u n) (past_step u n hy)
  rw [← he] at hz'
  apply hout
  rw [← heq]
  exact (brPast u n).add_mem hy hz'.2

/-- The sharper accounting subtracts the dimension already spent before L. -/
theorem hits_account [FiniteDimensional ℚ W] (L m : ℕ)
    (hout : ∀ n ≥ L, u n ∉ brPast u n) :
    hits u W L m + Module.finrank ℚ (W ⊓ brPast u L : Submodule ℚ ℂ) ≤
      Module.finrank ℚ (W ⊓ brPast u (L+m) : Submodule ℚ ℂ) := by
  induction m with
  | zero => simp [hits]
  | succ m ih =>
    rw [Nat.add_succ]
    have hn : m ∉ (Finset.range m).filter (fun i => assisted u W (L+i)) := by simp
    unfold hits at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : assisted u W (L+m)
    · rw [if_pos h, Finset.card_insert_of_notMem hn, Nat.add_right_comm]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (rank_step u W _ (hout _ (Nat.le_add_right L m)) h))
    · rw [if_neg h]
      let _ : FiniteDimensional ℚ (W ⊓ brPast u (L+m+1) : Submodule ℚ ℂ) :=
        Submodule.finiteDimensional_of_le (S₂ := W) inf_le_left
      exact ih.trans (Submodule.finrank_mono (intersection_step u W (L+m)))

theorem hits_bound [FiniteDimensional ℚ W] (L m : ℕ)
    (hout : ∀ n ≥ L, u n ∉ brPast u n) :
    hits u W L m ≤ Module.finrank ℚ W := by
  exact le_trans (Nat.le_add_right _ _)
    ((hits_account u W L m hout).trans (Submodule.finrank_mono inf_le_left))

theorem affine_transverse (k : ℕ) (q : ℚ) :
    ∃ i ∈ (affine k q).vars, gradient (affine k q) i ≠ 0 := by
  have h : gradient (affine k q) (k, 0) ≠ 0 := by
    simp [gradient, affine]
  refine ⟨(k, 0), ?_, h⟩
  by_contra hn
  apply h
  rw [gradient, pderiv_eq_zero_of_notMem_vars hn, map_zero]

variable {σ : ℕ → ℕ}

/-- The cutoff precedes the choice of block, space and dimension. -/
theorem trace_budget (s : BRTraceSchedule σ) {p : Poly} (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ L in atTop, ∀ (m : ℕ) (V : Submodule ℚ ℂ), FiniteDimensional ℚ V →
      hits (brTrace σ p) V L m ≤ Module.finrank ℚ V := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (s.eventually_outside hp hg)
  filter_upwards [eventually_ge_atTop L] with B hB
  intro m V hf
  let _ : FiniteDimensional ℚ V := hf
  exact hits_bound _ _ B m (fun n hn => hL n (hB.trans hn))

/-- Each counterexample would be an absolutely summable trace with a uniform
bound on assisted returns, even allowing a different space in every block. -/
theorem fixed_iff_block_excess (s : BRTraceSchedule σ) (k : ℕ) :
    OutsideQ (Z k) ↔
      ∀ q : ℚ, Summable (brTrace σ (affine k q)) →
        ∃ᶠ L in atTop, ∃ (m : ℕ) (V : Submodule ℚ ℂ), FiniteDimensional ℚ V ∧
          Module.finrank ℚ V < hits (brTrace σ (affine k q)) V L m := by
  constructor
  · intro hk q ht
    have hp := (brTrace_summable_iff _ s.strictMono).mp ht
    exact (hk q ((affine_relation k q).mp hp)).elim
  · intro h q he
    have hp := (affine_relation k q).mpr he
    apply h q ((brTrace_summable_iff _ s.strictMono).mpr hp)
    filter_upwards [trace_budget s hp (affine_transverse k q)] with L hL
    rintro ⟨m, V, hf, hlt⟩
    exact (hL m V hf).not_gt hlt

#print axioms rank_step
#print axioms hits_bound
#print axioms trace_budget
#print axioms fixed_iff_block_excess

end Secondgen.Admission.Anchored

end
