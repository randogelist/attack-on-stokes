import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.TraceBlocks
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorStructure

/-!
A single schedule supplies two universal auxiliary values. Beyond one cutoff,
every pair of its indices works for every fixed target and all unequal slopes.
A finite-dimensional error space can assist only finitely many returns.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter MvPolynomial
open scoped Classical

/-- Even allowing all previous observations, only finitely many new ones
can be explained by adding vectors of one fixed finite-dimensional space. -/
theorem eventual_escape_modulo (u : ℕ → ℂ) (W : Submodule ℚ ℂ)
    [FiniteDimensional ℚ W] (hout : ∀ᶠ n in atTop, u n ∉ brPast u n) :
    ∀ᶠ n in atTop, ¬ assisted u W n := by
  refine (not_frequently (p := assisted u W)).mp ?_
  intro h
  have large (d : ℕ) : ∃ n : ℕ,
      d ≤ Module.finrank ℚ (W ⊓ brPast u n : Submodule ℚ ℂ) := by
    induction d with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ d ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hij, hj, hj'⟩ := frequently_atTop.mp (h.and_eventually hout) i
      have hsub : brPast u i ≤ brPast u j := by
        apply Submodule.span_mono
        rintro _ ⟨m, hm, rfl⟩
        exact ⟨m, lt_of_lt_of_le (show m < i from hm) hij, rfl⟩
      let _ : FiniteDimensional ℚ (W ⊓ brPast u j : Submodule ℚ ℂ) :=
        Submodule.finiteDimensional_of_le (S₂ := W) inf_le_left
      refine ⟨j+1, Nat.succ_le_of_lt ?_⟩
      exact lt_of_le_of_lt (hi.trans (Submodule.finrank_mono (inf_le_inf le_rfl hsub)))
        (rank_step u W j hj' hj)
  obtain ⟨n, hn⟩ := large (Module.finrank ℚ W + 1)
  exact (Nat.not_succ_le_self _) (hn.trans (Submodule.finrank_mono inf_le_left))

/-- The center is a rational affine change with nonzero slope. -/
private theorem centered_mem_iff (W : Submodule ℚ ℂ) (h1 : (1 : ℂ) ∈ W) (j : ℕ) :
    evalP (brCentered j) ∈ W ↔ Z j ∈ W := by
  let a : ℚ := 8 * 4 ^ j
  have ha : a ≠ 0 := by unfold a; positivity
  have hc : algebraMap ℚ ℂ (-(a+1)) ∈ W := by
    simpa only [Algebra.smul_def, mul_one] using W.smul_mem (-(a+1)) h1
  rw [brCentered, brExtension, map_add, map_mul, evalP, aeval_C, aeval_X, aeval_C,
    ← Algebra.smul_def]
  exact (W.add_mem_iff_left hc).trans (W.smul_mem_iff ha)

variable {σ : ℕ → ℕ}

/-- The cutoff is independent of the two indices and of all later targets. -/
theorem schedule_pairs (s : BRTraceSchedule σ) :
    ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j → FreePair (Z (σ i)) (Z (σ j)) := by
  let u := fun n => evalP (brCentered (σ n))
  let W := Submodule.span ℚ ({1} : Set ℂ)
  let _ : FiniteDimensional ℚ W := by unfold W; infer_instance
  have hout : ∀ᶠ n in atTop, u n ∉ brPast u n :=
    Eventually.of_forall fun n => s.independent.notMem_span_image
      (show n ∉ Set.Iio n from lt_irrefl n)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (eventual_escape_modulo u W hout)
  let V := fun j => brPast u j ⊔ W
  have hone (j : ℕ) : (1 : ℂ) ∈ V j :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have fresh (j : ℕ) (hj : L ≤ j) : Z (σ j) ∉ V j :=
    fun hm => hL j hj ((centered_mem_iff _ (hone j) _).mpr hm)
  refine ⟨L, ?_⟩
  intro i j hi hij
  have hx : OutsideQ (Z (σ i)) := by
    intro q he
    apply fresh i hi
    rw [he]
    simpa only [Rat.smul_def, mul_one] using (V i).smul_mem q (hone i)
  refine free_of_escape hx (V j) (hone j) ?_ (fresh j (hi.trans hij.le))
  apply (centered_mem_iff _ (hone j) _).mp
  have hm : u i ∈ brPast u j := Submodule.subset_span ⟨i, hij, rfl⟩
  exact Submodule.mem_sup_left hm

/-- The same schedule works for all x, with independent choices of slopes.
This applies to two distinct omissions in the tail identities. -/
theorem universal_pair_test (s : BRTraceSchedule σ) :
    ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j → ∀ x : ℂ, ∀ a b c d : ℚ,
      a ≠ b → c ≠ d →
      (OutsideQ x ↔ FreePair (mix x (Z (σ i)) a) (mix x (Z (σ i)) b) ∨
        FreePair (mix x (Z (σ j)) c) (mix x (Z (σ j)) d)) := by
  obtain ⟨L, hL⟩ := schedule_pairs s
  refine ⟨L, ?_⟩
  intro i j hi hij x a b c d hab hcd
  constructor
  · intro hx
    exact (two_directions hx (hL i j hi hij)).imp
      (fun h => mix_free h hab) (fun h => mix_free h hcd)
  · exact fun h => h.elim (outside_of_mix hab) (outside_of_mix hcd)

/-- One schedule, chosen before x, has at most one late failure per irrational x. -/
theorem common_schedule (hBR : CX_BR) :
    ∃ σ : ℕ → ℕ, BRTraceSchedule σ ∧ ∃ L : ℕ,
      ∀ x : ℂ, OutsideQ x → ∀ i j : ℕ, L ≤ i → i < j →
        FreePair x (Z (σ i)) ∨ FreePair x (Z (σ j)) := by
  obtain ⟨σ, s⟩ := cx_br_iff_trace_schedule.mp hBR
  obtain ⟨L, hL⟩ := schedule_pairs s
  exact ⟨σ, s, L, fun _ hx i j hi hij => two_directions hx (hL i j hi hij)⟩

/-- Any rational subtraction at a fixed site automatically returns modulo ℚ.
This prevents a scalar residual, even after discarding a prefix, from being
the exact trace of a transverse relation on a BR schedule. -/
theorem no_scalar_residual (s : BRTraceSchedule σ) {p : Poly} (hp : Relation p)
    (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) (x : ℂ) (a : ℕ → ℚ) :
    ¬ (∀ᶠ n in atTop, brTrace σ p n = x - (a n : ℂ)) := by
  intro h
  let W := Submodule.span ℚ ({1,x} : Set ℂ)
  let _ : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ (Set.Finite.insert _ (Set.finite_singleton _))
  have hx : x ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 : (1 : ℂ) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  obtain ⟨n, he, hn⟩ := (h.and (eventual_escape_modulo _ W (s.eventually_outside hp hg))).exists
  apply hn
  apply Submodule.mem_sup_right
  rw [he]
  apply W.sub_mem hx
  simpa only [Rat.smul_def, mul_one] using W.smul_mem (a n) h1

#print axioms eventual_escape_modulo
#print axioms schedule_pairs
#print axioms universal_pair_test
#print axioms common_schedule
#print axioms no_scalar_residual

end Secondgen.Admission.Anchored

end
