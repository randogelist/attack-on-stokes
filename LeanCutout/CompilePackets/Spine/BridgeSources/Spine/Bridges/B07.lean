import Spine.Bridges.Prelude
import Spine.M03.FinitePacket
import Mathlib.Tactic.FieldSimp

/-! # B07 · Directional response bound

Implementation brief: Spine/bridges/B07.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B07

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


def conclusion (residual : ℝ → Y) (L : ℝ → X →L[ℝ] Y) (R : ℝ → Y →L[ℝ] X)
    (Q : ℝ → Y →L[ℝ] Y) (library : ℝ → ℕ → Submodule ℝ X) (M η : ℝ) : Prop :=
  (∀ s, (∀ x, R s (L s x) = x) ∧ (∀ y, L s (R s y) = y)) →
  (∀ s y, Q s (y + L s ((L s).adjoint y)) = L s ((L s).adjoint y)) →
  (∀ s n, FiniteDimensional ℝ (library s n)) →
  (∀ s x, ∃ seq : ℕ → X, (∀ n, seq n ∈ library s n) ∧
    Filter.Tendsto seq Filter.atTop (nhds x)) → 0 ≤ M →
  (∀ s y, Q s (y + (R s).adjoint (R s y)) = y ∧
    Q s y + (R s).adjoint (R s (Q s y)) = y) ∧
  (∀ s r, r ≠ 0 → ‖r‖ ^ 4 / (‖r‖ ^ 2 + ‖R s r‖ ^ 2) ≤ ⟪r, Q s r⟫_ℝ) ∧
  ((∀ s ≥ 0, ‖R s (residual s)‖ ≤ M * ‖residual s‖) →
    (∀ s ≥ 0, ‖residual s‖ ^ 2 / (1 + M ^ 2) ≤ ⟪residual s, Q s (residual s)⟫_ℝ) ∧
    (0 < η → η < 1 / (1 + M ^ 2) → ∀ s ≥ 0, ∃ n, ∃ h ∈ library s n,
      η * ‖residual s‖ ^ 2 ≤ packetScore (L s) (residual s) h))

/-- Even when only a zero residual is present, one admissible finite correction suffices. -/
theorem zeroResidualScore (L : X →L[ℝ] Y) (library : Submodule ℝ X) (η : ℝ) :
    ∃ h ∈ library, η * ‖(0 : Y)‖ ^ 2 ≤ packetScore L 0 h := by
  exact ⟨0, library.zero_mem, by simp [packetScore]⟩

/-- Score on the line through any lift of the residual. -/
theorem score_smul_lift (L : X →L[ℝ] Y) {v : X} {r : Y} (lift : L v = r) (t : ℝ) :
    packetScore L r (t • v) =
      2 * t * ‖r‖ ^ 2 - t ^ 2 * (‖r‖ ^ 2 + ‖v‖ ^ 2) := by
  have hr : r - t • r = (1 - t) • r := by rw [sub_smul, one_smul]
  simp only [packetScore, map_smul, lift, hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The best scalar trial on this line attains the directional fraction. -/
theorem score_at_ray_optimum (L : X →L[ℝ] Y) {v : X} {r : Y} (lift : L v = r)
    (hr : r ≠ 0) :
    packetScore L r ((‖r‖ ^ 2 / (‖r‖ ^ 2 + ‖v‖ ^ 2)) • v) =
      ‖r‖ ^ 4 / (‖r‖ ^ 2 + ‖v‖ ^ 2) := by
  have hd : 0 < ‖r‖ ^ 2 + ‖v‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hr)) (sq_nonneg _)
  rw [score_smul_lift L lift]
  field_simp [hd.ne'] <;> ring

/-- A bound on this single lift gives an explicit correction independent of any inverse. -/
theorem score_scaled_lift (L : X →L[ℝ] Y) {v : X} {r : Y} {M : ℝ}
    (lift : L v = r) (bound : ‖v‖ ≤ M * ‖r‖) :
    (1 / (1 + M ^ 2)) * ‖r‖ ^ 2 ≤ packetScore L r ((1 / (1 + M ^ 2)) • v) := by
  let t : ℝ := 1 / (1 + M ^ 2)
  have hs := mul_self_le_mul_self (norm_nonneg v) bound
  have hv : ‖v‖ ^ 2 ≤ M ^ 2 * ‖r‖ ^ 2 := by nlinarith only [hs]
  have loss := mul_le_mul_of_nonneg_left hv (sq_nonneg t)
  have ht : t * (1 + M ^ 2) = 1 := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by positivity)
  have ident : t ^ 2 * ((1 + M ^ 2) * ‖r‖ ^ 2) = t * ‖r‖ ^ 2 := by
    calc
      _ = t * (t * (1 + M ^ 2)) * ‖r‖ ^ 2 := by ring
      _ = _ := by rw [ht, mul_one]
  change t * ‖r‖ ^ 2 ≤ packetScore L r (t • v)
  rw [score_smul_lift L lift]
  nlinarith only [loss, ident]

/-- Strict slack in the floor gives an open set of qualifying corrections. -/
theorem exists_score_of_dense_lifts (L : X →L[ℝ] Y) {S : Set X} (dense : Dense S)
    (zero_mem : (0 : X) ∈ S) {v : X} {r : Y} {M η : ℝ} (lift : L v = r)
    (bound : ‖v‖ ≤ M * ‖r‖) (gap : η < 1 / (1 + M ^ 2)) :
    ∃ h ∈ S, η * ‖r‖ ^ 2 ≤ packetScore L r h := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0, zero_mem, by simp [packetScore]⟩
  have hscore : Continuous (packetScore L r) :=
    ((continuous_const.sub ((continuous_const.sub L.continuous).norm.pow 2)).sub
      (continuous_id.norm.pow 2))
  have hopen : IsOpen {h : X | η * ‖r‖ ^ 2 < packetScore L r h} :=
    isOpen_lt continuous_const hscore
  have hstrict := mul_lt_mul_of_pos_right gap (sq_pos_of_pos (norm_pos_iff.mpr hr))
  obtain ⟨h, hmem, hgt⟩ := dense.exists_mem_open hopen
    ⟨_, hstrict.trans_le (score_scaled_lift L lift bound)⟩
  exact ⟨h, hmem, le_of_lt hgt⟩

/-- Inverse identities expressed pointwise for the response and its Gram operator. -/
private theorem inverseGram (L : X →L[ℝ] Y) (R : Y →L[ℝ] X) (Q : Y →L[ℝ] Y)
    (left : ∀ x, R (L x) = x) (right : ∀ y, L (R y) = y)
    (q : ∀ y, Q (y + L (L.adjoint y)) = L (L.adjoint y)) :
    (∀ y, L (L.adjoint (R.adjoint (R y))) = y) ∧
      ∀ y, Q (y + R.adjoint (R y)) = y ∧ Q y + R.adjoint (R (Q y)) = y := by
  have adj (x : X) : L.adjoint (R.adjoint x) = x := by
    apply ext_inner_right ℝ
    intro w
    rw [L.adjoint_inner_left, R.adjoint_inner_left, left]
  have cancel (y : Y) : L (L.adjoint (R.adjoint (R y))) = y := by rw [adj, right]
  have qs (y : Y) : Q (y + R.adjoint (R y)) = y := by
    simpa only [cancel, add_comm] using q (R.adjoint (R y))
  have sqadj (y : Y) : Q.adjoint y + R.adjoint (R (Q.adjoint y)) = y := by
    apply ext_inner_right ℝ
    intro w
    calc
      _ = ⟪Q.adjoint y, w + R.adjoint (R w)⟫_ℝ := by
        rw [inner_add_left, inner_add_right, R.adjoint_inner_left, R.adjoint_inner_right]
      _ = ⟪y, w⟫_ℝ := by rw [Q.adjoint_inner_left, qs]
  refine ⟨cancel, fun y => ⟨qs y, ?_⟩⟩
  have self : Q y = Q.adjoint y := by
    calc
      Q y = Q (Q.adjoint y + R.adjoint (R (Q.adjoint y))) := congrArg Q (sqadj y).symm
      _ = Q.adjoint y := qs _
  rw [self]
  exact sqadj y

/-- Derive the registered B07 contract from its inverse and library hypotheses. -/
theorem ofDirectionalResponse (residual : ℝ → Y) (L : ℝ → X →L[ℝ] Y)
    (R : ℝ → Y →L[ℝ] X) (Q : ℝ → Y →L[ℝ] Y)
    (library : ℝ → ℕ → Submodule ℝ X) (M η : ℝ) :
    conclusion residual L R Q library M η := by
  intro inverse q _ approx _hM
  have laws (s : ℝ) := inverseGram (L s) (R s) (Q s) (inverse s).1 (inverse s).2 (q s)
  have score_le (s : ℝ) (r : Y) (h : X) : packetScore (L s) r h ≤ ⟪r, Q s r⟫_ℝ := by
    let z := (R s).adjoint (R s (Q s r))
    have hG : L s ((L s).adjoint z) = Q s r := (laws s).1 _
    have hz : L s ((L s).adjoint z) + z = r := by
      rw [hG]
      exact ((laws s).2 r).2
    simpa only [hG] using packetScore_le_normalMass (L s) r z h hz
  refine ⟨fun s => (laws s).2, ?_, ?_⟩
  · intro s r hr
    rw [← score_at_ray_optimum (L s) ((inverse s).2 r) hr]
    exact score_le s r _
  · intro bound
    constructor
    · intro s hs
      have h := (score_scaled_lift (L s) ((inverse s).2 (residual s)) (bound s hs)).trans
        (score_le s (residual s) _)
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using h
    · intro _hη gap s hs
      let S : Set X := ⋃ n, (library s n : Set X)
      have dense : Dense S := by
        intro x
        obtain ⟨seq, mem, lim⟩ := approx s x
        apply mem_closure_iff.mpr
        intro o hopen hx
        have visits : ∀ᶠ n in Filter.atTop, seq n ∈ o := lim (hopen.mem_nhds hx)
        obtain ⟨n, hn⟩ := visits.exists
        exact ⟨seq n, hn, Set.mem_iUnion.mpr ⟨n, mem n⟩⟩
      have h0 : (0 : X) ∈ S := Set.mem_iUnion.mpr ⟨0, (library s 0).zero_mem⟩
      obtain ⟨h, hmem, score⟩ := exists_score_of_dense_lifts (L s) dense h0
        ((inverse s).2 (residual s)) (bound s hs) gap
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      exact ⟨n, h, hn, score⟩

end

end AttackOnStokes.Bridges.B07
