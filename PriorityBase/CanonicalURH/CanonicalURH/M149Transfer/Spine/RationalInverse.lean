import CanonicalURH.M149Transfer.Spine.RationalGram

/-! A single inverse works at all grid points of the same level.
Only L+1 columns need to be supplied and checked, each over ℚ × ℚ. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.Rational176
variable {L : ℕ}

abbrev InverseTable (L : ℕ) := Fin (L+1) → Gaussian176 L

def basis (i : Fin (L+1)) : Gaussian176 L :=
  fun j => if i = j then (1,0) else (0,0)

def combine (C : InverseTable L) (b : Gaussian176 L) : Gaussian176 L :=
  fun j => ∑ i, times (b i) (C i j)

theorem combine_embed (C : InverseTable L) (b : Gaussian176 L) :
    gaussian176 (combine C b) = ∑ i, gaussian176 b i • gaussian176 (C i) := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,gaussian_apply,
    combine,gauss_sum,gauss_times]

theorem basis_expansion (q : Coeff L) :
    (∑ i, q i • gaussian176 (basis i)) = q := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [Pi.smul_apply,gaussian_apply,basis,gauss]
  · intro i _ hij
    simp [Pi.smul_apply,gaussian_apply,basis,hij,gauss]
  · simp

variable (T : Rounded L) (k : ℕ)

def IsInverse (C : InverseTable L) : Prop :=
  ∀ i, applyQ T k (C i) = basis i

theorem inverse_unique : ∃! C, IsInverse T k C := by
  have he (i : Fin (L+1)) : ∃ u, applyQ T k u = basis i :=
    (solveQ_unique T k (basis i)).exists
  choose C hC using he
  refine ⟨C,hC,?_⟩
  intro E hE
  funext i
  apply linearQ_injective T k
  exact (hE i).trans (hC i).symm

theorem combine_solves {C : InverseTable L} (hC : IsInverse T k C) (b : Gaussian176 L) :
    applyQ T k (combine C b) = b := by
  apply gaussian_inj
  rw [apply_embed,combine_embed,map_sum]
  have hc (i : Fin (L+1)) : T.toBlocks.operator176 k (gaussian176 (C i)) =
      gaussian176 (basis i) := by rw [← apply_embed,hC i]
  simp only [map_smul,hc]
  exact basis_expansion _

def reading (C : InverseTable L) (p : ℤ × ℤ) : ℚ :=
  (evaluate (combine C (column L (point k p))) (point k p)).1

theorem kernel_of_solve (p : ℤ × ℤ) {u : Gaussian176 L}
    (hu : applyQ T k u = column L (point k p)) :
    ((evaluate u (point k p)).1 : ℝ) = T.toBlocks.kernel176 k (gridPoint176 k p) := by
  rw [← gauss_re,gauss_evaluate,solveQ_embed T k _ u hu,gauss_point]
  rw [Blocks.kernel176,column176_eval]

theorem reading_cast {C : InverseTable L} (hC : IsInverse T k C) (p : ℤ × ℤ) :
    (reading k C p : ℝ) = T.toBlocks.kernel176 k (gridPoint176 k p) :=
  kernel_of_solve T k p (combine_solves T k hC _)

theorem reading_pos {C : InverseTable L} (hC : IsInverse T k C) (p : ℤ × ℤ) :
    0 < reading k C p := by
  have h := T.toBlocks.kernel176_pos k (gridPoint176 k p)
  rw [← reading_cast T k hC p] at h
  exact_mod_cast h

/-- This threshold equivalence includes equality at one. -/
theorem point_iff {C : InverseTable L} (hC : IsInverse T k C) (p : ℤ × ℤ) :
    radius k p ^ (2*L) ≤ reading k C p ↔
      margin (gridPoint176 k p) ^ (2*L) ≤ T.toBlocks.kernel176 k (gridPoint176 k p) := by
  rw [← cast_radius,← reading_cast T k hC p,← Rat.cast_pow,Rat.cast_le]

/-- The actual value at a code, including its denominator. -/
def ratioQ (C : InverseTable L) (p : ℤ × ℤ) : ℚ :=
  radius k p ^ (2*L) / reading k C p

theorem ratioQ_cast {C : InverseTable L} (hC : IsInverse T k C) (p : ℤ × ℤ) :
    (ratioQ k C p : ℝ) = T.toBlocks.value176 k (gridPoint176 k p) := by
  rw [ratioQ,Rat.cast_div,Rat.cast_pow,cast_radius,reading_cast T k hC,Blocks.value176]

/-- The very same rational table gives an attained rational maximum. -/
theorem rational_maximum {C : InverseTable L} (hC : IsInverse T k C) :
    ∃ p ∈ gridCodes176 k, (ratioQ k C p : ℝ) = T.toBlocks.score176 k ∧
      ∀ a ∈ gridCodes176 k, ratioQ k C a ≤ ratioQ k C p := by
  obtain ⟨p,hp,he⟩ := T.toBlocks.score176_attained k
  have hr : (ratioQ k C p : ℝ) = T.toBlocks.score176 k :=
    (ratioQ_cast T k hC p).trans he.symm
  refine ⟨p,hp,hr,?_⟩
  intro a ha
  have h : (ratioQ k C a : ℝ) ≤ (ratioQ k C p : ℝ) := by
    rw [hr,ratioQ_cast T k hC a]
    exact (T.toBlocks.score176_le_finite k _).mp le_rfl a ha
  exact_mod_cast h

theorem score_rational : ∃ q : ℚ, (q : ℝ) = T.toBlocks.score176 k := by
  obtain ⟨C,hC⟩ := (inverse_unique T k).exists
  obtain ⟨p,_,hr,_⟩ := rational_maximum T k hC
  exact ⟨ratioQ k C p,hr⟩

end UniversalRHTransfer.Rational176
end
