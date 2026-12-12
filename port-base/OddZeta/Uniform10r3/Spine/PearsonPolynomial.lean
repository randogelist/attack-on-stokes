import OddZeta.Uniform10r3.Spine.Pearson

/-! Polynomial realizations of the centered denominator and of the positive
half of the Pearson difference. The constant embedding is written out to
distinguish it from the real-valued normalization C. -/

noncomputable section
namespace UniformOddZeta

def pearsonPoly (r t : ℕ) (H : Polynomial ℝ) : Polynomial ℝ :=
  (Polynomial.X + Polynomial.C ((M t : ℝ) + 1)) ^ r *
    (Polynomial.X - Polynomial.C (poleEnd t : ℝ)) ^ cutoff r *
    H.comp ((Polynomial.X + Polynomial.C (1 / 2 : ℝ)) ^ 2)

theorem pearsonPoly_eval (r t : ℕ) (H : Polynomial ℝ) (x : ℝ) :
    (pearsonPoly r t H).eval x = pearsonA r t x * H.eval ((x + 1 / 2) ^ 2) := by
  simp only [pearsonPoly, pearsonA, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, add_assoc]

theorem pearsonPoly_degree (r t : ℕ) (H : Polynomial ℝ) :
    (pearsonPoly r t H).natDegree ≤ r + cutoff r + 2 * H.natDegree := by
  unfold pearsonPoly
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C,
      Polynomial.natDegree_X_sub_C, mul_one, one_mul, le_refl]
  · refine Polynomial.natDegree_comp_le.trans ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C]
    omega

def DPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | b + 1 => DPoly b *
      ((Polynomial.X - Polynomial.C (↑(b + 1 : ℕ) : ℝ)) *
       (Polynomial.X + Polynomial.C (↑(b + 1 : ℕ) : ℝ)))

theorem DPoly_eval (b : ℕ) (x : ℝ) : (DPoly b).eval x = D b x := by
  induction b with
  | zero => simp [DPoly, D]
  | succ b ih =>
    rw [DPoly, D_succ]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih]

theorem DPoly_ne_zero (b : ℕ) : DPoly b ≠ 0 := by
  intro h
  have hp := D_pos b ((b : ℝ) + 1) (by linarith)
  rw [← DPoly_eval, h, Polynomial.eval_zero] at hp
  exact (lt_irrefl _ hp)

theorem DPoly_degree (b : ℕ) : (DPoly b).natDegree = 2 * b + 1 := by
  induction b with
  | zero => simp [DPoly]
  | succ b ih =>
    let c : ℝ := ↑(b + 1 : ℕ)
    have hm : Polynomial.X - Polynomial.C c ≠ (0 : Polynomial ℝ) := by
      intro h
      have hh := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_zero] at hh
      omega
    have hp : Polynomial.X + Polynomial.C c ≠ (0 : Polynomial ℝ) := by
      intro h
      have hh := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_zero] at hh
      omega
    rw [DPoly, Polynomial.natDegree_mul (DPoly_ne_zero b) (mul_ne_zero hm hp),
      Polynomial.natDegree_mul hm hp, ih, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_add_C]
    omega

end UniformOddZeta
