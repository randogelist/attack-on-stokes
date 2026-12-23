import FRONTIER10B.Spine.C10Atoms
import Mathlib

/-! A rational positive pairing gives an invertible real Gram factor.
The private rational elimination below is from the project's
URHConditional.Spine.S01.Spine.Eliminate, stopping at factor_positive. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C10

private def Pos {n : ℕ} (A : Fin n → Fin n → ℚ) : Prop :=
  ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * A i j * v j

private def Factors {n : ℕ} (A : Fin n → Fin n → ℚ) : Prop :=
  ∃ (L : Fin n → Fin n → ℚ) (D : Fin n → ℚ),
    (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧
    (∀ i, 0 < D i) ∧
    ∀ i j, A i j = ∑ k, D k * L i k * L j k

private def border {n : ℕ} (B : Fin n → Fin n → ℚ) :
    Fin (n+1) → Fin (n+1) → ℚ :=
  Fin.cons (fun _ => 0) (fun i => Fin.cons 0 (B i))

/-- Eliminate the first coordinate by making the rank-one term vanish. -/
private theorem pos_tail {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℚ)
    (B : Fin n → Fin n → ℚ) (w : Fin (n+1) → ℚ) (d : ℚ)
    (hw : w 0 = 1)
    (splitA : ∀ i j, A i j = d * w i * w j + border B i j)
    (hp : Pos A) : Pos B := by
  intro v hv
  let x : Fin (n+1) → ℚ := Fin.cons (-(∑ j : Fin n, w j.succ * v j)) v
  have hx : x ≠ 0 := by
    intro he
    apply hv
    funext j
    simpa [x] using congrFun he j.succ
  have annihilate : (∑ j, w j * x j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp [x, hw]
  have row (i : Fin (n+1)) :
      (∑ j, x i * A i j * x j) = ∑ j, x i * border B i j * x j := by
    calc
      _ = ∑ j, ((x i * d * w i) * (w j * x j) + x i * border B i j * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [splitA i j]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, annihilate, mul_zero, zero_add]
  have h := hp x hx
  have hq : (∑ i, ∑ j, x i * A i j * x j) = ∑ i, ∑ j, x i * border B i j * x j :=
    Finset.sum_congr rfl fun i _ => row i
  rw [hq] at h
  simpa [Fin.sum_univ_succ, border, x] using h

/-- Adjoin a positive pivot and the entries of the first column. -/
private theorem factors_step {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℚ)
    (B : Fin n → Fin n → ℚ) (w : Fin (n+1) → ℚ) (d : ℚ)
    (hw : w 0 = 1) (hd : 0 < d)
    (splitA : ∀ i j, A i j = d * w i * w j + border B i j)
    (tail : Factors B) : Factors A := by
  obtain ⟨L, D, unit, upper, piv, prod⟩ := tail
  let rows : Fin (n+1) → Fin n → ℚ := Fin.cons (fun _ => 0) L
  let L' : Fin (n+1) → Fin (n+1) → ℚ := fun i => Fin.cons (w i) (rows i)
  let D' : Fin (n+1) → ℚ := Fin.cons d D
  refine ⟨L', D', ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa [L'] using hw
    | succ i => simpa [L', rows] using unit i
  · intro i j
    induction j using Fin.cases with
    | zero =>
      intro h
      exact (Nat.not_lt_zero i.val h).elim
    | succ j =>
      induction i using Fin.cases with
      | zero => intro _; simp [L', rows]
      | succ i =>
        intro h
        have hij : i < j := Nat.lt_of_succ_lt_succ h
        simpa [L', rows] using upper i j hij
  · intro i
    induction i using Fin.cases with
    | zero => simpa [D'] using hd
    | succ i => simpa [D'] using piv i
  · intro i j
    rw [splitA i j, Fin.sum_univ_succ]
    simp only [D', L', Fin.cons_zero, Fin.cons_succ]
    apply congrArg (fun z : ℚ => d * w i * w j + z)
    induction i using Fin.cases with
    | zero => simp [border, rows]
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [border, rows]
      | succ j => simpa [border, rows] using prod i j

private theorem factor_positive :
    ∀ (n : ℕ) (A : Fin n → Fin n → ℚ), (∀ i j, A i j = A j i) →
      Pos A → Factors A := by
  intro n
  induction n with
  | zero =>
    intro A _ _
    refine ⟨fun _ _ => 0, fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
  | succ n ih =>
    intro A hsym hp
    let d := A 0 0
    let e : Fin (n+1) → ℚ := Fin.cons 1 (fun _ => 0)
    have he : e ≠ 0 := by
      intro h
      have hh := congrFun h 0
      simp [e] at hh
    have hd : 0 < d := by
      simpa [Fin.sum_univ_succ, e, d] using hp e he
    let w : Fin (n+1) → ℚ := fun i => A i 0 / d
    have hw : w 0 = 1 := div_self (ne_of_gt hd)
    have hw' (i : Fin (n+1)) : d * w i = A i 0 := by
      dsimp only [w]
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hd)]
    let B : Fin n → Fin n → ℚ := fun i j =>
      A i.succ j.succ - d * w i.succ * w j.succ
    have symB (i j : Fin n) : B i j = B j i := by
      dsimp only [B]
      rw [hsym i.succ j.succ, mul_right_comm d (w i.succ) (w j.succ)]
    have splitA (i j : Fin (n+1)) : A i j = d * w i * w j + border B i j := by
      induction i using Fin.cases with
      | zero =>
        rw [hw, mul_one, hw', hsym 0 j]
        simp [border]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          rw [hw, mul_one, hw']
          simp [border]
        | succ j =>
          simp [border, B] <;> ring
    exact factors_step A B w d hw hd splitA
      (ih B symB (pos_tail A B w d hw splitA hp))


open Matrix

/-- Columns of V have exactly the prescribed Gram entries. The diagonal
pivots have positive real square roots, so these columns form a basis. -/
theorem real_gram {m : ℕ} (f : ℕ → ℚ)
    (hp : ∀ v : Fin m → ℚ, v ≠ 0 → 0 < pairing f v) :
    ∃ V : Matrix (Fin m) (Fin m) ℝ, IsUnit V ∧
      ∀ i j, (V.transpose * V) i j = ((entry f i.val j.val : ℚ) : ℝ) := by
  let A : Fin m → Fin m → ℚ := fun i j => entry f i.val j.val
  have hs : ∀ i j, A i j = A j i := by
    intro i j
    unfold A entry
    rw [add_comm (f i.val) (f j.val), add_right_comm (11 : ℚ) (i.val : ℚ) (j.val : ℚ)]
  obtain ⟨L, D, hdiag, hzero, hpiv, hprod⟩ := factor_positive m A hs hp
  let V : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun k i => Real.sqrt (D k : ℝ) * (L i k : ℝ)
  have hD (k : Fin m) : 0 < (D k : ℝ) := by exact_mod_cast hpiv k
  have htri : V.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [V, hzero j i h]
  have hdet : 0 < V.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_pos fun i _ => ?_
    simpa [V, hdiag i] using Real.sqrt_pos.mpr (hD i)
  refine ⟨V, (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hdet.ne'), ?_⟩
  intro i j
  change (V.transpose * V) i j = (A i j : ℝ)
  rw [Matrix.mul_apply, hprod i j, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply, V, Matrix.of_apply, Rat.cast_mul]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hD k).le, mul_assoc]

end FRONTIER10B.C10
end
