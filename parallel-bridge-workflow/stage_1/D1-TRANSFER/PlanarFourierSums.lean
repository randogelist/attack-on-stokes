import ModifiedNSE.InitialEnergy

namespace D1Transfer.PlanarSquares
open ModifiedNSE

private noncomputable def axisWeight (R x : ℝ) : ℝ := R^2 / (R^2 + x^2)

private theorem range_weight {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    ∑ n ∈ Finset.range N, axisWeight R n ≤ 4*R := by
  have pos : 0 < R := by linarith
  have bound (M : ℕ) : ∑ n ∈ Finset.range M, axisWeight R n ≤
      4*R^2 * (1/R - 1/(R+M)) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h : axisWeight R m ≤ 4*R^2 * (1/(R+m) - 1/(R+(m+1))) := by
        unfold axisWeight
        field_simp [show 0 < R^2 + (m:ℝ)^2 by positivity,
          show 0 < R + (m:ℝ) by positivity, show 0 < R + ((m:ℝ)+1) by positivity]
        have hm : 0 ≤ (m : ℝ) := by positivity
        have hprod : (R+m)*(R+(m+1)) ≤ 4*(R^2+(m:ℝ)^2) := by
          nlinarith [sq_nonneg (R-(m:ℝ)), mul_nonneg (sub_nonneg.mpr hR) (add_nonneg pos.le hm),
            sq_nonneg ((m:ℝ)-1/2)]
        nlinarith only [hprod]
      linarith
  apply (bound N).trans
  calc
    _ ≤ 4*R^2 * (1/R) := by gcongr; exact sub_le_self _ (by positivity)
    _ = _ := by field_simp

private theorem integer_weight {R : ℝ} (hR : 1 ≤ R) (s : Finset ℤ) :
    ∑ k ∈ s, axisWeight R k ≤ 8*R := by
  classical
  let N := s.sup Int.natAbs + 1
  let p : ℕ → ℤ := fun n => n
  let m : ℕ → ℤ := fun n => -(n : ℤ)
  let A := (Finset.range N).image p
  let B := (Finset.range N).image m
  have subset : s ⊆ A ∪ B := by
    intro x hx
    have hn : x.natAbs ∈ Finset.range N := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hx))
    rcases le_or_gt 0 x with hp | hm
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hn,by change (x.natAbs : ℤ) = x; omega⟩)
    · apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hn,?_⟩)
      change -((x.natAbs : ℕ) : ℤ) = x
      omega
  have nn (x : ℤ) : 0 ≤ axisWeight R x := by unfold axisWeight; positivity
  have both := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x : ℤ => axisWeight R x)
  have nonneg := Finset.sum_nonneg (s := A ∩ B) (fun x _ => nn x)
  have ha : ∑ k ∈ A, axisWeight R k ≤ 4*R := by
    rw [show A = _ from rfl, Finset.sum_image (by intro a _ b _ he; change (a:ℤ) = (b:ℤ) at he; exact_mod_cast he : Set.InjOn p _)]
    simpa [p] using range_weight hR N
  have hb : ∑ k ∈ B, axisWeight R k ≤ 4*R := by
    rw [show B = _ from rfl, Finset.sum_image (by
      intro a _ b _ he
      change -(a:ℤ) = -(b:ℤ) at he
      exact_mod_cast neg_injective he : Set.InjOn m _)]
    simpa [m,axisWeight] using range_weight hR N
  apply (Finset.sum_le_sum_of_subset_of_nonneg subset (fun x _ _ => nn x)).trans
  linarith

private noncomputable def sobolevWeight (R : ℝ) (k : Mode 2) : ℝ :=
  1 + (latticeSq k : ℝ) / R^2

private theorem mode_inverse_weight {R : ℝ} (hR : 1 ≤ R) (s : Finset (Mode 2)) :
    ∑ k ∈ s, (sobolevWeight R k)⁻¹ ^ 2 ≤ 64*R^2 := by
  classical
  have pos : 0 < R := by linarith
  let pair (k : Mode 2) := (k 0,k 1)
  let A := s.image (fun k => k 0)
  let B := s.image (fun k => k 1)
  let w (p : ℤ × ℤ) := axisWeight R p.1 * axisWeight R p.2
  have nn (z : ℤ) : 0 ≤ axisWeight R z := by unfold axisWeight; positivity
  calc
    _ ≤ ∑ k ∈ s, w (pair k) := by
      apply Finset.sum_le_sum
      intro k _
      dsimp [w,pair,sobolevWeight,latticeSq,axisWeight]
      rw [Fin.sum_univ_two]
      push_cast
      have h0 := sq_nonneg ((k 0 : ℤ) : ℝ)
      have h1 := sq_nonneg ((k 1 : ℤ) : ℝ)
      have hpos : 0 < R^2 + ((k 0:ℤ):ℝ)^2 + ((k 1:ℤ):ℝ)^2 := by positivity
      have he : 1 + (((k 0:ℤ):ℝ)^2 + ((k 1:ℤ):ℝ)^2) / R^2 =
          (R^2 + ((k 0:ℤ):ℝ)^2 + ((k 1:ℤ):ℝ)^2) / R^2 := by field_simp; ring
      rw [he,inv_div,mul_comm (R^2 / _)]
      rw [div_pow, div_mul_div_comm, ← sq (R^2)]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg h0 h1, mul_nonneg (sq_nonneg R) h0, mul_nonneg (sq_nonneg R) h1,
        sq_nonneg (((k 0:ℤ):ℝ)^2), sq_nonneg (((k 1:ℤ):ℝ)^2)]
    _ = ∑ p ∈ s.image pair, w p := by
      symm
      apply Finset.sum_image
      intro a _ b _ he
      funext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    _ ≤ ∑ p ∈ A ×ˢ B, w p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hk,Finset.mem_image_of_mem _ hk⟩
      · exact fun p _ _ => mul_nonneg (nn _) (nn _)
    _ = (∑ z ∈ A, axisWeight R z) * (∑ z ∈ B, axisWeight R z) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [w,Finset.mul_sum]
    _ ≤ (8*R)*(8*R) := mul_le_mul (integer_weight hR _) (integer_weight hR _)
      (Finset.sum_nonneg fun z _ => nn z) (by positivity)
    _ = _ := by ring

/-- On physical squares of side 2πR, the squared absolute Fourier sum costs
at most a fixed multiple of cell area times the inhomogeneous H² sum.
The estimate holds for every finite set of native modes, including zero. -/
theorem square_fourier_sum_bound {R : ℝ} (hR : 1 ≤ R) (s : Finset (Mode 2))
    (c : Mode 2 → ℂ) :
    (∑ k ∈ s, ‖c k‖)^2 ≤ 64 * R^2 *
      ∑ k ∈ s, ((1 + (latticeSq k : ℝ) / R^2) * ‖c k‖)^2 := by
  have h (k : Mode 2) : 0 < sobolevWeight R k := by
    dsimp [sobolevWeight,latticeSq]
    positivity
  have eq (k : Mode 2) : (sobolevWeight R k)⁻¹ * (sobolevWeight R k * ‖c k‖) = ‖c k‖ := by
    rw [← mul_assoc,inv_mul_cancel₀ (h k).ne',one_mul]
  have H := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => (sobolevWeight R k)⁻¹)
    (fun k => sobolevWeight R k * ‖c k‖)
  simp_rw [eq] at H
  exact H.trans (mul_le_mul_of_nonneg_right (mode_inverse_weight hR s)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms square_fourier_sum_bound
end D1Transfer.PlanarSquares
