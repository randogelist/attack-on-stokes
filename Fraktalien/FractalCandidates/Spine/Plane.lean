import FractalCandidates.Spine.Dimension
import FractalCandidates.Spine.Digits

/-!
BX06. The six passing columns give exactly the sixth roots of unity.
The coding is a bijection on the actual arithmetic subset of K³.
-/

noncomputable section

open Set

namespace FractalCandidates

def root3 : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem root3_sq : root3 ^ 2 = -1 - root3 := by
  apply Complex.ext
  · simp [root3, pow_two] <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [root3, pow_two] <;> ring

def dir : Fin 6 → ℂ := ![1, root3, root3^2, -1, -root3, -(root3^2)]
def plane : (ℕ → Fin 6) → ℂ := code (fun _ => dir)
def R : Set ℂ := Set.range plane

private theorem cubic_factor (z : ℂ) :
    (z-1) * (z-root3) * (z-root3^2) = z^3 - 1 := by
  rw [root3_sq]
  linear_combination (1-z) * root3_sq

private theorem cubic_iff (z : ℂ) :
    z^3 = 1 ↔ z = 1 ∨ z = root3 ∨ z = root3^2 := by
  rw [← sub_eq_zero, ← cubic_factor]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

theorem dir_iff (z : ℂ) : z ∈ Set.range dir ↔ z ^ 6 = 1 := by
  have split : z ^ 6 = 1 ↔ z ^ 3 = 1 ∨ (-z) ^ 3 = 1 := by
    rw [← sub_eq_zero, show z ^ 6 - 1 = (z^3-1)*(z^3+1) by ring, mul_eq_zero,
      sub_eq_zero]
    have hn : z ^ 3 + 1 = 0 ↔ (-z) ^ 3 = 1 := by
      rw [show (-z)^3 = -(z^3) by ring, neg_eq_iff_eq_neg, ← eq_neg_iff_add_eq_zero]
    rw [hn]
  simp only [split, cubic_iff, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [dir]
  · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨5,rfl⟩

theorem dir_pow (i : Fin 6) : dir i ^ 6 = 1 := (dir_iff _).mp ⟨i,rfl⟩

theorem dir_norm (i : Fin 6) : ‖dir i‖ = 1 := by
  have hn : ‖root3‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq root3 = 1 by
      rw [Complex.normSq_apply]
      dsimp [root3]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], Real.sqrt_one]
  fin_cases i <;> simp [dir, norm_pow, hn]

set_option maxHeartbeats 1500000 in
theorem dir_dist (i j : Fin 6) (h : i ≠ j) : 1 ≤ dist (dir i) (dir j) := by
  rw [dist_eq_norm, Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | simp [dir, root3_sq] <;> norm_num [root3] <;> nlinarith only [hs]

theorem dirAlphabet : Alphabet (fun _ => dir) 1 2 1 where
  card := by norm_num
  pos := by norm_num
  nonneg := by norm_num
  gap := by norm_num
  bounded _ i := (dir_norm i).le
  separated _ i j := dir_dist i j
  diam _ i j := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [dir_norm, dir_norm]; norm_num)

def passing : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧ passes p.1 p.2.1 p.2.2}

def tripleMap (p : ℝ × ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + root3 * (p.2.1 : ℂ) + root3 ^ 2 * (p.2.2 : ℂ)

def column : Fin 6 → Fin 2 × Fin 2 × Fin 2 :=
  ![(1,0,0), (0,1,0), (0,0,1), (0,1,1), (1,0,1), (1,1,0)]

theorem column_iff (a b c : Fin 2) :
    (∃ i : Fin 6, column i = (a,b,c)) ↔
      a.val + b.val + c.val = 1 ∨ a.val + b.val + c.val = 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem column_dir (i : Fin 6) :
    dir i = (((column i).1.val : ℝ) : ℂ) +
      root3 * (((column i).2.1.val : ℝ) : ℂ) +
      root3 ^ 2 * (((column i).2.2.val : ℝ) : ℂ) := by
  fin_cases i <;> norm_num [dir, column, root3_sq] <;> ring

def readTriple (x : ℕ → Fin 6) : ℝ × ℝ × ℝ :=
  (k (fun n => (column (x n)).1), k (fun n => (column (x n)).2.1),
    k (fun n => (column (x n)).2.2))

theorem passing_range (hs : ScaleSpec) : passing = Set.range readTriple := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x,y,z⟩ hp
    change x ∈ K ∧ y ∈ K ∧ z ∈ K ∧ passes x y z at hp
    rcases hp with ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,hp⟩
    have hc (n : ℕ) : ∃ i : Fin 6, column i = (a n, b n, c n) :=
      (column_iff _ _ _).mpr ((triple_test hs a b c).mp hp n)
    choose d hd using hc
    exact ⟨d, by simp only [readTriple, hd]⟩
  · rintro _ ⟨d,rfl⟩
    refine ⟨⟨_,rfl⟩, ⟨_,rfl⟩, ⟨_,rfl⟩, (triple_test hs _ _ _).mpr ?_⟩
    intro n
    exact (column_iff _ _ _).mp ⟨d n, rfl⟩

theorem map_readTriple (hs : ScaleSpec) (x : ℕ → Fin 6) :
    tripleMap (readTriple x) = plane x := by
  let a : Bits := fun n => (column (x n)).1
  let b : Bits := fun n => (column (x n)).2.1
  let c : Bits := fun n => (column (x n)).2.2
  have hm (r : Bits) : HasSum
      (fun n => ((w n * ((r n).val : ℝ) : ℝ) : ℂ)) (k r : ℂ) :=
    Complex.hasSum_ofReal.mpr (k_sum hs r)
  have ht := ((hm a).add ((hm b).mul_left root3)).add ((hm c).mul_left (root3^2))
  change (k a : ℂ) + root3 * (k b : ℂ) + root3^2 * (k c : ℂ) =
    ∑' n, w n • dir (x n)
  rw [← ht.tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp only [a,b,c]
  rw [Complex.real_smul, column_dir]
  simp only [Complex.ofReal_mul]
  ring

theorem plane_bij (hs : ScaleSpec) : Set.BijOn tripleMap passing R := by
  rw [passing_range hs]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x, (map_readTriple hs x).symm⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    rw [map_readTriple hs, map_readTriple hs] at he
    exact congrArg readTriple (code_injective hs dirAlphabet he)
  · rintro _ ⟨x,rfl⟩
    exact ⟨readTriple x, ⟨x,rfl⟩, map_readTriple hs x⟩

theorem mem_plane (z : ℂ) : z ∈ R ↔
    ∃ d : ℕ → ℂ, (∀ n, d n ^ 6 = 1) ∧ (∑' n, w n • d n) = z := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun n => dir (x n), fun n => dir_pow _, rfl⟩
  · rintro ⟨d,hd,rfl⟩
    have hc (n : ℕ) : ∃ i, dir i = d n := (dir_iff _).mpr (hd n)
    choose x hx using hc
    refine ⟨x, ?_⟩
    simp only [plane, code, hx]

private theorem rotate_into (hs : ScaleSpec) {u : ℂ} (hu : u^6 = 1) :
    ∀ z ∈ R, u*z ∈ R := by
  rintro _ ⟨x,rfl⟩
  refine (mem_plane _).mpr ⟨fun n => u * dir (x n), ?_, ?_⟩
  · intro n
    rw [mul_pow, hu, dir_pow, one_mul]
  · have hh := ((summable_code hs dirAlphabet x).hasSum.mul_left u).tsum_eq
    refine Eq.trans ?_ hh
    refine tsum_congr fun n => ?_
    simp only [Complex.real_smul]
    ring

theorem rotation (hs : ScaleSpec) {u : ℂ} (hu : u^6 = 1) :
    (fun z => u*z) '' R = R := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact rotate_into hs hu z hz
  · intro z hz
    have hinv : (u⁻¹)^6 = 1 := by rw [inv_pow, hu, inv_one]
    have hne : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
    exact ⟨u⁻¹*z, rotate_into hs hinv z hz, mul_inv_cancel_left₀ hne z⟩

private theorem reflect_into (hs : ScaleSpec) : ∀ z ∈ R, star z ∈ R := by
  rintro _ ⟨x,rfl⟩
  refine (mem_plane _).mpr ⟨fun n => star (dir (x n)), ?_, ?_⟩
  · intro n
    rw [← star_pow, dir_pow, star_one]
  · have hh := (Complex.hasSum_conj'.mpr (summable_code hs dirAlphabet x).hasSum).tsum_eq
    refine Eq.trans ?_ hh
    refine tsum_congr fun n => ?_
    simp [Complex.real_smul, Complex.star_def]

theorem reflection (hs : ScaleSpec) : (fun z => star z) '' R = R := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact reflect_into hs z hz
  · intro z hz
    exact ⟨star z, reflect_into hs z hz, star_star z⟩

end FractalCandidates

end
