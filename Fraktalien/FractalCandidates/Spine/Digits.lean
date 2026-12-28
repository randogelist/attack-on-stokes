import FractalCandidates.Spine.Expansion

noncomputable section
open Set
namespace FractalCandidates

def num (m : ℕ) (i : Fin (m+1)) : ℝ := i.val
def digits (m n : ℕ) := series (num m) n

theorem num_bounds (m : ℕ) (i : Fin (m+1)) : num m i ∈ Icc 0 (m : ℝ) :=
  ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩

theorem digit_bound (hs : ScaleSpec) (m n : ℕ) (a : ℕ → Fin (m+1)) :
    digits m n a ∈ Icc 0 (S n * m) := by
  simpa only [digits, mul_zero] using series_bounds hs (num_bounds m) n a

theorem digit_step (hs : ScaleSpec) (m n : ℕ) (a : ℕ → Fin (m+1)) :
    digits m n a = w n * num m (a 0) + digits m (n+1) (shift a) :=
  series_step hs _ _ _

theorem ordered_children (hs : ScaleSpec) {m : ℕ} (hm : m ≤ 3) (n : ℕ)
    {i j : Fin (m+1)} (hij : i < j) :
    w n * num m i + S (n+1) * m < w n * num m j := by
  have ha : num m i + 1 ≤ num m j := by
    unfold num
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have hb : (m : ℝ) ≤ 3 := by exact_mod_cast hm
  nlinarith only [mul_le_mul_of_nonneg_left ha (hs.wpos n).le,
    mul_le_mul_of_nonneg_left hb (hs.pos (n+1)).le, hs.lower n]

theorem digits_inj (hs : ScaleSpec) {m : ℕ} (hm : m ≤ 3) (n : ℕ) :
    Function.Injective (digits m n) := by
  have head {j : ℕ} {a b : ℕ → Fin (m+1)} (he : digits m j a = digits m j b) :
      a 0 = b 0 ∧ digits m (j+1) (shift a) = digits m (j+1) (shift b) := by
    rw [digit_step hs m j a, digit_step hs m j b] at he
    have ha := digit_bound hs m (j+1) (shift a)
    have hb := digit_bound hs m (j+1) (shift b)
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · linarith only [ordered_children hs hm j h, ha.2, hb.1, he]
    · rw [h] at he
      exact ⟨h, add_left_cancel he⟩
    · linarith only [ordered_children hs hm j h, hb.2, ha.1, he]
  intro a b he
  funext i
  induction i generalizing n a b with
  | zero => exact (head he).1
  | succ i ih => exact ih (n := n+1) (a := shift a) (b := shift b) (head he).2

theorem k_inj (hs : ScaleSpec) : Function.Injective k :=
  digits_inj hs (m := 1) (by decide) 0

theorem k_sum (hs : ScaleSpec) (a : Bits) : HasSum (fun n => w n * (a n : ℝ)) (k a) :=
  (series_summable hs (num 1) 0 a).hasSum

theorem sumset_succ (m : ℕ) (x : ℝ) :
    x ∈ sumset (m+1) ↔ ∃ y ∈ K, ∃ z ∈ sumset m, y+z = x := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a 0, (a 0).property, ∑ i : Fin m, (a i.succ : ℝ),
      ⟨fun i => a i.succ, rfl⟩, ?_⟩
    exact (Fin.sum_univ_succ (fun i => (a i : ℝ))).symm
  · rintro ⟨y,hy,_,⟨a,rfl⟩,rfl⟩
    refine ⟨Fin.cons (α := fun _ => ↥K) ⟨y,hy⟩ a, ?_⟩
    simp [Fin.sum_univ_succ]

def addBit {m : ℕ} (a : Bits) (b : ℕ → Fin (m+1)) (n : ℕ) : Fin (m+2) :=
  ⟨(a n).val + (b n).val, by have ha := (a n).isLt; have hb := (b n).isLt; omega⟩

theorem addBit_sum (hs : ScaleSpec) {m : ℕ} (a : Bits) (b : ℕ → Fin (m+1)) :
    k a + digits m 0 b = digits (m+1) 0 (addBit a b) := by
  have hh := (k_sum hs a).add (series_summable hs (num m) 0 b).hasSum
  symm
  unfold digits series
  convert hh.tsum_eq using 1
  apply tsum_congr
  intro i
  simp [num, addBit, mul_add]

theorem sumset_eq (hs : ScaleSpec) (m : ℕ) : sumset m = range (digits m 0) := by
  induction m with
  | zero =>
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨fun _ => 0, by simp [digits, series, num]⟩
    · rintro ⟨a,rfl⟩
      refine ⟨Fin.elim0, ?_⟩
      have ha (i : ℕ) : (a i).val = 0 := by
        have := (a i).isLt
        omega
      simp [digits, series, num, ha]
  | succ m ih =>
    ext x
    rw [sumset_succ, ih]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
      exact ⟨addBit a b, (addBit_sum hs a b).symm⟩
    · rintro ⟨d,rfl⟩
      let a : Bits := fun i => ⟨min 1 (d i).val, by omega⟩
      let b : ℕ → Fin (m+1) := fun i => ⟨(d i).val - 1, by have := (d i).isLt; omega⟩
      have he : addBit a b = d := by
        ext i
        simp only [addBit, a, b]
        omega
      exact ⟨k a, ⟨a,rfl⟩, digits m 0 b, ⟨b,rfl⟩, (addBit_sum hs a b).trans (by rw [he])⟩

def passes (x y z : ℝ) : Prop := ∃ v ∈ K, x+y+z = S 0 + v

theorem triple_test (hs : ScaleSpec) (a b c : Bits) :
    passes (k a) (k b) (k c) ↔ ∀ n,
      (a n).val + (b n).val + (c n).val = 1 ∨
      (a n).val + (b n).val + (c n).val = 2 := by
  let d : ℕ → Fin 4 := addBit c (addBit a b)
  let e (z : Bits) (n : ℕ) : Fin 4 := ⟨1 + (z n).val, by have := (z n).isLt; omega⟩
  have ht : k a + k b + k c = digits 3 0 d := by
    rw [add_comm _ (k c)]
    change k c + (k a + digits 1 0 b) = _
    rw [addBit_sum hs, addBit_sum hs]
  have hz (z : Bits) : S 0 + k z = digits 3 0 (e z) := by
    symm
    unfold digits series
    convert (hs.total.add (k_sum hs z)).tsum_eq using 1
    apply tsum_congr
    intro i
    simp [num, e, mul_add]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,he⟩ n
    rw [ht, hz] at he
    have hn := congrArg Fin.val (congrFun (digits_inj hs (m := 3) le_rfl 0 he) n)
    simp only [d, e, addBit] at hn
    have := (z n).isLt
    omega
  · intro hn
    let z : Bits := fun n => ⟨(d n).val - 1, by
      have := hn n
      simp only [d, addBit]
      omega⟩
    have he : d = e z := by
      ext n
      have := hn n
      simp only [e, z, d, addBit]
      omega
    exact ⟨k z, ⟨z,rfl⟩, ht.trans ((congrArg (digits 3 0) he).trans (hz z).symm)⟩

/-- BX05, including all larger sumsets. -/
theorem sumset_interval (hs : ScaleSpec) (m : ℕ) (hm : 4 ≤ m) :
    sumset m = Icc 0 (S 0 * m) := by
  rw [sumset_eq hs]
  refine Set.Subset.antisymm (range_subset_iff.mpr (digit_bound hs m 0)) ?_
  intro x hx
  refine realize hs (d := num m) (N := 0) (fun n => Icc 0 (S n * m)) m ?_ ?_ hx
  · intro n _ y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  · intro n _ y hy
    have hc : w n ≤ S (n+1) * m := by
      have hh : (4 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith only [hs.upper n, mul_le_mul_of_nonneg_left hh (hs.pos (n+1)).le]
    have aux (i : ℕ) (hi : i ≤ m) (hu : y ≤ w n * i + S (n+1) * m) :
        ∃ j : Fin (m+1), y - w n * num m j ∈ Icc 0 (S (n+1) * m) := by
      induction i with
      | zero => exact ⟨0, by simpa [num, Set.mem_Icc] using And.intro hy.1 hu⟩
      | succ i ih =>
        by_cases hl : y < w n * (i+1 : ℕ)
        · apply ih (by omega)
          push_cast at hl
          linarith
        · exact ⟨⟨i+1, by omega⟩, sub_nonneg.mpr (le_of_not_gt hl),
            sub_le_iff_le_add'.mpr hu⟩
    apply aux m le_rfl
    unfold w
    linarith only [hy.2]

end FractalCandidates

end
