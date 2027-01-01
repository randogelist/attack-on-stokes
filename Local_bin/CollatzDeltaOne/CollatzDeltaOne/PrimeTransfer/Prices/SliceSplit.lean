import CollatzUniformPrefixBound.Spine.Layers

/-!
Split off a sparse exceptional subset of each slice before the
second moment estimate. Only its cardinality enters the first moment.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined.Split
open Finset CollatzUniformPrefixBound
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def part {b : ℕ} (a h i : ℕ) (S : Finset (Word b)) : Res h → ℝ :=
  cyclicConv (massAt S (pMap a b h)) (sMass a h i (h-i))

theorem decompose {a b h i : ℕ} {S T : Finset (Word b)}
    (hu : S ∪ T = slice b (h-i)) (hd : Disjoint S T) (x : Res h) :
    layer a b h i x = part a h i S x + part a h i T x := by
  unfold layer pMass part cyclicConv massAt
  rw [← hu, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro r _
  rw [sum_union hd, add_mul]

private theorem part_mass {b : ℕ} (a h i : ℕ) (T : Finset (Word b)) :
    ∑ x, part a h i T x = ((slice a i).card:ℝ) * (T.card : ℝ) := by
  simp only [part, sMass, conv_mass]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ slice a i, (T.card:ℝ) := by
      refine sum_congr rfl ?_
      intro u _
      rw [sum_comm]
      simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem sparse {n a b L : ℕ} (hL : L^2 ≤ n) (hab : a+b=n)
    (h i : ℕ) (T : Finset (Word b))
    (ht : (n:ℝ)^8 * (T.card:ℝ) ≤ (2:ℝ)^(b+216)) :
    (n:ℝ)^7 * defect h (part a h i T) * (L:ℝ)^2 ≤ 4 * (2:ℝ)^(n+216) := by
  have he : 0 ≤ defect h (part a h i T) := sum_nonneg fun _ _ => abs_nonneg _
  have hx : defect h (part a h i T) ≤ 4 * (((slice a i).card:ℝ) * (T.card:ℝ)) := by
    rw [← part_mass a h i T]
    refine defect_le h _ ?_
    intro x
    unfold part cyclicConv sMass
    exact sum_nonneg (fun _ _ => mul_nonneg (massAt_nonneg _ _ _) (massAt_nonneg _ _ _))
  calc
    _ ≤ (n:ℝ)^7 * defect h (part a h i T) * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hL) (by positivity)
    _ = (n:ℝ)^8 * defect h (part a h i T) := by ring
    _ ≤ (n:ℝ)^8 * (4 * (((slice a i).card:ℝ) * (T.card:ℝ))) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 4 * (((slice a i).card:ℝ) * ((n:ℝ)^8 * (T.card:ℝ))) := by ring
    _ ≤ 4 * ((2:ℝ)^a * 2^(b+216)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (slice_bound _ _) ht (by positivity) (by positivity)) (by norm_num)
    _ = _ := by rw [← pow_add, ← Nat.add_assoc, hab]

theorem slice_energy {a b h j : ℕ} (S : Finset (Word b)) (hS : S ⊆ slice b j)
    (hoff : (∑ w ∈ S, (offset w : ℝ)) ≤ (4:ℝ)^b / 2^18)
    (hD : (3:ℝ)^(h+1) ≤ (2:ℝ)^b / 2^20) :
    (3:ℝ)^(h+1) * (∑ x, massAt S (pMap a b h) x ^ 2) ≤ ((1/340) * (2:ℝ)^b)^2 := by
  let f := pMap a b h
  let D : ℕ := 3^(h+1)
  let T (x : Res h) := S.filter fun w => f w = x
  have he (x : Res h) :
      (3:ℝ)^(h+1) * massAt S (pMap a b h) x ^ 2 ≤
        (3:ℝ)^(h+1) * massAt S (pMap a b h) x + 2 * ∑ w ∈ T x, (offset w : ℝ) := by
    have inj : Set.InjOn (fun w : Word b => offset w / D) (↑(T x) : Set (Word b)) := by
      intro u hu v hv hd
      change u ∈ T x at hu
      change v ∈ T x at hv
      change offset u / D = offset v / D at hd
      obtain ⟨hu',hu''⟩ := mem_filter.mp hu
      obtain ⟨hv',hv''⟩ := mem_filter.mp hv
      have hc : Nat.Coprime D (2^a) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      have ht : ((2^a * offset u : ℕ) : Res h) = ((2^a * offset v : ℕ) : Res h) := by
        push_cast
        exact hu''.trans hv''.symm
      have hm : offset u % D = offset v % D :=
        Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp ht)
      apply offset_injective u v (((mem_slice u).mp (hS hu')).trans ((mem_slice v).mp (hS hv')).symm)
      calc
        _ = offset u % D + D * (offset u / D) := (Nat.mod_add_div _ _).symm
        _ = offset v % D + D * (offset v / D) := by rw [hm, hd]
        _ = _ := Nat.mod_add_div _ _
    have ht := fiber_energy (D := D) (T x) inj
    have hc : (D:ℝ) = (3:ℝ)^(h+1) := by simp [D]
    rw [hc] at ht
    have hmass : massAt S (pMap a b h) x = ((T x).card : ℝ) := by
      rw [massAt_card]
      apply congrArg (fun U : Finset (Word b) => (U.card : ℝ))
      ext w
      simp [T, f]
    rw [hmass]
    exact ht
  have hf : (∑ x, ∑ w ∈ T x, (offset w : ℝ)) = ∑ w ∈ S, (offset w : ℝ) := by
    simp only [T, sum_filter]
    rw [sum_comm]
    simp
  rw [mul_sum]
  refine le_trans (sum_le_sum (s := univ) (fun x _ => he x)) ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf]
  have hm : (∑ x, massAt S (pMap a b h) x) = (S.card : ℝ) := massAt_total _ _
  have hcard : (S.card:ℝ) ≤ 2^b :=
    (Nat.cast_le.mpr (card_le_card hS)).trans (slice_bound b j)
  rw [hm]
  have hs : (4:ℝ)^b = ((2:ℝ)^b)^2 := by
    rw [← pow_mul (2:ℝ) b 2, Nat.mul_comm b 2, pow_mul (2:ℝ) 2 b]
    norm_num
  have ho : (∑ w ∈ S, (offset w : ℝ)) ≤ ((2:ℝ)^b)^2 / 2^18 := by
    rw [← hs]
    exact hoff
  calc
    _ ≤ (2:ℝ)^b / 2^20 * 2^b + 2 * (((2:ℝ)^b)^2 / 2^18) :=
      add_le_add (mul_le_mul hD hcard (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left ho (by norm_num))
    _ ≤ _ := by nlinarith only [sq_nonneg ((2:ℝ)^b)]


#print axioms slice_energy
#print axioms sparse
end CollatzDeltaOne.Positive.Windows.Refined.Split
end
