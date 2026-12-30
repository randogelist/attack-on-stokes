import BUGEAUD_DURAND.ArithmeticReduction

/-! Exact modular residue reduction of the raw numerator alphabet.
This is the finite arithmetic counterpart of the Fourier residual
operator, with the two end intervals and denominator scaling explicit.
No cancellation or occupancy estimate is assumed. -/
namespace BugeaudDurand.ResidueCount

open Set
open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.ArithmeticReduction

noncomputable section

/-- Raw numerators at a fixed integer denominator. -/
def rawNumerators (M a q c : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q+1)).filter (fun p =>
    |(q:ℤ)*(a:ℤ)-(M:ℤ)*(p:ℤ)| ≤ (c:ℤ)*(q:ℤ))

theorem BD_rawNumerator_mem {M a q c p : ℕ} :
    p ∈ rawNumerators M a q c ↔
      p ≤ q ∧ |(q:ℤ)*(a:ℤ)-(M:ℤ)*(p:ℤ)| ≤ (c:ℤ)*(q:ℤ) := by
  classical
  unfold rawNumerators
  rw [Finset.mem_filter,Finset.mem_range]
  omega

/-- Exact ordinary Euclidean division, cast to signed arithmetic. -/
theorem BD_residue_split (M a q : ℕ) :
    (q:ℤ)*(a:ℤ) =
      (M:ℤ)*((q*a/M:ℕ):ℤ)+((q*a%M:ℕ):ℤ) := by
  have he := Nat.mod_add_div (q*a) M
  exact_mod_cast he.symm.trans (Nat.add_comm _ _)

/-- The only possible hit numerators are the two adjacent integer
quotients. The lower and upper residue windows are disjoint at fine
scale; no modular distribution assumption enters this identity. -/
theorem BD_residue_hit_iff (M a q c p : ℕ)
    (hM : 0 < M) (ha : a ≤ M) (hscale : 2*c*q < M) :
    p ∈ rawNumerators M a q c ↔
      (p = q*a/M ∧ q*a%M ≤ c*q) ∨
      (p = q*a/M+1 ∧ M-q*a%M ≤ c*q) := by
  let k := q*a/M
  let r := q*a%M
  have hr : r < M := Nat.mod_lt _ hM
  have hsplit : M*k+r = q*a := by
    have hh := Nat.mod_add_div (q*a) M
    simpa only [k,r,add_comm] using hh
  have hqa : q*a ≤ M*q := by
    simpa only [mul_comm] using Nat.mul_le_mul_left q ha
  have hkq : k ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hM
    calc
      M*k ≤ M*k+r := Nat.le_add_right _ _
      _ = q*a := hsplit
      _ ≤ M*q := hqa
  have hMZ : (0:ℤ) < (M:ℤ) := by exact_mod_cast hM
  have hrZ : (r:ℤ) < (M:ℤ) := by exact_mod_cast hr
  have hcM : c*q < M := by
    have hh : 2*(c*q) < M := by simpa only [mul_assoc] using hscale
    omega
  have hsZ : (c:ℤ)*(q:ℤ) < (M:ℤ) := by
    have hh : c*q < M := hcM
    exact_mod_cast hh
  have hsI : (q:ℤ)*(a:ℤ) = (M:ℤ)*(k:ℤ)+(r:ℤ) := BD_residue_split M a q
  change p ∈ rawNumerators M a q c ↔
    (p=k ∧ r≤c*q) ∨ (p=k+1 ∧ M-r≤c*q)
  constructor
  · intro hp
    obtain ⟨hpq,hres⟩ := BD_rawNumerator_mem.mp hp
    rw [hsI] at hres
    have hupper := (abs_le.mp hres).2
    have hlower := (abs_le.mp hres).1
    have hpk : k ≤ p := by
      by_contra hn
      have hh : p+1 ≤ k := by omega
      have hhZ : (p:ℤ)+1 ≤ (k:ℤ) := by exact_mod_cast hh
      have hmul := mul_le_mul_of_nonneg_left hhZ hMZ.le
      have hr0 : (0:ℤ) ≤ r := Int.natCast_nonneg _
      linarith only [hmul,hupper,hr0,hsZ]
    have hpk' : p ≤ k+1 := by
      by_contra hn
      have hh : k+2 ≤ p := by omega
      have hhZ : (k:ℤ)+2 ≤ (p:ℤ) := by exact_mod_cast hh
      have hmul := mul_le_mul_of_nonneg_left hhZ hMZ.le
      linarith only [hmul,hlower,hrZ,hsZ]
    rcases (show p=k ∨ p=k+1 by omega) with hp | hp
    · left
      refine ⟨hp,?_⟩
      subst p
      have hres' : (r:ℤ) ≤ (c:ℤ)*(q:ℤ) := by linarith only [hupper]
      exact_mod_cast hres'
    · right
      refine ⟨hp,?_⟩
      subst p
      push_cast at hlower
      have hres' : (M:ℤ)-(r:ℤ) ≤ (c:ℤ)*(q:ℤ) := by linarith only [hlower]
      exact_mod_cast (show ((M-r:ℕ):ℤ) ≤ (c:ℤ)*(q:ℤ) by
        rw [Int.natCast_sub hr.le]; exact hres')
  · rintro (⟨rfl,hlo⟩ | ⟨rfl,hhi⟩)
    · apply BD_rawNumerator_mem.mpr
      refine ⟨hkq,?_⟩
      rw [hsI,show (M:ℤ)*(k:ℤ)+(r:ℤ)-(M:ℤ)*(k:ℤ) = (r:ℤ) by ring]
      rw [abs_of_nonneg (Int.natCast_nonneg r)]
      exact_mod_cast hlo
    · have hrp : 0 < r := by omega
      have hklt : k < q := by
        by_contra hn
        have hke : k=q := by omega
        rw [hke] at hsplit
        omega
      apply BD_rawNumerator_mem.mpr
      refine ⟨hklt,?_⟩
      rw [hsI]
      push_cast
      rw [show (M:ℤ)*(k:ℤ)+(r:ℤ)-(M:ℤ)*((k:ℤ)+1) = (r:ℤ)-(M:ℤ) by ring,
        abs_of_neg (sub_neg.mpr hrZ)]
      have hhiI : ((M-r:ℕ):ℤ) ≤ (c:ℤ)*(q:ℤ) := by exact_mod_cast hhi
      rw [Int.natCast_sub hr.le] at hhiI
      linarith only [hhiI]

/-- At the fine scale the count is exactly the sum of two disjoint
one-sided modular indicators, not a smoothed approximation. -/
theorem BD_rawNumerator_residue_count (M a q c : ℕ)
    (hM : 0 < M) (ha : a ≤ M) (hscale : 2*c*q < M) :
    (rawNumerators M a q c).card =
      (if q*a%M ≤ c*q then 1 else 0) +
      (if M-q*a%M ≤ c*q then 1 else 0) := by
  classical
  have hr := Nat.mod_lt (q*a) hM
  have hs : 2*(c*q) < M := by simpa only [mul_assoc] using hscale
  by_cases hlo : q*a%M ≤ c*q
  · have hhi : ¬ M-q*a%M ≤ c*q := by omega
    have he : rawNumerators M a q c = {q*a/M} := by
      ext p
      rw [BD_residue_hit_iff M a q c p hM ha hscale]
      simp [hlo,hhi]
    simp [he,hlo,hhi]
  · by_cases hhi : M-q*a%M ≤ c*q
    · have he : rawNumerators M a q c = {q*a/M+1} := by
        ext p
        rw [BD_residue_hit_iff M a q c p hM ha hscale]
        simp [hlo,hhi]
      simp [he,hlo,hhi]
    · have he : rawNumerators M a q c = ∅ := by
        ext p
        rw [BD_residue_hit_iff M a q c p hM ha hscale]
        simp [hlo,hhi]
      simp [he,hlo,hhi]

/-- Exact rescaling of the integer residual when both numerator and
denominator are divisible by d. -/
theorem BD_rescale_residual (M a q p d : ℕ) :
    |((d*q:ℕ):ℤ)*(a:ℤ)-(M:ℤ)*((d*p:ℕ):ℤ)| =
      (d:ℤ)*|(q:ℤ)*(a:ℤ)-(M:ℤ)*(p:ℤ)| := by
  push_cast
  rw [show (d:ℤ)*(q:ℤ)*(a:ℤ)-(M:ℤ)*((d:ℤ)*(p:ℤ)) =
    (d:ℤ)*((q:ℤ)*(a:ℤ)-(M:ℤ)*(p:ℤ)) by ring,
    abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]

theorem BD_rescale_member (M a q c p d : ℕ) (hd : 0 < d) :
    d*p ∈ rawNumerators M a (d*q) c ↔ p ∈ rawNumerators M a q c := by
  rw [BD_rawNumerator_mem,BD_rawNumerator_mem,BD_rescale_residual]
  have hdZ : (0:ℤ) < d := by exact_mod_cast hd
  have he : (c:ℤ)*((d*q:ℕ):ℤ) = (d:ℤ)*((c:ℤ)*(q:ℤ)) := by
    push_cast
    ring
  rw [he,mul_le_mul_iff_of_pos_left hdZ]
  exact ⟨fun h => ⟨Nat.le_of_mul_le_mul_left h.1 hd,h.2⟩,
    fun h => ⟨Nat.mul_le_mul_left d h.1,h.2⟩⟩

/-- The numerators divisible by d are exactly a rescaled image of the
raw smaller-denominator hit set. This discharges the finite d-scaling
step in the Möbius expansion. -/
theorem BD_divisible_raw_image (M a q c d : ℕ) (hd : 0 < d) :
    ((rawNumerators M a (d*q) c).filter (fun p => d ∣ p)) =
      (rawNumerators M a q c).image (fun p => d*p) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hdiv⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,rfl⟩ := hdiv
    exact Finset.mem_image.mpr ⟨k,(BD_rescale_member M a q c k d hd).mp hp,rfl⟩
  · intro hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨(BD_rescale_member M a q c k d hd).mpr hk,⟨k,rfl⟩⟩

theorem BD_divisible_raw_count (M a q c d : ℕ) (hd : 0 < d) :
    ((rawNumerators M a (d*q) c).filter (fun p => d ∣ p)).card =
      (rawNumerators M a q c).card := by
  classical
  rw [BD_divisible_raw_image M a q c d hd]
  exact Finset.card_image_of_injective _ (fun x y h => Nat.mul_left_cancel hd h)

#print axioms BD_residue_hit_iff
#print axioms BD_rawNumerator_residue_count
#print axioms BD_rescale_member
#print axioms BD_divisible_raw_count

end
end BugeaudDurand.ResidueCount
