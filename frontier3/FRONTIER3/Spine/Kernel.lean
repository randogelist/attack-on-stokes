import FRONTIER3.Spine.Moments

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! E03. One rational sequence. The cutoff in each row of K is 2^k.
The denominator of the pole adjustment is worked out before the finite sums. -/

def U (d : ℕ → ℤ) (m : ℕ) : ℚ := T d m + e m

def K (k : ℕ) (x : ℚ) : ℚ :=
  if k = 0 then 1 else if k = 1 then 1 + 5*x else
    ∑ j ∈ Finset.Icc 2 k, (-1 : ℚ)^(k-j) * (Nat.choose (k-2) (j-2) : ℚ) *
      (5*x)^j / (j.factorial : ℚ)

def pole (k : ℕ) : ℚ :=
  if k = 0 then 1/2 else if k = 1 then 7/4 else (25/8) * (3/2 : ℚ)^(k-2)

def coeff (X : ℕ → ℚ) (a : ℚ) (k : ℕ) : ℚ :=
  (∑ m ∈ Finset.Icc 2 (2^k : ℕ),
      (X m - X (m-1)) * h m * K k (h m) / (m : ℚ)^6) - a * pole k

theorem coeff_add (X Y : ℕ → ℚ) (a b : ℚ) (k : ℕ) :
    coeff (fun m => X m + Y m) (a+b) k = coeff X a k + coeff Y b k := by
  let raw (Z : ℕ → ℚ) : ℚ := ∑ m ∈ Finset.Icc 2 (2^k : ℕ),
    (Z m - Z (m-1)) * h m * K k (h m) / (m : ℚ)^6
  have hadd : raw (fun m => X m + Y m) = raw X + raw Y := by
    unfold raw
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  change raw (fun m => X m + Y m) - (a+b)*pole k =
    raw X - a*pole k + (raw Y - b*pole k)
  rw [hadd]
  ring

theorem twice_diagonal (d : ℕ → ℤ) (hd : LocalLaw d) (k : ℕ) :
    coeff (E d) 1 k + coeff (L d) 1 k = 2 * coeff (U d) 1 k := by
  have he : (fun m => E d m + L d m) = (fun m => U d m + U d m) := by
    funext m
    rw [(reconstruct d hd m).1, (reconstruct d hd m).2, U]
    ring
  rw [← coeff_add, he, coeff_add, two_mul]

def energy (a : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, (a k)^2
def score : ℕ → ℚ := energy (coeff (U cubic) 1)

end FRONTIER3
end
