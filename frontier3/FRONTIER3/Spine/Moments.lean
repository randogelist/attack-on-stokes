import FRONTIER3.Spine.Cubic

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! E02. Finite rational moments and their two channels. -/

def Hn (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, (1 : ℚ) / ((i : ℚ) + 1)
def h (m : ℕ) : ℚ := 2 * (Hn (m^2) - Hn m)

def R (m : ℕ) : ℚ :=
  (⌊∑ j ∈ Finset.Icc 2 m, (2 * (j : ℚ) - 1) / h j⌋₊ : ℕ)

def M (X : ℕ → ℚ) (k c : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 2 (2^k : ℕ),
    (X m - X (m-1)) * h m ^ (k+1) / ((k.factorial : ℚ) * (m : ℚ) ^ (2*c))

def Hstar (d : ℕ → ℤ) (m : ℕ) : ℚ := T d m + e m - R m

theorem M_add (X Y : ℕ → ℚ) (k c : ℕ) :
    M (fun m => X m + Y m) k c = M X k c + M Y k c := by
  unfold M
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem M_sub (X Y : ℕ → ℚ) (k c : ℕ) :
    M (fun m => X m - Y m) k c = M X k c - M Y k c := by
  unfold M
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem M_neg (X : ℕ → ℚ) (k c : ℕ) :
    M (fun m => -X m) k c = -M X k c := by
  unfold M
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  ring

theorem channels (d : ℕ → ℤ) (hd : LocalLaw d) (k c : ℕ) :
    M (fun m => E d m - R m) k c = M (Hstar d) k c + M (D d) k c ∧
    M (fun m => L d m - R m) k c = M (Hstar d) k c - M (D d) k c := by
  have he : (fun m => E d m - R m) = (fun m => Hstar d m + D d m) := by
    funext m
    rw [(reconstruct d hd m).1, Hstar]
    ring
  have hl : (fun m => L d m - R m) = (fun m => Hstar d m - D d m) := by
    funext m
    rw [(reconstruct d hd m).2, Hstar]
    ring
  rw [he, hl]
  exact ⟨M_add (Hstar d) (D d) k c, M_sub (Hstar d) (D d) k c⟩

theorem pair_energy (d : ℕ → ℤ) (hd : LocalLaw d) (k c : ℕ) :
    M (fun m => E d m - R m) k c ^ 2 + M (fun m => L d m - R m) k c ^ 2 =
      2 * ((M (Hstar d) k c)^2 + (M (D d) k c)^2) := by
  rw [(channels d hd k c).1, (channels d hd k c).2]
  ring

end FRONTIER3
end
