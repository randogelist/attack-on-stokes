import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Primitive
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Split

/-!
Projecting the density of the same words onto the coarser modulus
commutes with reduction of the offsets. No uniformity hypothesis is
used for the three blocks.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset CollatzUniformPrefixBound CollatzDeltaOne.Positive.Single.Steering
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def wordResidue (q x : ℕ) : Fin (3^q) :=
  ⟨x % 3^q, Nat.mod_lt _ (by positivity)⟩

private theorem residue_reduce {r t : ℕ} (ht : r ≤ t) (x : ℕ) :
    cutMap r t ht (wordResidue (remaining r t) x) = wordResidue (remaining r r) x := by
  apply Fin.ext
  rw [cutMap_val]
  exact Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (Nat.sub_le_sub_right ht (805*r/1000)))

private theorem fiber_atom {m l : ℕ} (f : Fin m → Fin l) (x : Fin m) (t : Fin l) (w : ℝ) :
    (∑ y ∈ univ.filter (fun y => f y = t), if x = y then w else 0) =
      if f x = t then w else 0 := by
  rw [sum_filter, sum_eq_single x]
  · simp
  · intro y _ h
    simp [Ne.symm h]
  · simp

theorem raw_average {r t n h k d : ℕ} (ht : r ≤ t) (hk : n+h < k)
    (mass : Word n → Word h → ℝ) (p : Fin k → Word d → ℝ) (z : Fin (3^(remaining r t))) :
    subgroupMean (cutSubgroup r t ht) (rawDensity (by positivity) hk mass p) z =
      rawDensity (by positivity) hk mass p (cutMap r t ht z) := by
  let code (u : Word n) (v : Word h) (w : Word d) :=
    2^d * jointCode u v + 3^(wt u + wt v) * offset w
  let weight (u : Word n) (v : Word h) (w : Word d) :=
    mass u v * p (countKey hk u v) w
  let law (q : ℕ) (y : Fin (3^q)) :=
    ∑ u, ∑ v, ∑ w, if wordResidue q (code u v w) = y then weight u v w else 0
  change subgroupMean (cutSubgroup r t ht)
    (fun y => ((3^(remaining r t) : ℕ) : ℝ) * law (remaining r t) y) z =
      ((3^(remaining r r) : ℕ) : ℝ) * law (remaining r r) (cutMap r t ht z)
  rw [cut_average r t ht (law (remaining r t)) z]
  refine congrArg (fun x : ℝ => ((3^(remaining r r) : ℕ) : ℝ) * x) ?_
  unfold law
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [fiber_atom, residue_reduce]

theorem raw_mask {r t n h k d : ℕ} (ht : r ≤ t) (hk : n+h < k)
    (mass : Word n → Word h → ℝ) (p : Fin k → Word d → ℝ) (z : Fin (3^(remaining r t))) :
    mask (cutSubgroup r t ht) (rawDensity (by positivity) hk mass p) z =
      rawDensity (by positivity) hk mass p z -
        rawDensity (by positivity) hk mass p (cutMap r t ht z) := by
  rw [mask, raw_average]

/-- The conditional transform as a polynomial evaluated at the frequency
remaining after the count has consumed b powers of three. -/
theorem suffix_primitive {m k d : ℕ} [NeZero m] (hm : 0 < m)
    (p : Fin k → Word d → ℝ) (b : Fin k) (χ : AddChar (Fin m) ℂ) :
    spectrum (suffixLaw hm p b) χ =
      ∑ w, (p b w : ℂ) * ((χ 1)^(3^b.val : ℕ))^(offset w) := by
  rw [suffix_spectrum]
  refine sum_congr rfl fun w _ => ?_
  rw [character_at hm χ, pow_mul]

theorem order_after_count {ζ : ℂ} {j b : ℕ} (ho : orderOf ζ = 3^j) (hb : b ≤ j) :
    orderOf (ζ^(3^b : ℕ)) = 3^(j-b) := by
  have hd : 3^b ∣ orderOf ζ := by rw [ho]; exact pow_dvd_pow 3 hb
  have he : (3:ℕ)^j = 3^(j-b) * 3^b := by rw [← pow_add,Nat.sub_add_cancel hb]
  rw [orderOf_pow_of_dvd (by positivity : (3:ℕ)^b ≠ 0) hd, ho, he,
    Nat.mul_div_cancel _ (by positivity : 0 < (3:ℕ)^b)]

#print axioms raw_average
#print axioms raw_mask
#print axioms suffix_primitive
#print axioms order_after_count
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
