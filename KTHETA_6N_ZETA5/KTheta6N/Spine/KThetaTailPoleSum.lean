import KTheta6N.Spine.KThetaTailSingleton

/-!
# Grouping the concrete tail poles

Candidate only: no local Lean compilation or axiom audit. This constructs a
reflection involution on the exact retained pole set, pairs the two cases
proved by `Phase9Tail` and `TailSingleton`, and attempts to establish the
integrality of the full finite pole sum. The polynomial quotient moments and
the full tail coefficient theorem remain separate.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.TailPoleSum
noncomputable section

/-- Reflect a retained index when its complementary index is also retained;
fix unpaired indices. -/
def partner (n p a : ℕ) : ℕ :=
  if p-a ∈ Family.poles n then p-a else a

theorem partner_mem (n p a : ℕ) (ha : a ∈ Family.poles n) :
    partner n p a ∈ Family.poles n := by
  unfold partner
  split_ifs with h
  · exact h
  · exact ha

theorem partner_involutive (n p a : ℕ) (hp : 12*n < p)
    (ha : a ∈ Family.poles n) : partner n p (partner n p a) = a := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hap : a ≤ p := by omega
  unfold partner
  by_cases h : p-a ∈ Family.poles n
  · rw [if_pos h]
    have hsub : p-(p-a)=a := by omega
    rw [hsub, if_pos ha]
  · rw [if_neg h, if_neg h]

/-- Reindexing by the explicitly defined involution preserves any finite sum. -/
theorem sum_partner (n p : ℕ) (hp : 12*n < p) (f : ℕ → ℚ[X]) :
    (∑ a ∈ Family.poles n, f (partner n p a)) =
      ∑ a ∈ Family.poles n, f a := by
  classical
  apply Finset.sum_bij (fun a _ => partner n p a)
  · intro a ha
    exact partner_mem n p a ha
  · intro a ha b hb hab
    have h := congrArg (partner n p) hab
    simpa only [partner_involutive n p a hp ha,
      partner_involutive n p b hp hb] using h
  · intro b hb
    exact ⟨partner n p b, partner_mem n p b hb,
      partner_involutive n p b hp hb⟩
  · intro a ha
    rfl

/-- The actual affine contribution at a retained pole. -/
def poleTerm (n a k : ℕ) : ℚ[X] :=
  C (Family.residue n a * Family.node a ^ k) * Apery.poleValue a

/-- Every retained pole and its partner have an integral sum. -/
theorem poleTerm_add_partner (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) (ha : a ∈ Family.poles n) :
    Apery.GV p (poleTerm n a k + poleTerm n (partner n p a) k) 0 := by
  classical
  have ha' := Finset.mem_Icc.mp ha
  have hap : a < p := by omega
  by_cases hpair : p-a ∈ Family.poles n
  · have hb := Finset.mem_Icc.mp hpair
    have hab : a + (p-a) = p := by omega
    have hp2 : 2 < p := by omega
    have hpprime : p.Prime := Fact.out
    have hne : a ≠ p-a := by
      intro heq
      have hd : 2 ∣ p := by
        refine ⟨a, ?_⟩
        omega
      have hd' := hpprime.eq_one_or_self_of_dvd 2 hd
      omega
    have h := Phase9Tail.complementary_moment_pair n p a (p-a) k hn hp
      (by omega) (by omega) ha'.2 hb.2 hab hne
    simpa only [partner, if_pos hpair, poleTerm] using h
  · have h := TailSingleton.moment_integral_of_unpaired n p a k hn hp ha hpair
    simpa only [partner, if_neg hpair, poleTerm] using h.add h

/-- The sum of all exact retained pole contributions has nonnegative
Gauss valuation. This still does not prove the polynomial quotient bound. -/
theorem pole_sum_integral (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 12*n < p) :
    Apery.GV p (∑ a ∈ Family.poles n, poleTerm n a k) 0 := by
  classical
  let F : ℚ[X] := ∑ a ∈ Family.poles n, poleTerm n a k
  have hsum : Apery.GV p
      (∑ a ∈ Family.poles n, (poleTerm n a k +
        poleTerm n (partner n p a) k)) 0 := by
    apply Apery.GV.sum
    intro a ha
    exact poleTerm_add_partner n p a k hn hp ha
  have he : (∑ a ∈ Family.poles n, (poleTerm n a k +
        poleTerm n (partner n p a) k)) = C (2:ℚ) * F := by
    dsimp only [F]
    rw [Finset.sum_add_distrib, sum_partner n p hp (fun x => poleTerm n x k)]
    simp only [map_ofNat]
    ring
  rw [he] at hsum
  have hp2 : 2 < p := by omega
  have htwo : Apery.VG p ((2:ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by omega) hp2
  have h := Apery.GV.C_mul htwo hsum
  have hc : C ((2:ℚ)⁻¹) * (C (2:ℚ) * F) = F := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp
  simpa only [zero_add, hc] using h

end
end KTheta.TailPoleSum
