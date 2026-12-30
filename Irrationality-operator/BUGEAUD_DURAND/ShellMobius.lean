import BUGEAUD_DURAND.MobiusWindows
import BUGEAUD_DURAND.CoarsePacking

/-! Exact shell assembly of the finite numerator and divisor models.
No asymptotic estimate is used in the reindexing. -/
namespace BugeaudDurand.ShellMobius

open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.Prefix BugeaudDurand.ResidueCount BugeaudDurand.MobiusWindows
open BugeaudDurand.UpperShell BugeaudDurand.Cover BugeaudDurand.Grid
open BugeaudDurand.Boundary

noncomputable section

theorem BD_numerator_le_power {m : ℕ} (a : Word m) :
    ternaryNumerator a ≤ 3^m := by
  have h : cylinderAnchor a ≤ 1 := by
    rw [← BD_zeroExtended_value a]
    exact Real.ofDigits_le_one _
  unfold cylinderAnchor at h
  have he := (div_le_iff₀ (by positivity : (0:ℝ)<(3:ℝ)^m)).mp h
  rw [one_mul] at he
  exact_mod_cast he

/-- Literal finite hit set, reindexed by denominator. -/
theorem BD_hit_shell_numerators {m Q c : ℕ} (a : Word m) :
    hitMultiplicity Q c a =
      ∑ q ∈ Finset.Ico Q (2*Q),
        (reducedNumerators (3^m) (ternaryNumerator a) q c).card := by
  classical
  let P (q p : ℕ) : Prop := p ≤ q ∧ Nat.Coprime p q ∧
    |(q:ℤ)*(ternaryNumerator a:ℤ)-(3:ℤ)^m*(p:ℤ)| ≤ (c:ℤ)*(q:ℤ)
  have he (q : ℕ) (hq : q ∈ Finset.Ico Q (2*Q)) :
      ((Finset.range (2*Q+1)).filter (P q)) =
        reducedNumerators (3^m) (ternaryNumerator a) q c := by
    ext p
    have hq' := (Finset.mem_Ico.mp hq).2
    rw [Finset.mem_filter, Finset.mem_range]
    unfold reducedNumerators
    rw [Finset.mem_filter, BD_rawNumerator_mem]
    have hcast : ((3^m:ℕ):ℤ) = (3:ℤ)^m := by push_cast <;> rfl
    rw [hcast]
    unfold P
    omega
  unfold hitMultiplicity hitPairs
  change (((Finset.Ico Q (2*Q)).product (Finset.range (2*Q+1))).filter
    (fun qp => P qp.1 qp.2)).card = _
  calc
    _ = ∑ qp ∈ (Finset.Ico Q (2*Q)).product (Finset.range (2*Q+1)),
        if P qp.1 qp.2 then (1:ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = ∑ q ∈ Finset.Ico Q (2*Q),
        ∑ p ∈ Finset.range (2*Q+1), if P q p then (1:ℕ) else 0 := by
      exact Finset.sum_product (s := Finset.Ico Q (2*Q))
        (t := Finset.range (2*Q+1)) (f := fun qp : ℕ × ℕ =>
          if P qp.1 qp.2 then (1:ℕ) else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter]
      simp [he q hq]

/-- At every shell, exact coprime counts are expressed by the divisor
and modular window operator as soon as the windows are separated. -/
theorem BD_hit_shell_modular {m Q c : ℕ} (a : Word m)
    (hQ : 0 < Q) (hs : 2*c*(2*Q) < 3^m) :
    (hitMultiplicity Q c a : ℤ) =
      ∑ q ∈ Finset.Ico Q (2*Q), ∑ d ∈ q.divisors,
        ArithmeticFunction.moebius d *
          ((if (q/d)*ternaryNumerator a%3^m ≤ c*(q/d) then (1:ℤ) else 0) +
           (if 3^m-(q/d)*ternaryNumerator a%3^m ≤ c*(q/d) then (1:ℤ) else 0)) := by
  classical
  rw [BD_hit_shell_numerators a]
  push_cast
  apply Finset.sum_congr rfl
  intro q hq
  have hqdata := Finset.mem_Ico.mp hq
  have hqpos := hQ.trans_le hqdata.1
  have hs' : 2*c*q < 3^m :=
    (Nat.mul_le_mul_left _ hqdata.2.le).trans_lt hs
  exact BD_reducedNumerator_modular (3^m) (ternaryNumerator a) q c hqpos
    (by positivity) (BD_numerator_le_power a) hs'

/-- The actual denominator-shell endpoint on the analytical cover,
with the arithmetic effect still exactly represented by residue counts. -/
theorem BD_totalHits_modular (t : ℝ) (j : ℕ)
    (hs : 2*2*(2*shellQ j) < 3^shellDepth t j) :
    (totalHits t j : ℤ) =
      ∑ a : Word (shellDepth t j),
        ∑ q ∈ Finset.Ico (shellQ j) (2*shellQ j), ∑ d ∈ q.divisors,
          ArithmeticFunction.moebius d *
            ((if (q/d)*ternaryNumerator a%3^shellDepth t j ≤ 2*(q/d) then (1:ℤ) else 0) +
             (if 3^shellDepth t j-(q/d)*ternaryNumerator a%3^shellDepth t j ≤ 2*(q/d)
              then (1:ℤ) else 0)) := by
  classical
  unfold totalHits
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  exact BD_hit_shell_modular a (BD_shellQ_pos j) hs

#print axioms BD_numerator_le_power
#print axioms BD_hit_shell_numerators
#print axioms BD_hit_shell_modular
#print axioms BD_totalHits_modular

end
end BugeaudDurand.ShellMobius
