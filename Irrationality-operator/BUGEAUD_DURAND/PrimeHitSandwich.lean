import BUGEAUD_DURAND.PrimeFrozenTrace
import BUGEAUD_DURAND.ShellMobius
import BUGEAUD_DURAND.ArithmeticReduction

/-! Prime-only literal reduced hits and the frozen-window sandwich.
For lower counts exclude the two extreme anchor neighborhoods to
remove numerator endpoints; upper counts need no such exclusion. -/
namespace BugeaudDurand.PrimeHitSandwich

open BugeaudDurand.Prefix BugeaudDurand.ArithmeticReduction
open BugeaudDurand.ResidueCount BugeaudDurand.ShellMobius
open BugeaudDurand.PrimeSpectrum BugeaudDurand.PrimeFrozenTrace
open BugeaudDurand.FourierWindow

noncomputable section

def primeHitPairs {m : ℕ} (Q c : ℕ) (a : Word m) : Finset (ℕ × ℕ) := by
  classical
  exact (hitPairs Q c a).filter (fun qp => qp.1.Prime)

def primeHitMultiplicity {m : ℕ} (Q c : ℕ) (a : Word m) : ℕ :=
  (primeHitPairs Q c a).card

def primeHitDenominators {m : ℕ} (Q c : ℕ) (a : Word m) : Finset ℕ :=
  (primeHitPairs Q c a).image Prod.fst

theorem BD_primeHit_card_eq_denominators {m Q c : ℕ} (a : Word m)
    (hQ : 0 < Q) (hsep : 8*c*Q^2 < 3^m) :
    (primeHitDenominators Q c a).card = primeHitMultiplicity Q c a := by
  classical
  unfold primeHitDenominators primeHitMultiplicity
  apply Finset.card_image_of_injOn
  intro x hx y hy _
  exact BD_hit_pair_unique a hQ hsep
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1

/-- At every separated raw scale, a genuine reduced prime hit is
counted by the larger frozen residue window. -/
theorem BD_primeHit_upper_subset {m Q : ℕ} (a : Word m)
    (hs : 2*2*(2*Q) < 3^m) :
    primeHitDenominators Q 2 a ⊆
      frozenPrimeHits (3^m) Q (4*Q) (ternaryNumerator a) := by
  classical
  intro p hp
  obtain ⟨qp,hqp,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hraw,hprime⟩ := Finset.mem_filter.mp hqp
  obtain ⟨hlo,hhi,hnum,hcop,hres⟩ := BD_hit_data hraw
  have hs' : 2*2*qp.1 < 3^m :=
    (Nat.mul_le_mul_left _ hhi.le).trans_lt hs
  have hnum' : qp.2 ∈ rawNumerators (3^m) (ternaryNumerator a) qp.1 2 := by
    apply BD_rawNumerator_mem.mpr
    refine ⟨hnum,?_⟩
    push_cast
    exact hres
  have hr := (BD_residue_hit_iff (3^m) (ternaryNumerator a) qp.1 2 qp.2
    (by positivity) (BD_numerator_le_power a) hs').mp hnum'
  have hcap : 2*qp.1 ≤ 4*Q := by omega
  unfold frozenPrimeHits
  apply Finset.mem_filter.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo,hhi⟩,hprime⟩
  · unfold residueWindow
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rcases hr with h | h
    · left
      simpa using h.2.trans hcap
    · right
      simpa using h.2.trans hcap

/-- A raw numerator in the interior at a prime denominator is
automatically reduced. The anchor stays more than two units away
from either endpoint, so neither numerator endpoint can occur. -/
theorem BD_prime_interior_raw {M a p b : ℕ} (hp : p.Prime)
    (ha0 : 2 < a) (ha1 : a+2 < M)
    (hb : b ∈ rawNumerators M a p 2) :
    Nat.Coprime b p := by
  obtain ⟨hle,hres⟩ := BD_rawNumerator_mem.mp hb
  have hpZ : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ha0Z : (2:ℤ) < a := by exact_mod_cast ha0
  have ha1Z : (a:ℤ)+2 < M := by exact_mod_cast ha1
  have hb0 : b ≠ 0 := by
    intro he
    subst b
    have hh := (abs_le.mp hres).2
    push_cast at hh
    have hm := mul_lt_mul_of_pos_left ha0Z hpZ
    linarith only [hh,hm]
  have hbp : b < p := by
    by_contra hn
    have he : b=p := by omega
    subst b
    have hh := (abs_le.mp hres).1
    push_cast at hh
    have hm := mul_lt_mul_of_pos_left ha1Z hpZ
    nlinarith only [hh,hm]
  exact (Nat.coprime_of_lt_prime hb0 hbp hp).symm

/-- The conservative frozen window yields an actual reduced prime
hit for each prime denominator on every interior anchor. -/
theorem BD_primeHit_lower_subset {m Q : ℕ} (a : Word m)
    (hs : 2*2*(2*Q) < 3^m)
    (ha0 : 2 < ternaryNumerator a) (ha1 : ternaryNumerator a+2 < 3^m) :
    frozenPrimeHits (3^m) Q (2*Q) (ternaryNumerator a) ⊆
      primeHitDenominators Q 2 a := by
  classical
  intro p hp
  obtain ⟨hpS,hpW⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI,hprime⟩ := Finset.mem_filter.mp hpS
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hpI
  have hs' : 2*2*p < 3^m := (Nat.mul_le_mul_left _ hhi.le).trans_lt hs
  have hcap : 2*Q ≤ 2*p := Nat.mul_le_mul_left _ hlo
  have hr : p*ternaryNumerator a%3^m ≤ 2*Q ∨
      3^m-p*ternaryNumerator a%3^m ≤ 2*Q := by
    unfold residueWindow at hpW
    have hh := (Finset.mem_filter.mp hpW).2
    simpa using hh
  have hb : ∃ b ∈ rawNumerators (3^m) (ternaryNumerator a) p 2, True := by
    rcases hr with h | h
    · refine ⟨p*ternaryNumerator a/3^m,?_,trivial⟩
      exact (BD_residue_hit_iff _ _ _ _ _ (by positivity)
        (BD_numerator_le_power a) hs').mpr (Or.inl ⟨rfl,h.trans hcap⟩)
    · refine ⟨p*ternaryNumerator a/3^m+1,?_,trivial⟩
      exact (BD_residue_hit_iff _ _ _ _ _ (by positivity)
        (BD_numerator_le_power a) hs').mpr (Or.inr ⟨rfl,h.trans hcap⟩)
  obtain ⟨b,hb,_⟩ := hb
  have hcop := BD_prime_interior_raw hprime ha0 ha1 hb
  obtain ⟨hle,hres⟩ := BD_rawNumerator_mem.mp hb
  apply Finset.mem_image.mpr
  refine ⟨(p,b),?_,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_,hprime⟩
  unfold hitPairs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hlo,hhi⟩,
    Finset.mem_range.mpr (by omega)⟩,hle,hcop,?_⟩
  push_cast at hres
  exact hres

/-- Exact cardinal sandwich on interior fine anchors. Each bound is a
native arithmetic incidence count, not a prime distribution theorem. -/
theorem BD_primeHit_sandwich {m Q : ℕ} (a : Word m)
    (hQ : 0 < Q) (hs : 2*2*(2*Q) < 3^m) (hsep : 8*2*Q^2 < 3^m)
    (ha0 : 2 < ternaryNumerator a) (ha1 : ternaryNumerator a+2 < 3^m) :
    (frozenPrimeHits (3^m) Q (2*Q) (ternaryNumerator a)).card ≤
        primeHitMultiplicity Q 2 a ∧
      primeHitMultiplicity Q 2 a ≤
        (frozenPrimeHits (3^m) Q (4*Q) (ternaryNumerator a)).card := by
  rw [← BD_primeHit_card_eq_denominators a hQ hsep]
  exact ⟨Finset.card_le_card (BD_primeHit_lower_subset a hs ha0 ha1),
    Finset.card_le_card (BD_primeHit_upper_subset a hs)⟩

#print axioms BD_primeHit_card_eq_denominators
#print axioms BD_primeHit_upper_subset
#print axioms BD_prime_interior_raw
#print axioms BD_primeHit_lower_subset
#print axioms BD_primeHit_sandwich

end
end BugeaudDurand.PrimeHitSandwich
