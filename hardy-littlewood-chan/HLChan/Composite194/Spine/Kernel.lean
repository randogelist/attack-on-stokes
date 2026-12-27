import HLChan.Spine.ChanDischarge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
The integral local kernels of (119) and (175). The two identities in
(176) are proved first over the integers and then over the rationals.
The residue representative c can be arbitrary for reconstruction.
-/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Composite194

/-- Weight of a congruence at one prime. -/
def kernelHit (p m c : ℕ) : ℤ :=
  if Nat.ModEq p m c then ((p - 1 : ℕ) : ℤ) else 0

/-- Equation (175), including the correction at nonunits. -/
def kernelJ (f m c : ℕ) : ℤ :=
  ∏ p ∈ f.primeFactors, (kernelHit p m c - 1)

/-- Equation (119), with subtraction of the local unit indicator. -/
def kernelK (f m c : ℕ) : ℤ :=
  ∏ p ∈ f.primeFactors, (kernelHit p m c - (if p ∣ m then 0 else 1))

@[simp] theorem kernelJ_one (m c : ℕ) : kernelJ 1 m c = 1 := by
  simp [kernelJ]

@[simp] theorem kernelK_one (m c : ℕ) : kernelK 1 m c = 1 := by
  simp [kernelK]

theorem kernelJ_prime {p : ℕ} (hp : p.Prime) (m c : ℕ) :
    kernelJ p m c = kernelHit p m c - 1 := by
  rw [kernelJ, hp.primeFactors, Finset.prod_singleton]

theorem kernelK_prime {p : ℕ} (hp : p.Prime) (m c : ℕ) :
    kernelK p m c = kernelHit p m c - (if p ∣ m then 0 else 1) := by
  rw [kernelK, hp.primeFactors, Finset.prod_singleton]

theorem kernelK_eq_kernelJ_of_coprime {f m : ℕ} (hm : Nat.Coprime m f) (c : ℕ) :
    kernelK f m c = kernelJ f m c := by
  unfold kernelK kernelJ
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hn : ¬ p ∣ m := fun hd =>
    Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt hd
      (Nat.dvd_of_mem_primeFactors hp) hm
  rw [if_neg hn]

theorem kernelK_zero_of_not_coprime {f m c : ℕ} (hf : f ≠ 0)
    (hc : Nat.Coprime c f) (hm : ¬ Nat.Coprime m f) :
    kernelK f m c = 0 := by
  obtain ⟨p, hp, hpm, hpf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hm
  have hmiss : ¬ Nat.ModEq p m c := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((h.dvd_iff (dvd_refl p)).mp hpm) hpf hc
  unfold kernelK
  apply Finset.prod_eq_zero (hp.mem_primeFactors hpf hf)
  rw [kernelHit, if_neg hmiss, if_pos hpm, sub_zero]

/-- On unit classes, removing nonunit anchors from J recovers K. -/
theorem kernelK_eq_unit_indicator {f c : ℕ} (hf : f ≠ 0)
    (hc : Nat.Coprime c f) (m : ℕ) :
    kernelK f m c = if Nat.Coprime m f then kernelJ f m c else 0 := by
  by_cases hm : Nat.Coprime m f
  · rw [if_pos hm, kernelK_eq_kernelJ_of_coprime hm]
  · rw [if_neg hm, kernelK_zero_of_not_coprime hf hc hm]

/-- A squarefree divisor corresponds to its set of prime factors. -/
theorem sum_divisors_eq_prime_powerset {v : ℕ} (hv : Squarefree v) (g : ℕ → ℤ) :
    (∑ f ∈ v.divisors, g f) =
      ∑ S ∈ v.primeFactors.powerset, g (∏ p ∈ S, p) := by
  refine Finset.sum_bij' (fun f _ => f.primeFactors) (fun S _ => ∏ p ∈ S, p)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hf) hv.ne_zero)
  · intro S hS
    refine Nat.mem_divisors.mpr ⟨?_, hv.ne_zero⟩
    refine ⟨∏ p ∈ v.primeFactors \ S, p, ?_⟩
    rw [mul_comm, Finset.prod_sdiff (Finset.mem_powerset.mp hS),
      Nat.prod_primeFactors_of_squarefree hv]
  · intro f hf
    exact Nat.prod_primeFactors_of_squarefree
      (hv.squarefree_of_dvd (Nat.dvd_of_mem_divisors hf))
  · intro S hS
    exact Nat.primeFactors_prod fun _ hp =>
      Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hS) hp)
  · intro f hf
    exact congrArg g (Nat.prod_primeFactors_of_squarefree
      (hv.squarefree_of_dvd (Nat.dvd_of_mem_divisors hf))).symm

/-- Expanding the sum over all subsets of the support cancels each local minus one. -/
theorem kernelJ_powerset (v m c : ℕ) :
    (∑ S ∈ v.primeFactors.powerset, kernelJ (∏ p ∈ S, p) m c) =
      ∏ p ∈ v.primeFactors, kernelHit p m c := by
  calc
    _ = ∑ S ∈ v.primeFactors.powerset, ∏ p ∈ S, (kernelHit p m c - 1) := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      have hpr : ∀ p ∈ S, Nat.Prime p := fun _ hp =>
        Nat.prime_of_mem_primeFactors ((Finset.mem_powerset.mp hS) hp)
      rw [kernelJ, Nat.primeFactors_prod hpr]
    _ = ∏ p ∈ v.primeFactors, (1 + (kernelHit p m c - 1)) :=
      (Finset.prod_one_add (f := fun p => kernelHit p m c - 1) v.primeFactors).symm
    _ = _ := by
      refine Finset.prod_congr rfl ?_
      intro p _
      rw [add_comm, sub_add_cancel]

private theorem modEq_support_iff (S : Finset ℕ) (m c : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    (∀ p ∈ S, Nat.ModEq p m c) ↔ Nat.ModEq (∏ p ∈ S, p) m c := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | insert p S hn ih =>
      have hpp := hp p (Finset.mem_insert_self _ _)
      have hs : ∀ r ∈ S, Nat.Prime r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime p (∏ r ∈ S, r) := by
        refine (Nat.coprime_prod_right_iff (t := S) (s := fun r : ℕ => r) (x := p)).mpr ?_
        intro r hr
        exact (Nat.coprime_primes hpp (hs r hr)).mpr (fun he => hn (he.symm ▸ hr))
      rw [Finset.prod_insert hn, ← Nat.modEq_and_modEq_iff_modEq_mul hcop,
        ← ih hs, Finset.forall_mem_insert]

theorem kernelHit_product (S : Finset ℕ) (m c : ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, kernelHit p m c) =
      if Nat.ModEq (∏ p ∈ S, p) m c then ∏ p ∈ S, ((p - 1 : ℕ) : ℤ) else 0 := by
  unfold kernelHit
  rw [Finset.prod_ite_zero]
  have hs := modEq_support_iff S m c hp
  by_cases h : Nat.ModEq (∏ p ∈ S, p) m c
  · rw [if_pos (hs.mpr h), if_pos h]
  · rw [if_neg (mt hs.mp h), if_neg h]

/-- Integer reconstruction in (176), valid also at nonunit anchors. -/
theorem kernelJ_sum_divisors {v : ℕ} (hv : Squarefree v) (m c : ℕ) :
    (∑ f ∈ v.divisors, kernelJ f m c) =
      if Nat.ModEq v m c then (v.totient : ℤ) else 0 := by
  have hφ : v.totient = ∏ p ∈ v.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hv,
      Nat.div_self (Nat.pos_of_ne_zero hv.ne_zero), one_mul]
  rw [sum_divisors_eq_prime_powerset hv (fun f => kernelJ f m c), kernelJ_powerset,
    kernelHit_product v.primeFactors m c (fun _ hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hv, hφ, Nat.cast_prod]

theorem kernelJ_reconstruction {v : ℕ} (hv : Squarefree v) (m c : ℕ) :
    (∑ f ∈ v.divisors, (kernelJ f m c : ℚ) / (v.totient : ℚ)) =
      if Nat.ModEq v m c then (1 : ℚ) else 0 := by
  have hn : (v.totient : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv.ne_zero)).ne'
  rw [← Finset.sum_div, ← Int.cast_sum, kernelJ_sum_divisors hv]
  by_cases h : Nat.ModEq v m c
  · rw [if_pos h, if_pos h, Int.cast_natCast, div_self hn]
  · simp [h]

private theorem sum_congruence_weight {d : ℕ} (hd : 0 < d) (j c : ℕ) (w : ℤ) :
    (∑ m ∈ Finset.range (d * j), if Nat.ModEq d m c then w else 0) = w * (j : ℤ) := by
  have hbase : (∑ m ∈ Finset.range d, if Nat.ModEq d m c then w else 0) = w := by
    rw [Finset.sum_eq_single_of_mem (c % d) (Finset.mem_range.mpr (Nat.mod_lt c hd))]
    · exact if_pos (show Nat.ModEq d (c % d) c by simp [Nat.ModEq])
    · intro m hm hne
      apply if_neg
      intro h
      change m % d = c % d at h
      exact hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hm)).symm.trans h)
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [Nat.modulus_mul_add_modEq_iff, hbase, Nat.cast_succ, mul_add, mul_one]

private theorem sum_kernelHit_product {f : ℕ} (hf : Squarefree f) (c : ℕ)
    {S : Finset ℕ} (hs : S ⊆ f.primeFactors) :
    (∑ m ∈ Finset.range f, ∏ p ∈ S, kernelHit p m c) =
      (∏ p ∈ S, ((p - 1 : ℕ) : ℤ)) * ∏ p ∈ f.primeFactors \ S, (p : ℤ) := by
  have hpr : ∀ p ∈ S, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors (hs hp)
  have hd : 0 < ∏ p ∈ S, p := Finset.prod_pos fun _ hp => (hpr _ hp).pos
  have hfac : f = (∏ p ∈ S, p) * ∏ p ∈ f.primeFactors \ S, p := by
    rw [mul_comm, Finset.prod_sdiff hs, Nat.prod_primeFactors_of_squarefree hf]
  calc
    _ = ∑ m ∈ Finset.range ((∏ p ∈ S, p) * ∏ p ∈ f.primeFactors \ S, p),
        if Nat.ModEq (∏ p ∈ S, p) m c then ∏ p ∈ S, ((p - 1 : ℕ) : ℤ) else 0 := by
      refine Finset.sum_congr (congrArg Finset.range hfac) ?_
      intro m _
      exact kernelHit_product S m c hpr
    _ = _ := by rw [sum_congruence_weight hd, Nat.cast_prod]

/-- The period sum of J in (176). This uses the full set of residues, not just units. -/
theorem kernelJ_sum_range {f : ℕ} (hf : Squarefree f) (c : ℕ) :
    (∑ m ∈ Finset.range f, kernelJ f m c) = ArithmeticFunction.moebius f := by
  calc
    _ = ∑ m ∈ Finset.range f, ∑ S ∈ f.primeFactors.powerset,
        (∏ p ∈ S, kernelHit p m c) * ∏ _p ∈ f.primeFactors \ S, (-1 : ℤ) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      unfold kernelJ
      simp only [sub_eq_add_neg]
      exact Finset.prod_add (fun p => kernelHit p m c) (fun _ => (-1 : ℤ)) f.primeFactors
    _ = ∑ S ∈ f.primeFactors.powerset,
        (∏ p ∈ S, ((p - 1 : ℕ) : ℤ)) * ∏ p ∈ f.primeFactors \ S, (-(p : ℤ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [← Finset.sum_mul, sum_kernelHit_product hf c (Finset.mem_powerset.mp hS),
        mul_assoc, ← Finset.prod_mul_distrib]
      simp only [mul_neg, mul_one]
    _ = ∏ p ∈ f.primeFactors, (((p - 1 : ℕ) : ℤ) + -(p : ℤ)) :=
      (Finset.prod_add (fun p => ((p - 1 : ℕ) : ℤ)) (fun p => -(p : ℤ)) f.primeFactors).symm
    _ = ∏ _p ∈ f.primeFactors, (-1 : ℤ) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hp0 := Nat.pos_of_mem_primeFactors hp
      omega
    _ = _ := by
      have hc : f.primeFactors.card = f.primeFactorsList.length :=
        List.toFinset_card_of_nodup hf.nodup_primeFactorsList
      rw [Finset.prod_const, ArithmeticFunction.moebius_apply_of_squarefree hf,
        ArithmeticFunction.cardFactors_apply, hc]

theorem kernelJ_mean {f : ℕ} (hf : Squarefree f) (c : ℕ) :
    (∑ m ∈ Finset.range f, (kernelJ f m c : ℚ)) / (f : ℚ) =
      (ArithmeticFunction.moebius f : ℚ) / (f : ℚ) := by
  rw [← Int.cast_sum, kernelJ_sum_range hf]

end MasterPackage.HardyLittlewood.Composite194
