import MasterPackage.WeilWheelThirtyProjectionV38_uncompiled
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilPrimeWheelBaselineV39

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineSingularSeriesPositivityV33
open LiteralPairGramV35
open WeilWheelThirtyProjectionV38

attribute [local instance] Classical.propDecidable

/-!
# V39: finite prime wheels, actual CRT mass and the singular-series limit

Use the integer start cutoff, not the wheel-six cell cutoff.
For each squarefree finite prime wheel W, the projected means are
W/phi(W) on the allowed classes and zero elsewhere. The exact two-point
local model mass is W * (# admissible pair residues) / phi(W)^2.

The actual residue count is multiplicative by the native ZMod CRT,
with one survivor at 2 and p-2 survivors at every odd prime.
Consequently the model mass is the finite product of the existing
literal twin singular factors, and tends to the literal singular series
when all primes below a growing bound are included.

No assumption about the convergence of actual two-point prime statistics
is used in these finite model calculations. No growing-modulus PNT is
inferred from them. Prepared uncompiled source.
-/

/-- Actual real-valued count of residues with both entries coprime to W. -/
def pairResidueCount (W : ℕ) : ℝ :=
  ∑ r ∈ Finset.range W,
    if Nat.Coprime r W ∧ Nat.Coprime (r+2) W then 1 else 0

def unitPairIndicator {W : ℕ} (z : ZMod W) : ℝ :=
  if IsUnit z ∧ IsUnit (z+2) then 1 else 0

/-- The arithmetic range count is exactly the native ring count. -/
theorem pairResidueCount_eq_zmod (W : ℕ) [NeZero W] :
    pairResidueCount W = ∑ z : ZMod W, unitPairIndicator z := by
  classical
  have he (z : ZMod W) : unitPairIndicator z =
      if Nat.Coprime z.val W ∧ Nat.Coprime (z.val+2) W then 1 else 0 := by
    have h1 : IsUnit z ↔ Nat.Coprime z.val W := by
      simpa only [ZMod.natCast_zmod_val] using
        ZMod.isUnit_iff_coprime z.val W
    have h2 : IsUnit (z+2) ↔ Nat.Coprime (z.val+2) W := by
      simpa [Nat.cast_add, ZMod.natCast_zmod_val] using
        ZMod.isUnit_iff_coprime (z.val+2) W
    simp only [unitPairIndicator, h1, h2]
  simp_rw [he]
  cases W with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    unfold pairResidueCount
    change (∑ r ∈ Finset.range (N+1),
        if Nat.Coprime r (N+1) ∧ Nat.Coprime (r+2) (N+1) then (1 : ℝ) else 0) =
      ∑ z : Fin (N+1),
        if Nat.Coprime z.val (N+1) ∧ Nat.Coprime (z.val+2) (N+1) then (1 : ℝ) else 0
    exact (Fin.sum_univ_eq_sum_range
      (fun r : ℕ => if Nat.Coprime r (N+1) ∧
        Nat.Coprime (r+2) (N+1) then (1 : ℝ) else 0) (N+1)).symm

/-- The CRT preserves the simultaneous unit condition, coordinate by coordinate. -/
theorem unitPairIndicator_crt (m n : ℕ) (h : Nat.Coprime m n)
    (z : ZMod (m*n)) :
    unitPairIndicator z =
      unitPairIndicator ((ZMod.chineseRemainder h) z).1 *
      unitPairIndicator ((ZMod.chineseRemainder h) z).2 := by
  let e := ZMod.chineseRemainder h
  have hu (x : ZMod (m*n)) : IsUnit x ↔ IsUnit (e x) := by
    constructor
    · intro hx
      exact hx.map e.toRingHom
    · intro hx
      simpa using hx.map e.symm.toRingHom
  have h2 : e (z+2) = e z+2 := by simp
  have he : (IsUnit z ∧ IsUnit (z+2)) ↔
      (IsUnit (e z).1 ∧ IsUnit ((e z).1+2)) ∧
      (IsUnit (e z).2 ∧ IsUnit ((e z).2+2)) := by
    rw [hu z, hu (z+2), h2, Prod.isUnit_iff, Prod.isUnit_iff]
    change (IsUnit (e z).1 ∧ IsUnit (e z).2) ∧
      (IsUnit ((e z).1+2) ∧ IsUnit ((e z).2+2)) ↔ _
    tauto
  change unitPairIndicator z = unitPairIndicator (e z).1 * unitPairIndicator (e z).2
  unfold unitPairIndicator
  rw [he]
  by_cases hl : IsUnit (e z).1 ∧ IsUnit ((e z).1+2) <;>
    by_cases hr : IsUnit (e z).2 ∧ IsUnit ((e z).2+2) <;>
    simp [hl, hr]

/-- Literal simultaneous-prime residue counts multiply for coprime moduli. -/
theorem pairResidueCount_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) :
    pairResidueCount (m*n) = pairResidueCount m * pairResidueCount n := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (m*n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  rw [pairResidueCount_eq_zmod, pairResidueCount_eq_zmod, pairResidueCount_eq_zmod]
  calc
    _ = ∑ w : ZMod m × ZMod n,
        unitPairIndicator w.1 * unitPairIndicator w.2 := by
      exact Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv _ _
        (unitPairIndicator_crt m n h)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]

theorem pairResidueCount_one : pairResidueCount 1 = 1 := by
  norm_num [pairResidueCount, Finset.sum_range_succ]

/-- The two forbidden points in the prime field are 0 and -2. -/
theorem prime_unitPair_filter (p : ℕ) (hp : p.Prime) [NeZero p] :
    (Finset.univ.filter (fun z : ZMod p => IsUnit z ∧ IsUnit (z+2))) =
      ((Finset.univ : Finset (ZMod p)).erase 0).erase (-2) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  ext z
  have hz : z+2 ≠ 0 ↔ z ≠ -2 := by
    constructor
    · intro h he
      apply h
      rw [he]
      ring
    · intro h he
      apply h
      calc
        z = (z+2)-2 := by ring
        _ = -2 := by rw [he]; ring
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, isUnit_iff_ne_zero, hz]
  tauto

theorem pairResidueCount_prime (p : ℕ) (hp : p.Prime) :
    pairResidueCount p = if p=2 then 1 else ((p-2 : ℕ) : ℝ) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let s := (Finset.univ : Finset (ZMod p)).erase 0
  have he : pairResidueCount p = (((s.erase (-2)).card : ℕ) : ℝ) := by
    rw [pairResidueCount_eq_zmod]
    unfold unitPairIndicator
    rw [← Finset.sum_filter, prime_unitPair_filter p hp]
    simp [s]
  have hcard : s.card = p-1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  by_cases h : p=2
  · have h2 : (2 : ZMod p) = 0 := by
      have hh : (2 : ℕ) = p := h.symm
      simpa only [hh] using ZMod.natCast_self p
    have hnot : (-2 : ZMod p) ∉ s := by simp [s, h2]
    rw [he, Finset.erase_eq_of_notMem hnot, hcard, if_pos h, h]
    norm_num
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro heq
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp heq
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hmem : (-2 : ZMod p) ∈ s := by simp [s, h2]
    rw [he, Finset.card_erase_of_mem hmem, hcard, if_neg h]
    congr 1
    omega

/-- Full integer-cutoff projected pair mass. -/
def primeWheelBaseline (W : ℕ) : ℝ :=
  (W : ℝ)*pairResidueCount W/(W.totient : ℝ)^2

def leftWheelModel (W r : ℕ) : ℝ :=
  if Nat.Coprime r W then (W : ℝ)/(W.totient : ℝ) else 0

def rightWheelModel (W r : ℕ) : ℝ :=
  if Nat.Coprime (r+2) W then (W : ℝ)/(W.totient : ℝ) else 0

/-- The actual localProjectionMass from V38 equals the CRT baseline. -/
theorem LOCAL_PROJECTION_EQ_PRIME_WHEEL_BASELINE (W : ℕ) (hW : 0 < W) :
    localProjectionMass W (leftWheelModel W) (rightWheelModel W) =
      primeWheelBaseline W := by
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hφ : (W.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hW).ne'
  have ht (r : ℕ) : leftWheelModel W r*rightWheelModel W r =
      ((W : ℝ)/(W.totient : ℝ))^2 *
        (if Nat.Coprime r W ∧ Nat.Coprime (r+2) W then 1 else 0) := by
    by_cases hl : Nat.Coprime r W <;> by_cases hr : Nat.Coprime (r+2) W <;>
      simp [leftWheelModel,rightWheelModel,hl,hr,pow_two]
  unfold localProjectionMass primeWheelBaseline pairResidueCount
  simp_rw [ht, ← Finset.mul_sum]
  field_simp [hWr,hφ] <;> ring

theorem primeWheelBaseline_one : primeWheelBaseline 1 = 1 := by
  norm_num [primeWheelBaseline,pairResidueCount_one]

theorem primeWheelBaseline_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h : Nat.Coprime m n) :
    primeWheelBaseline (m*n) = primeWheelBaseline m*primeWheelBaseline n := by
  have hmφ : (m.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  have hnφ : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  unfold primeWheelBaseline
  rw [pairResidueCount_mul m n hm hn h, Nat.totient_mul h]
  push_cast
  field_simp [hmφ,hnφ] <;> ring

/-- The one-prime local model is precisely the already literal V33 factor. -/
theorem primeWheelBaseline_prime_eq_factor (p : ℕ) (hp : p.Prime) :
    primeWheelBaseline p = (pairPattern 2).toAffineSystem.singularFactor p := by
  rw [primeWheelBaseline, pairResidueCount_prime p hp, Nat.totient_prime hp]
  by_cases h : p=2
  · subst p
    norm_num [twin_factor_two]
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [if_neg h, twin_factor_odd_prime p hp hp3,
      Nat.cast_sub (show 2 ≤ p from hp.two_le),
      Nat.cast_sub (show 1 ≤ p from hp.one_lt.le)]
    norm_num only [Nat.cast_ofNat, Nat.cast_one]
    field_simp [show (p : ℝ)-1 ≠ 0 by linarith] <;> ring

def wheelModulus (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

theorem wheelModulus_pos (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) : 0 < wheelModulus P := by
  unfold wheelModulus
  exact Finset.prod_pos (fun p hp => (hP p hp).pos)

/-- Finite product identity for every finite set of primes, with no CRT provider. -/
theorem PRIME_WHEEL_BASELINE_EQ_FINITE_SINGULAR_PRODUCT
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeWheelBaseline (wheelModulus P) =
      ∏ p ∈ P, (pairPattern 2).toAffineSystem.singularFactor p := by
  classical
  induction P using Finset.induction_on with
  | empty => simpa [wheelModulus] using primeWheelBaseline_one
  | @insert p P hnot ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self _ _)
    have hPr : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hc : Nat.Coprime p (wheelModulus P) := by
      unfold wheelModulus
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hp (hPr q hq)).mpr
        (fun he => hnot (he ▸ hq))
    rw [wheelModulus, Finset.prod_insert hnot]
    change primeWheelBaseline (p*wheelModulus P) = _
    rw [primeWheelBaseline_mul p (wheelModulus P) hp.pos
      (wheelModulus_pos P hPr) hc, primeWheelBaseline_prime_eq_factor p hp,
      ih hPr, Finset.prod_insert hnot]

/-- Any finite wheel baseline is strictly positive. -/
theorem PRIME_WHEEL_BASELINE_POS (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    0 < primeWheelBaseline (wheelModulus P) := by
  rw [PRIME_WHEEL_BASELINE_EQ_FINITE_SINGULAR_PRODUCT P hP]
  exact Finset.prod_pos (fun p _ => singularFactor_pos
    (pairPattern 2).toAffineSystem AffineTailTwinReductionV30.twinPair_admissible p)

def primesBefore (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter Nat.Prime

def cutoffWheel (N : ℕ) : ℕ := wheelModulus (primesBefore N)

theorem cutoffWheel_pos (N : ℕ) : 0 < cutoffWheel N :=
  wheelModulus_pos _ (fun _ hp => (Finset.mem_filter.mp hp).2)

/-- The finite product over primes is the same prefix of the literal nat product. -/
theorem cutoffWheelBaseline_eq_prefix (N : ℕ) :
    primeWheelBaseline (cutoffWheel N) =
      ∏ p ∈ Finset.range N, (pairPattern 2).toAffineSystem.singularFactor p := by
  rw [cutoffWheel, PRIME_WHEEL_BASELINE_EQ_FINITE_SINGULAR_PRODUCT
    (primesBefore N) (fun _ hp => (Finset.mem_filter.mp hp).2)]
  unfold primesBefore
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p.Prime <;> simp [hp,FiniteAffineSystem.singularFactor]

/-- The genuine convergent twin singular series is the growing model limit. -/
theorem PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES :
    Tendsto (fun N => primeWheelBaseline (cutoffWheel N))
      atTop (𝓝 (pairSingularConstant 2)) := by
  have hm : Multipliable (pairPattern 2).toAffineSystem.singularFactor :=
    TWIN_SINGULAR_SERIES_CONVERGES
  have he : (fun N => primeWheelBaseline (cutoffWheel N)) =
      (fun N => ∏ p ∈ Finset.range N,
        (pairPattern 2).toAffineSystem.singularFactor p) :=
    funext cutoffWheelBaseline_eq_prefix
  rw [he]
  exact hm.hasProd.tendsto_prod_nat

/-- Identify the model limit with the TPC package's independent Euler product. -/
theorem LITERAL_TWIN_SERIES_EQ_SIGNED_ARC_SERIES :
    pairSingularConstant 2 = AttackOnTPC.SignedMinorArc.singularSeriesTwo := by
  let f := (pairPattern 2).toAffineSystem.singularFactor
  have hm : Multipliable f := TWIN_SINGULAR_SERIES_CONVERGES
  have hd : HasProd (fun p : ℕ => if p=2 then (1/2 : ℝ) else 1) (1/2) :=
    hasProd_ite_eq 2 (1/2 : ℝ)
  have he : (fun p : ℕ => f p*(if p=2 then (1/2 : ℝ) else 1)) =
      (fun p : ℕ => if p.Prime ∧ 2<p then 1-1/((p : ℝ)-1)^2 else 1) := by
    funext p
    by_cases h2 : p=2
    · subst p
      norm_num [f,twin_factor_two]
    · by_cases hp : p.Prime
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hgt : 2<p := by omega
        simp [h2,hp,hgt,f,twin_factor_odd_prime p hp hp3]
      · simp [h2,hp,f,FiniteAffineSystem.singularFactor]
  have hprod := hm.hasProd.mul hd
  rw [he] at hprod
  have hprod' := hprod.tprod_eq
  change (∏' p : ℕ, if p.Prime ∧ 2<p then 1-1/((p : ℝ)-1)^2 else 1) =
    (∏' p, f p)*(1/2) at hprod'
  unfold AttackOnTPC.SignedMinorArc.singularSeriesTwo
  change (∏' p, f p) = _
  rw [hprod']
  ring

/-- The V38 wheel-six normalization is six times the full integer baseline. -/
theorem WHEEL_SIX_NORMALIZED_BASELINE_TENDS :
    Tendsto (fun N => 6*primeWheelBaseline (cutoffWheel N))
      atTop (𝓝 (6*AttackOnTPC.SignedMinorArc.singularSeriesTwo)) := by
  rw [← LITERAL_TWIN_SERIES_EQ_SIGNED_ARC_SERIES]
  exact PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES.const_mul 6

end MasterPackage.WeilPrimeWheelBaselineV39

#print axioms MasterPackage.WeilPrimeWheelBaselineV39.pairResidueCount_mul
#print axioms MasterPackage.WeilPrimeWheelBaselineV39.pairResidueCount_prime
#print axioms MasterPackage.WeilPrimeWheelBaselineV39.LOCAL_PROJECTION_EQ_PRIME_WHEEL_BASELINE
#print axioms MasterPackage.WeilPrimeWheelBaselineV39.PRIME_WHEEL_BASELINE_EQ_FINITE_SINGULAR_PRODUCT
#print axioms MasterPackage.WeilPrimeWheelBaselineV39.PRIME_WHEEL_BASELINE_TENDS_SINGULAR_SERIES
#print axioms MasterPackage.WeilPrimeWheelBaselineV39.LITERAL_TWIN_SERIES_EQ_SIGNED_ARC_SERIES
