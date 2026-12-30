import CollatzDeltaOne.PrimeTransfer.Precision
import CollatzDeltaOne.PrimeTransfer.Sieve
import CollatzDeltaOne.PrimeTransfer.Moments
import CollatzDeltaOne.PrimeTransfer.Agreement.FinitePrecision
import CollatzDeltaOne.PrimeTransfer.Agreement.PrimePanels
import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap
import CollatzDeltaOne.PrimeTransfer.Progressions.Agreement

/-!
Prime transfer, Revision 4 follow-up. The density and its positivity are
imported theorems. All further analytic estimates are explicit hypotheses.
In particular no small-disagreement subsequence is supplied.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer

open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Late rough squarefree integers in the dyadic shell, before imposing
the three-factor cutoff. The power inequality encodes p ≥ X^(4/25). -/
def lateRough (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^m) (2*2^m)).filter fun n =>
    Squarefree n ∧ late n = 1 ∧ ∀ p ∈ n.primeFactors, (2^m)^4 ≤ p^25

theorem lateRough_shell : Sieve.Shell lateRough := by
  apply Eventually.of_forall
  intro m n hn
  unfold lateRough at hn
  obtain ⟨hi, hs, _⟩ := Finset.mem_filter.mp hn
  have hh : n ≤ 2*2^m := (Finset.mem_Ico.mp hi).2.le
  refine ⟨hs, ?_⟩
  unfold Sieve.X
  exact_mod_cast hh

/-- The optimized positivity theorem rules out the spurious root b = 1. -/
theorem density :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hpos, δ, hlow, hle, ht⟩ := Front.density
  exact ⟨δ, hpos.trans_le hlow, hle, ht⟩

def DensityOne : Prop := Tendsto share atTop (𝓝 1)

theorem densityOne_iff {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    DensityOne ↔ 1 - δ = 0 := by
  constructor
  · intro h
    exact sub_eq_zero.mpr (tendsto_nhds_unique (show Tendsto share atTop (𝓝 1) from h) ht)
  · intro h
    rw [← sub_eq_zero.mp h] at ht
    exact ht

/-- The sieve sample is fixed by the ordinary clock. Only the three estimates
in Sieve.Estimates are needed in this statement. -/
theorem three_factor_criterion
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Sieve.Estimates lateRough (1-δ)) :
    DensityOne ↔ liminf (Sieve.V lateRough) atTop = 0 := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  exact (densityOne_iff ht).trans (Sieve.zero_iff (sub_nonneg.mpr hu)
    lateRough_shell (input δ hp hu ht)).symm

/-- The forward implication from small reference disagreement needs no
estimate on the density of late single primes. -/
theorem density_of_small_reference {P Q : Lists} (hne : Populated P Q)
    (transfer : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Transfer P Q (1-δ)) (small : SmallAlong (refError P Q)) : DensityOne := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  exact (densityOne_iff ht).mpr (deficit_zero_of_ref (sub_nonneg.mpr hu)
    (by linarith) hne (transfer δ hp hu ht) small)

/-- Both tests for the actual prime-root intervals of (P37). -/
theorem main (hne : Populated smallRoots largeRoots)
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Transfer smallRoots largeRoots (1-δ) ∧ PrimeUpper largeRoots (1-δ)) :
    (DensityOne ↔ SmallAlong (pairError smallRoots largeRoots)) ∧
    (DensityOne ↔ SmallAlong (refError smallRoots largeRoots)) := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  obtain ⟨h, he⟩ := input δ hp hu ht
  have hb : 0 ≤ 1-δ := sub_nonneg.mpr hu
  have hb' : 1-δ < 1 := by linarith only [hp]
  exact ⟨(densityOne_iff ht).trans (pair_criterion hb hb' hne h).symm,
    (densityOne_iff ht).trans (ref_criterion hb hb' hne h he).symm⟩

/-- Rank among the primes starting at one. -/
def primeIndex (p : ℕ) : ℕ :=
  ((Finset.range (p+1)).filter Nat.Prime).card

def markedIndex (p : ℕ) : Prop :=
  Nat.Prime p ∧ late (primeIndex p) = 1

/-- The window and the true product clock of §21, including the integer
rounding at each end of the range for the smaller factor. -/
def markedProduct (n : ℕ) : Prop :=
  late n = 1 ∧ ∃ (l p q : ℕ),
    2^l ≤ n ∧ n < 2*2^l ∧ p < q ∧ n = p*q ∧ primeRoot p ∧ primeRoot q ∧
    2^⌈(l:ℝ)^((3:ℝ)/4)⌉₊ ≤ p ∧
    p < 2^⌊Real.exp 1 * (l:ℝ)^((3:ℝ)/4)⌋₊

/-- Product over selected generators. This is the totalized infinite
product. The estimates below, including its nonzero radial normalization,
are separate from the definition. -/
def euler (S : ℕ → Prop) (s : ℂ) : ℂ :=
  ∏' n : {n : ℕ // S n}, (1 - (n.val : ℂ)^(-s))⁻¹

open Moments

structure MomentInputs (S : ℕ → Prop) (b T : ℝ) : Prop where
  asymptotic : RadialAsymptotic (euler S) b
  continuous : ContinuousOn (radial (euler S)) (Set.Ioi 0)
  tent : ∀ r : ℝ, 0 < r → TentComparison (euler S) T r
  shells : ∀ r : ℝ, 0 < r → ShellControl (euler S) b T r

def UnboundedOrders (S : ℕ → Prop) (T : ℝ) : Prop :=
  ∀ M : ℝ, ∃ r : ℝ, M < r ∧ 0 < r ∧ FiniteMoment (euler S) T r

theorem product_criterion {S : ℕ → Prop} {T : ℝ}
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      MomentInputs S (1-δ) T) :
    DensityOne ↔ UnboundedOrders S T := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  have h := input δ hp hu ht
  exact (densityOne_iff ht).trans (unbounded_orders_iff (sub_nonneg.mpr hu)
    h.asymptotic h.continuous h.tent h.shells).symm

/-- Under the two sets of analytic estimates the two actual products
have the same finite orders, including the borderline order. -/
theorem equal_orders {T : ℝ}
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      MomentInputs markedIndex (1-δ) T ∧ MomentInputs markedProduct (1-δ) T)
    {r : ℝ} (hr : 0 < r) :
    FiniteMoment (euler markedIndex) T r ↔ FiniteMoment (euler markedProduct) T r := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  obtain ⟨i, j⟩ := input δ hp hu ht
  exact (finiteMoment_iff i.asymptotic i.continuous (i.tent r hr) (i.shells r hr) hr).trans
    (finiteMoment_iff j.asymptotic j.continuous (j.tent r hr) (j.shells r hr) hr).symm

/-- The certifier and the two-prime sample use the same roots. -/
theorem octave_eq (x : ℕ) : Agreement.Panels.octave x = roots x := by
  ext p
  simp only [Agreement.Panels.octave, roots, Finset.mem_filter, Agreement.rootCheck_iff]
  rfl

def CofinalCertificates : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, ∃ X Q y T, Agreement.certify k X Q y T = true

/-- No prescribed spacing or common anchor is required. The dichotomy
at one cutoff is combined with convergence along a cofinal set. -/
theorem cofinal_criterion : DensityOne ↔ CofinalCertificates := by
  constructor
  · intro h N
    exact ⟨N+1, Nat.le_succ _, Agreement.finite_criterion.mp h _ (Nat.succ_pos N)⟩
  intro hc
  obtain ⟨δ, hp, hu, ht⟩ := density
  suffices he : δ = 1 by subst δ; exact ht
  by_contra hn
  have hd : 0 < 1-δ := sub_pos.mpr (lt_of_le_of_ne hu hn)
  let r := min δ (1-δ) / 2
  have hr : 0 < r := half_pos (lt_min hp hd)
  have hlo : r < δ := (half_lt_self (lt_min hp hd)).trans_le (min_le_left _ _)
  have hhi : δ < 1-r := by
    have hh : r < 1-δ := (half_lt_self (lt_min hp hd)).trans_le (min_le_right _ _)
    linarith only [hh]
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (((tendsto_order.mp ht).1 _ hlo).and ((tendsto_order.mp ht).2 _ hhi))
  obtain ⟨M,hM⟩ := exists_nat_gt (3/r)
  obtain ⟨k,hk,X,Q,y,T,htest⟩ := hc (L+M+1)
  have hk' : 1 ≤ k := by omega
  have hsmall : 3/(k:ℝ) < r := by
    have hm : 3/r < (k:ℝ) := hM.trans_le (Nat.cast_le.mpr (by omega))
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k)), mul_comm]
    exact (div_lt_iff₀ hr).mp hm
  have hX := (Agreement.read_certificate hk' htest).1
  obtain ⟨ha,hb⟩ := hL X (by omega)
  rcases Agreement.finite_gap hk' htest with h | h <;> linarith only [ha,hb,hsmall,h]

/-- One fixed class suffices. Here it is the multiples of three. -/
theorem multiples_of_three :
    CollatzDensity.OrdinaryCollatz ↔ ResidueTest 1 0 :=
  Component.ordinary_iff.symm.trans (residue_criterion 1 0)

/-- If the transfer estimate holds, a nonterminating input forces a
positive limiting pair disagreement, with an explicit scale. -/
theorem pair_gap {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ))
    {n : ℕ} (hn : 0 < n) (hb : ¬ CollatzDensity.OrdinaryTerminates n)
    {P Q : Lists} (hne : Populated P Q) (h : Transfer P Q (1-δ)) :
    ∃ E : ℝ, Tendsto (pairError P Q) atTop (𝓝 E) ∧
      2 * Front.bound ≤ ((Component.scale Front.start * n : ℕ) : ℝ) * E := by
  obtain ⟨hp,d,hl,hu,ht⟩ := Front.density
  have he := tendsto_nhds_unique ht hd
  subst d
  have hδ := hp.trans_le hl
  have he' := pair_limit (sub_nonneg.mpr hu) (by linarith only [hδ]) hne h
  refine ⟨_,he',?_⟩
  have hg := Component.explicit_gap hn hb hd
  have hm := mul_le_mul_of_nonneg_right hg hδ.le
  generalize ((Component.scale Front.start * n : ℕ) : ℝ) = C at hm ⊢
  linarith only [hl,hm]

/-- Arbitrarily large successful precisions for the fixed progression.
A single precision or cutoff is insufficient. -/
def CofinalPairs (m b : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, ∃ X T, Progressions.pairCheck m b k X T = true

theorem fixed_progression (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    DensityOne ↔ CofinalPairs m b := by
  refine (Progressions.density_iff_pairs m b hm hb).trans ?_
  constructor
  · intro h N
    exact ⟨N+1,Nat.le_succ _,h _ (Nat.succ_pos N)⟩
  · intro h k _
    obtain ⟨j,hj,X,T,ht⟩ := h k
    refine ⟨X,T,?_⟩
    rw [Progressions.pairCheck, decide_eq_true_eq] at ht ⊢
    exact ⟨hj.trans ht.1, lt_of_le_of_lt (Nat.mul_le_mul_right _ hj) ht.2⟩

/-- The selected root is fixed independently of the desired accuracy.
The test works on the first X positive multiples of five. -/
theorem one_root :
    primeRoot 5 ∧ (CollatzDensity.OrdinaryCollatz ↔ CofinalPairs 5 5) := by
  have hh : 5 ∈ Agreement.Panels.octave 5 := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨by decide,by decide⟩,by decide⟩
  rw [octave_eq] at hh
  exact ⟨(Finset.mem_filter.mp hh).2,
    Component.ordinary_iff.symm.trans (fixed_progression 5 5 (by decide) (by decide))⟩

/-- The comparison to the finite-clock prime sample still needs
the column transfer estimate. The fixed progression test stands alone. -/
theorem compare_pairs {P Q : Lists} (hne : Populated P Q)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) (h : Transfer P Q (1-δ))
    (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    SmallAlong (pairError P Q) ↔ CofinalPairs m b := by
  obtain ⟨d,hp,hu,ht⟩ := density
  have he := tendsto_nhds_unique ht hd
  subst d
  exact (pair_criterion (sub_nonneg.mpr hu) (by linarith only [hp]) hne h).trans
    ((densityOne_iff hd).symm.trans (fixed_progression m b hm hb))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
/-- The first eight positive multiples of five give 64 ordered pairs. -/
theorem eight_multiples :
    Progressions.apart 5 5 8 9 = 14 ∧ Progressions.apart 5 5 8 10 = 4 ∧
    Progressions.pairCheck 5 5 8 8 9 = false ∧
    Progressions.pairCheck 5 5 8 8 10 = true := by
  decide +kernel

#print axioms eight_multiples
#print axioms fixed_progression
#print axioms one_root
#print axioms compare_pairs

/-- A common ordinary natural density for all of the tests. No prime
transfer, moment or sieve estimate is an input to this theorem. -/
theorem frontier :
    ∃ δ : ℝ, Front.bound ≤ δ ∧
      1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^124)) < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      (δ = 1 ↔ CollatzDensity.OrdinaryCollatz) ∧
      (δ = 1 ↔ CollatzDensity.ProgressionDensityOne) ∧
      (δ = 1 ↔ CofinalCertificates) ∧
      (∀ m b : ℕ, 0 < m → 0 < b → (δ = 1 ↔ CofinalPairs m b)) ∧
      (∀ t a : ℕ, δ = 1 ↔ ResidueTest t a) := by
  obtain ⟨_,δ,hl,hu,ht⟩ := Front.density
  obtain ⟨d,hdec,_,hd⟩ := Front.decimal
  have he := tendsto_nhds_unique hd ht
  subst d
  have h1 : δ = 1 ↔ DensityOne := by
    constructor
    · intro e
      rwa [e] at ht
    · exact fun h => tendsto_nhds_unique ht (show Tendsto share atTop (𝓝 1) from h)
  exact ⟨δ,hl,hdec,hu,ht,h1.trans Component.ordinary_iff,
    (h1.trans Component.ordinary_iff).trans progression_iff.symm, h1.trans cofinal_criterion,
    fun m b hm hb => h1.trans (fixed_progression m b hm hb),
    fun t a => h1.trans (residue_criterion t a)⟩

#print axioms octave_eq
#print axioms cofinal_criterion
#print axioms multiples_of_three
#print axioms pair_gap
#print axioms frontier

#print axioms product_criterion
#print axioms equal_orders

#print axioms density
#print axioms pair_formula
#print axioms pair_limit
#print axioms density_of_small_reference
#print axioms three_factor_criterion
#print axioms CollatzDeltaOne.PrimeTransfer.main

end CollatzDeltaOne.PrimeTransfer
end
