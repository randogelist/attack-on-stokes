import Spine.Bridges.O2PeriodicConvectionReadout
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# O2: exact capped signed transfer by the triad involution

Use pairs (output k, advector j). The involution is (k,j) -> (k-j,-j).
The complement multiplier is finitely supported in the output.
Absolute convergence of each fixed-output convolution therefore
justifies the reindexing at every fixed cap, without an unrestricted
cubic energy cancellation.

The resulting symmetrized multiplier is the DIFFERENCE of two cap
weights. The same algebra applies to invariant mixed/all-high masks.
This module is a source candidate; the quantitative mixed bound still
has to be connected to the physical masked work, and the all-high
depletion and native compiler verification remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicTriadSwap

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace ComplexConjugate Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicKineticDecay
open O2PeriodicGradientReadout O2PeriodicModalTests O2PeriodicModalIntegrability
open O2PeriodicCappedEnergyCore O2PeriodicCapComplement O2PeriodicWindowBalance
open O2PeriodicMixedShift O2PeriodicConvectionReadout

noncomputable section

abbrev Pair (d : ℕ) := Lattice d × Lattice d

def swapTriad (d : ℕ) : Pair d ≃ Pair d where
  toFun p := (p.1-p.2,-p.2)
  invFun p := (p.1-p.2,-p.2)
  left_inv := by intro p; ext <;> simp <;> abel
  right_inv := by intro p; ext <;> simp <;> abel

theorem radius_neg (d : ℕ) (k : Lattice d) :
    waveRadius d (-k)=waveRadius d k := by
  have H : latticeVector d (-k) = -latticeVector d k := by
    ext i
    simp [latticeVector]
  simp [waveRadius,H]

/-- At least one of the three interacting frequencies is low. -/
def mixedRegion (d : ℕ) (K : ℝ) (p : Pair d) : Prop :=
  waveRadius d p.2 ≤ K ∨ waveRadius d (p.1-p.2) ≤ K ∨ waveRadius d p.1 ≤ K

theorem mixedRegion_swap (d : ℕ) (K : ℝ) (p : Pair d) :
    mixedRegion d K (swapTriad d p) ↔ mixedRegion d K p := by
  have h : p.1-p.2-(-p.2)=p.1 := by abel
  change (waveRadius d (-p.2) ≤ K ∨ waveRadius d (p.1-p.2-(-p.2)) ≤ K ∨
    waveRadius d (p.1-p.2) ≤ K) ↔ _
  rw [radius_neg,h]
  unfold mixedRegion
  tauto

/-- Reality of the Fourier coefficients of the actual real L² field. -/
theorem fourier_neg_coordinate (d : ℕ) (u : Field (periodic d))
    (k : Lattice d) (i : Fin d) :
    (torusFourier d u (-k)) i=conj ((torusFourier d u k) i) := by
  let L : CVec d →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin d => ℂ) i
  change L (∫ x,UnitAddTorus.mFourier (-(-k)) x • complexify d (u x)
      ∂(periodic d).μ) =
    conj (L (∫ x,UnitAddTorus.mFourier (-k) x • complexify d (u x)
      ∂(periodic d).μ))
  rw [← L.integral_comp_comm (fourier_integrable d u (-k)),
    ← L.integral_comp_comm (fourier_integrable d u k),← integral_conj]
  apply integral_congr
  intro x
  change (UnitAddTorus.mFourier (-(-k)) x • complexify d (u x)) i =
    conj ((UnitAddTorus.mFourier (-k) x • complexify d (u x)) i)
  simp [PiLp.smul_apply,smul_eq_mul,complexify_coordinate,UnitAddTorus.mFourier_neg]

def transfer (d : ℕ) (u : Field (periodic d)) (p : Pair d) : ℝ :=
  2*⟪forceTerm d u p.1 p.2,torusFourier d u p.1⟫_ℝ

private theorem real_complex_pair {d : ℕ} (a b : CVec d) :
    ⟪a,b⟫_ℝ=(⟪a,b⟫_ℂ).re := by
  simp [PiLp.inner_apply,Complex.re_sum]

theorem transfer_swap {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (x : Pair d) :
    transfer d (p.1 t) (swapTriad d x)=-transfer d (p.1 t) x := by
  let u := p.1 t
  let k := x.1
  let j := x.2
  have htj : ⟪modeWave d j,torusFourier d u j⟫_ℂ=0 := by
    rw [wave_inner]
    exact path_transverse p ht j
  have hreal :
      ⟪modeWave d (k-j),torusFourier d u (-j)⟫_ℂ =
      conj ⟪modeWave d (k-j),torusFourier d u j⟫_ℂ := by
    rw [wave_inner,wave_inner,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [fourier_neg_coordinate,map_mul,Complex.conj_ofReal]
  have hsym :
      ⟪modeWave d (k-j),torusFourier d u (-j)⟫_ℂ =
      conj ⟪modeWave d k,torusFourier d u j⟫_ℂ := by
    rw [hreal,modeWave_sub,inner_sub_left,htj,sub_zero]
  have hsub : k-j-(-j)=k := by abel
  have hswap :
      ⟪torusFourier d u k,torusFourier d u (k-j)⟫_ℂ =
        conj ⟪torusFourier d u (k-j),torusFourier d u k⟫_ℂ :=
    (inner_conj_symm _ _).symm
  change transfer d u (k-j,-j)=-transfer d u (k,j)
  unfold transfer forceTerm
  simp only [Prod.fst,Prod.snd,real_complex_pair,inner_smul_left]
  rw [hsub,hsym,hswap]
  simp [Complex.mul_re,Complex.mul_im] <;> ring

/-- The actual transfer has a genuine sum at each fixed output. -/
theorem transfer_row_hasSum (d : ℕ) (u : Field (periodic d)) (k : Lattice d) :
    HasSum (fun j => transfer d u (k,j))
      (2*⟪convForce d u k,torusFourier d u k⟫_ℝ) := by
  let L : CVec d →L[ℝ] ℝ := innerSL ℝ (torusFourier d u k)
  have H := ((force_hasSum d u k).map L L.continuous).mul_left 2
  have H' : HasSum (fun j => 2*⟪torusFourier d u k,forceTerm d u k j⟫_ℝ)
      (2*⟪torusFourier d u k,convForce d u k⟫_ℝ) := H
  rw [real_inner_comm (convForce d u k) (torusFourier d u k)] at H'
  apply H'.congr_fun
  intro j
  unfold transfer
  rw [real_inner_comm (forceTerm d u k j) (torusFourier d u k)]

theorem transfer_row_abs (d : ℕ) (u : Field (periodic d)) (k : Lattice d) :
    Summable (fun j => ‖transfer d u (k,j)‖) := by
  let g (j : Lattice d) := (2*‖torusFourier d u k‖)*‖forceTerm d u k j‖
  have hg : Summable g := (forceTerm_abs_summable d u k).mul_left _
  apply summable_of_sum_le (c:=∑' j,g j) (fun _ => norm_nonneg _)
  intro F
  apply le_trans _ (sum_le_hasSum F (fun _ _ => by dsimp [g]; positivity) hg.hasSum)
  apply Finset.sum_le_sum
  intro j _
  unfold transfer
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have H := mul_le_mul_of_nonneg_left (norm_inner_le_norm
    (forceTerm d u k j) (torusFourier d u k)) (by norm_num : (0:ℝ)≤2)
  exact H.trans_eq (by dsimp [g]; ring)

/-- A finite collection of absolutely summable rows is absolutely
summable on the product. The proof bounds arbitrary finite subsets,
not just a preselected sequence of rectangular partial sums. -/
theorem finite_rows_abs {α β : Type*} (F : Finset α) (f : α × β → ℝ)
    (off : ∀ x, x.1 ∉ F → f x=0)
    (rows : ∀ k, Summable (fun j => ‖f (k,j)‖)) :
    Summable (fun x => ‖f x‖) := by
  classical
  apply summable_of_sum_le (c:=∑ k ∈ F,∑' j,‖f (k,j)‖)
    (fun _ => norm_nonneg _)
  intro P
  let J := P.image Prod.snd
  have sub : P.filter (fun x => x.1 ∈ F) ⊆ F ×ˢ J := by
    intro x hx
    obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_product.mpr ⟨hf,Finset.mem_image_of_mem _ hp⟩
  have H : (∑ x ∈ P.filter (fun x => x.1 ∈ F), ‖f x‖) =
      ∑ x ∈ P, ‖f x‖ := by
    apply Finset.sum_filter_of_ne
    intro x _ hne
    by_contra hn
    exact hne (by simp [off x hn])
  calc
    _ = ∑ x ∈ P.filter (fun x => x.1 ∈ F),‖f x‖ := H.symm
    _ ≤ ∑ x ∈ F ×ˢ J,‖f x‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)
    _ = ∑ k ∈ F,∑ j ∈ J,‖f (k,j)‖ := Finset.sum_product _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun k _ =>
      sum_le_hasSum J (fun _ _ => norm_nonneg _) (rows k).hasSum)

/-- The reindexing identity for a signed involution. Only the original
weighted sum is assumed to converge; the differenced sum is then
genuinely convergent with exactly the same value. -/
theorem paired_difference {ι : Type*} (τ : ι ≃ ι) (m T : ι → ℝ) (C : ℝ)
    (skew : ∀ x,T (τ x) = -T x)
    (h : HasSum (fun x => m x*T x) C) :
    HasSum (fun x => (1/2:ℝ)*(m x-m (τ x))*T x) C := by
  have H : HasSum (fun x => m (τ x)*T (τ x)) C := τ.hasSum_iff.mpr h
  have H' : HasSum (fun x => m (τ x)*T x) (-C) := by
    apply H.neg.congr_fun
    intro x
    rw [skew]
    ring
  have J := (h.sub H').mul_left (1/2:ℝ)
  have J' : HasSum (fun x => (1/2:ℝ)*(m x*T x-m (τ x)*T x)) C := by
    convert J using 1 <;> ring
  exact J'.congr_fun (fun x => by ring)

/-- Invariant masks preserve antisymmetry, including the mixed-region
mask and its complement. -/
theorem masked_paired_difference {ι : Type*} (τ : ι ≃ ι) (m T : ι → ℝ) (C : ℝ)
    (P : ι → Prop) [DecidablePred P]
    (invariant : ∀ x,P (τ x) ↔ P x)
    (skew : ∀ x,T (τ x) = -T x)
    (h : HasSum (fun x => if P x then m x*T x else 0) C) :
    HasSum (fun x => if P x then (1/2:ℝ)*(m x-m (τ x))*T x else 0) C := by
  let U (x : ι) := if P x then T x else 0
  have hU (x : ι) : U (τ x) = -U x := by
    by_cases hx : P x <;> simp [U,hx,invariant x,skew x]
  have h' : HasSum (fun x => m x*U x) C :=
    h.congr_fun (fun x => by by_cases hx : P x <;> simp [U,hx])
  apply (paired_difference τ m U C hU h').congr_fun
  intro x
  by_cases hx : P x <;> simp [U,hx]

/-- The signed work of a bounded cap, expressed by its finite
complement, is absolutely summable over the two frequency slots. -/
theorem cap_weighted_transfer_abs (d q : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (u : Field (periodic d)) (F : Finset (Lattice d))
    (cover : ∀ k ∉ F,R ≤ waveRadius d k) :
    Summable (fun x : Pair d => ‖(-deficitWeight q R (waveRadius d x.1))*transfer d u x‖) := by
  apply finite_rows_abs F
  · intro x hx
    have H : R^q ≤ waveRadius d x.1^q := pow_le_pow_left₀ hR (cover x.1 hx) _
    simp [deficitWeight,capWeight,min_eq_right H]
  · intro k
    simpa only [norm_mul] using
      (transfer_row_abs d u k).mul_left ‖-deficitWeight q R (waveRadius d k)‖

/-- Actual complement work equals the convergent signed triad sum.
The zero Fourier mode is zero on the original mean-zero trajectory. -/
theorem complement_transfer_hasSum {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun x : Pair d => (-deficitWeight q R (waveRadius d x.1))*transfer d (p.1 t) x)
      (correctedWork p q F (capCoefficient d q R) t) := by
  classical
  let u := p.1 t
  let f (x : Pair d) := (-deficitWeight q R (waveRadius d x.1))*transfer d u x
  have hf : Summable f := Summable.of_norm (cap_weighted_transfer_abs d q R hR u F cover)
  have hm : (∫ x,u x ∂(periodic d).μ)=0 :=
    (integral_congr_ae (p.2.represents t ht)).trans (p.2.mean rfl t ht)
  have hz := zero_mode_of_mean d u hm
  let w (k : Lattice d) :=
    (-deficitWeight q R (waveRadius d k))*(2*⟪convForce d u k,torusFourier d u k⟫_ℝ)
  have row (k : Lattice d) : HasSum (fun j => f (k,j)) (w k) :=
    (transfer_row_hasSum d u k).mul_left _
  have off (k : Lattice d) (hk : k ∉ F) : w k=0 := by
    have H : R^q ≤ waveRadius d k^q := pow_le_pow_left₀ hR (cover k hk) _
    simp [w,deficitWeight,capWeight,min_eq_right H]
  have eq (k : Lattice d) :
      w k= -(capCoefficient d q R k*modeWork d q u k) := by
    by_cases hk : k=0
    · simp [w,hk,hz,capCoefficient,modeWork]
    · have hp : 0 < waveRadius d k := zero_lt_one.trans_le (waveRadius_one d hk)
      simp only [w,capCoefficient,modeWork,hk,if_false]
      field_simp [pow_ne_zero q hp.ne'] <;> ring
  have H : (∑' x,f x)=correctedWork p q F (capCoefficient d q R) t := calc
    _ = ∑' k : Lattice d,∑' j : Lattice d,f (k,j) := hf.tsum_prod
    _ = ∑' k,w k := tsum_congr (fun k => (row k).tsum_eq)
    _ = ∑ k ∈ F,w k := tsum_eq_sum off
    _ = _ := by simp only [eq,Finset.sum_neg_distrib,correctedWork,finiteWorkCorrection,u]
  rw [← H]
  exact hf.hasSum

/-- Exact cap-difference identity on the original weak trajectory.
No high-order Sobolev trace or vanishing full kinetic defect is used. -/
theorem native_cap_difference {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun x : Pair d => (1/2:ℝ)*
      (capWeight q R (waveRadius d x.1)-capWeight q R (waveRadius d (x.1-x.2)))*
        transfer d (p.1 t) x)
      (correctedWork p q F (capCoefficient d q R) t) := by
  have H := paired_difference (swapTriad d)
    (fun x : Pair d => -deficitWeight q R (waveRadius d x.1))
    (transfer d (p.1 t)) _ (transfer_swap p ht)
    (complement_transfer_hasSum p q hR F cover ht)
  apply H.congr_fun
  intro x
  change _ = (1/2:ℝ)*
    (-deficitWeight q R (waveRadius d x.1)-
      (-deficitWeight q R (waveRadius d (x.1-x.2))))*transfer d (p.1 t) x
  unfold deficitWeight
  ring

/-- Restricting an absolutely summable real family by any mask
preserves absolute summability. -/
theorem masked_abs {ι : Type*} (f : ι → ℝ) (P : ι → Prop) [DecidablePred P]
    (h : Summable (fun x => ‖f x‖)) :
    Summable (fun x => ‖if P x then f x else 0‖) := by
  apply summable_of_sum_le (c:=∑' x,‖f x‖) (fun _ => norm_nonneg _)
  intro F
  apply le_trans _ (sum_le_hasSum F (fun _ _ => norm_nonneg _) h.hasSum)
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : P x <;> simp [hx]

/-- Absolute convergence of the differenced multiplier follows from
the absolute convergence of the original weighted family and its
reindexing. No absolute convergence of the unweighted family is used. -/
theorem paired_difference_abs {ι : Type*} (τ : ι ≃ ι) (m T : ι → ℝ)
    (skew : ∀ x,T (τ x) = -T x)
    (h : Summable (fun x => ‖m x*T x‖)) :
    Summable (fun x => ‖(1/2:ℝ)*(m x-m (τ x))*T x‖) := by
  let f (x : ι) := m x*T x
  have H : Summable (fun x => ‖f (τ x)‖) := τ.summable_iff.mpr h
  let g (x : ι) := (1/2:ℝ)*(‖f x‖+‖f (τ x)‖)
  have hg : Summable g := (h.add H).mul_left _
  apply summable_of_sum_le (c:=∑' x,g x) (fun _ => norm_nonneg _)
  intro F
  apply le_trans _ (sum_le_hasSum F
    (fun _ _ => by dsimp [g]; positivity) hg.hasSum)
  apply Finset.sum_le_sum
  intro x _
  have hx : (1/2:ℝ)*(m x-m (τ x))*T x =
      (1/2:ℝ)*(f x+f (τ x)) := by
    dsimp [f]
    rw [skew x]
    ring
  rw [hx,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)

def capDifference (d q : ℕ) (R : ℝ) (u : Field (periodic d))
    (x : Pair d) : ℝ :=
  (1/2:ℝ)*(capWeight q R (waveRadius d x.1)-
    capWeight q R (waveRadius d (x.1-x.2)))*transfer d u x

theorem native_cap_difference_abs {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun x => ‖capDifference d q R (p.1 t) x‖) := by
  have H := paired_difference_abs (swapTriad d)
    (fun x : Pair d => -deficitWeight q R (waveRadius d x.1))
    (transfer d (p.1 t)) (transfer_swap p ht)
    (cap_weighted_transfer_abs d q R hR (p.1 t) F cover)
  apply H.congr
  intro x
  congr 1
  unfold capDifference deficitWeight
  change _ = (1/2:ℝ)*
    (-(R^q-capWeight q R (waveRadius d x.1))-
      (-(R^q-capWeight q R (waveRadius d (x.1-x.2)))))*transfer d (p.1 t) x
  ring

/-- The two actual disjoint masked work sums. Both have genuine
absolute convergence by the preceding finite-support argument. -/
def mixedCapWork (d q : ℕ) (R K : ℝ) (u : Field (periodic d)) : ℝ :=
  ∑' x : Pair d, if mixedRegion d K x then capDifference d q R u x else 0

def highCapWork (d q : ℕ) (R K : ℝ) (u : Field (periodic d)) : ℝ :=
  ∑' x : Pair d, if mixedRegion d K x then 0 else capDifference d q R u x

theorem native_cap_split {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k)
    (K : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    correctedWork p q F (capCoefficient d q R) t =
      mixedCapWork d q R K (p.1 t)+highCapWork d q R K (p.1 t) := by
  classical
  let f := capDifference d q R (p.1 t)
  let m (x : Pair d) := if mixedRegion d K x then f x else 0
  let h (x : Pair d) := if mixedRegion d K x then 0 else f x
  have ha := native_cap_difference_abs p q hR F cover ht
  have hm : Summable m := Summable.of_norm (masked_abs f (mixedRegion d K) ha)
  have hh : Summable h := by
    apply Summable.of_norm
    have H := masked_abs f (fun x => ¬mixedRegion d K x) ha
    apply H.congr
    intro x
    by_cases hx : mixedRegion d K x <;> simp [h,hx]
  have H := native_cap_difference p q hR F cover ht
  have hsum : HasSum f ((∑' x,m x)+(∑' x,h x)) := by
    apply (hm.hasSum.add hh.hasSum).congr_fun
    intro x
    by_cases hx : mixedRegion d K x <;> simp [m,h,hx]
  exact H.unique hsum

#check @transfer_swap
#check @finite_rows_abs
#check @masked_paired_difference
#check @native_cap_difference
#check @native_cap_split

end
end AttackOnStokes.Bridges.O2PeriodicTriadSwap
