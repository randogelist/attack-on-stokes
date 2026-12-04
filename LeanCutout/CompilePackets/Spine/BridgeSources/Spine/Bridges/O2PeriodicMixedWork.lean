import Spine.Bridges.O2PeriodicTriadSwap

/-!
# O2: quantitative mixed work on the actual capped transfer

Use absolute values only after the finite-complement signed pairing.
The mixed mask is invariant under the triad involution. For arbitrary
finite subsets of the product lattice, bound the two cap-weight slots
by the three finite low-slot majorants, using injective reindexings.
The signed capped work itself is the one defined in TriadSwap.

No absolute summability of the full unweighted cubic transfer is
assumed. The only spectral input is the genuine bounded capped
dissipation sum at a physical gradient time.

Uncompiled candidate; the entirely high-frequency depletion remains open.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicMixedWork

open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicKineticDecay
open O2PeriodicModalIntegrability O2PeriodicCapCalibration O2PeriodicCappedEnergyCore
open O2PeriodicMixedShift O2PeriodicConvectionReadout O2PeriodicTriadSwap

noncomputable section

/-- An exact finite low-frequency set, obtained by filtering a finite
cover at a strictly larger radius. -/
theorem exists_low_set (d : ℕ) (K : ℝ) :
    ∃ J : Finset (Lattice d), ∀ j, j ∈ J ↔ waveRadius d j ≤ K := by
  classical
  obtain ⟨F,cover⟩ := exists_cap_cover d (K+1)
  refine ⟨F.filter (fun j => waveRadius d j ≤ K),?_⟩
  intro j
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hj
    refine ⟨?_,hj⟩
    by_contra hn
    have H := cover j hn
    linarith only [H,hj]

theorem path_zero_mode {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) :
    torusFourier d (p.1 t) 0=0 := by
  apply zero_mode_of_mean
  exact (integral_congr_ae (p.2.represents t ht)).trans (p.2.mean rfl t ht)

theorem path_amp_eq_norm {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) {t : ℝ} (ht : 0 ≤ t) (k : Lattice d) :
    amp d (p.1 t) k=‖torusFourier d (p.1 t) k‖ := by
  classical
  by_cases hk : k=0
  · simp [amp,hk,path_zero_mode p ht]
  · simp [amp,hk]

def weightedAbs (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (x : Pair d) : ℝ :=
  capWeight q R (waveRadius d x.1)*‖transfer d u x‖

theorem weightedAbs_nonneg (d q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (x : Pair d) :
    0 ≤ weightedAbs d q R u x :=
  mul_nonneg (cap_nonneg q hR (waveRadius_nonneg d x.1)) (norm_nonneg _)

/-- Low advector, low differentiated slot, low output. The first
argument is always the low frequency; the second is a free frequency. -/
def advTerm (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (j k : Lattice d) : ℝ :=
  amp d u j*(2*capWeight q R (waveRadius d k)*waveRadius d (k-j)*
    amp d u (k-j)*amp d u k)

def diffTerm (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (j k : Lattice d) : ℝ :=
  amp d u j*(2*capWeight q R (waveRadius d k)*waveRadius d j*
    amp d u (k-j)*amp d u k)

def outTerm (d q : ℕ) (R : ℝ) (u : Field (periodic d)) (j k : Lattice d) : ℝ :=
  amp d u j*(2*capWeight q R (waveRadius d j)*waveRadius d j*
    amp d u k*amp d u (j-k))

theorem advTerm_nonneg (d q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (j k : Lattice d) : 0 ≤ advTerm d q R u j k := by
  unfold advTerm
  exact mul_nonneg (amp_nonneg d u j)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (cap_nonneg q hR (waveRadius_nonneg d k))) (waveRadius_nonneg d (k-j)))
      (amp_nonneg d u (k-j))) (amp_nonneg d u k))

theorem diffTerm_nonneg (d q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (j k : Lattice d) : 0 ≤ diffTerm d q R u j k := by
  unfold diffTerm
  exact mul_nonneg (amp_nonneg d u j)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (cap_nonneg q hR (waveRadius_nonneg d k))) (waveRadius_nonneg d j))
      (amp_nonneg d u (k-j))) (amp_nonneg d u k))

theorem outTerm_nonneg (d q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (j k : Lattice d) : 0 ≤ outTerm d q R u j k := by
  unfold outTerm
  exact mul_nonneg (amp_nonneg d u j)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (cap_nonneg q hR (waveRadius_nonneg d j))) (waveRadius_nonneg d j))
      (amp_nonneg d u k)) (amp_nonneg d u (j-k)))

private theorem weightedAbs_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (k j : Lattice d) (r : ℝ)
    (bound : ‖forceTerm d (p.1 t) k j‖ ≤ r*
      (‖torusFourier d (p.1 t) j‖*‖torusFourier d (p.1 t) (k-j)‖)) :
    weightedAbs d q R (p.1 t) (k,j) ≤
      amp d (p.1 t) j*(2*capWeight q R (waveRadius d k)*r*
        amp d (p.1 t) (k-j)*amp d (p.1 t) k) := by
  let u := p.1 t
  have hm := cap_nonneg q hR (waveRadius_nonneg d k)
  have H := norm_inner_le_norm (forceTerm d u k j) (torusFourier d u k)
  have B := mul_le_mul_of_nonneg_right bound (norm_nonneg (torusFourier d u k))
  simp only [weightedAbs,transfer,Prod.fst,Prod.snd,norm_mul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ capWeight q R (waveRadius d k)*
        (2*(‖forceTerm d u k j‖*‖torusFourier d u k‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by norm_num)) hm
    _ ≤ capWeight q R (waveRadius d k)*
        (2*(r*(‖torusFourier d u j‖*‖torusFourier d u (k-j)‖)*
          ‖torusFourier d u k‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B (by norm_num)) hm
    _ = _ := by
      simp only [u,path_amp_eq_norm p ht]
      ring

theorem advTerm_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (x : Pair d) :
    weightedAbs d q R (p.1 t) x ≤ advTerm d q R (p.1 t) x.2 x.1 := by
  rcases x with ⟨k,j⟩
  exact weightedAbs_bound p q hR ht k j (waveRadius d (k-j))
    (forceTerm_advective_bound p ht k j)

theorem diffTerm_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (x : Pair d) :
    weightedAbs d q R (p.1 t) x ≤ diffTerm d q R (p.1 t) (x.1-x.2) x.1 := by
  rcases x with ⟨k,j⟩
  have H := weightedAbs_bound p q hR ht k j (waveRadius d (k-j))
    (forceTerm_advective_bound p ht k j)
  apply H.trans_eq
  unfold diffTerm
  simp only [Prod.fst,Prod.snd,sub_sub_cancel]
  ring

theorem outTerm_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {t : ℝ} (ht : 0 ≤ t) (x : Pair d) :
    weightedAbs d q R (p.1 t) x ≤ outTerm d q R (p.1 t) x.1 x.2 := by
  rcases x with ⟨k,j⟩
  have H := weightedAbs_bound p q hR ht k j (waveRadius d k)
    (forceTerm_bound d (p.1 t) k j)
  apply H.trans_eq
  unfold outTerm
  simp only [Prod.fst,Prod.snd]
  ring

/-- Reindex any finite selection of a low slot into a finite rectangle.
The unused entries are nonnegative, so extending the rectangle costs
only the already proved finite majorant. -/
theorem low_slot_sum {α β : Type*} (P : Finset β) (J F : Finset α)
    (e : β ↪ α × α) (g : β → ℝ) (G : α → α → ℝ)
    (C : β → Prop) [DecidablePred C]
    (maps : ∀ x ∈ P,C x → e x ∈ J ×ˢ F)
    (bound : ∀ x ∈ P,C x → g x ≤ G (e x).1 (e x).2)
    (nonneg : ∀ j k,0 ≤ G j k) :
    (∑ x ∈ P, if C x then g x else 0) ≤ ∑ j ∈ J,∑ k ∈ F,G j k := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ x ∈ P.filter C,G (e x).1 (e x).2 :=
      Finset.sum_le_sum (fun x hx =>
        bound x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    _ = ∑ x ∈ (P.filter C).map e,G x.1 x.2 := by
      rw [Finset.sum_map]
    _ ≤ ∑ x ∈ J ×ˢ F,G x.1 x.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => nonneg x.1 x.2)
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact maps y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
    _ = _ := Finset.sum_product _ _ _

def diffSlots (d : ℕ) : Pair d ↪ Pair d where
  toFun x := (x.1-x.2,x.1)
  inj' := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change x.1-x.2=y.1-y.2 at h₁
    change x.1=y.1 at h₂
    exact Prod.ext h₂ (by rw [h₂] at h₁; exact sub_left_inj.mp h₁)

/-- The original capped-weight absolute sum on an arbitrary finite
mixed set is bounded by the three low-slot rectangles. Overlap of the
low predicates is harmless, since all majorants are nonnegative. -/
theorem finite_mixed_weight_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t)
    (hD : HasSum (dissMode d q R (p.1 t)) D)
    (J : Finset (Lattice d)) (low : ∀ j,j ∈ J ↔ waveRadius d j ≤ K)
    (P : Finset (Pair d)) :
    (∑ x ∈ P, if mixedRegion d K x then weightedAbs d q R (p.1 t) x else 0) ≤
      4*(1+K)^(q+1)*(∑ j ∈ J,amp d (p.1 t) j)*D := by
  classical
  let u := p.1 t
  let F := P.image Prod.fst ∪ P.image Prod.snd
  let g := weightedAbs d q R u
  let A (x : Pair d) := waveRadius d x.2 ≤ K
  let B (x : Pair d) := waveRadius d (x.1-x.2) ≤ K
  let C (x : Pair d) := waveRadius d x.1 ≤ K
  have hR0 := zero_le_one.trans hR
  have hA := low_slot_sum P J F (Equiv.prodComm _ _).toEmbedding g
    (advTerm d q R u) A
    (fun x hx h => Finset.mem_product.mpr ⟨(low x.2).mpr h,
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hx))⟩)
    (fun x _ _ => advTerm_bound p q hR0 ht x)
    (advTerm_nonneg d q hR0 u)
  have hB := low_slot_sum P J F (diffSlots d) g (diffTerm d q R u) B
    (fun x hx h => Finset.mem_product.mpr ⟨(low (x.1-x.2)).mpr h,
      Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hx))⟩)
    (fun x _ _ => diffTerm_bound p q hR0 ht x)
    (diffTerm_nonneg d q hR0 u)
  have hC := low_slot_sum P J F (Function.Embedding.refl _) g (outTerm d q R u) C
    (fun x hx h => Finset.mem_product.mpr ⟨(low x.1).mpr h,
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hx))⟩)
    (fun x _ _ => outTerm_bound p q hR0 ht x)
    (outTerm_nonneg d q hR0 u)
  have hpoint (x : Pair d) :
      (if mixedRegion d K x then g x else 0) ≤
        (if A x then g x else 0)+(if B x then g x else 0)+(if C x then g x else 0) := by
    have hn := weightedAbs_nonneg d q hR0 u x
    change (if A x ∨ B x ∨ C x then g x else 0) ≤ _
    by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;>
      simp [ha,hb,hc] <;> linarith only [hn]
  have hsum := Finset.sum_le_sum (s:=P) (fun x _ => hpoint x)
  simp only [Finset.sum_add_distrib] at hsum
  have H := hsum.trans (add_le_add (add_le_add hA hB) hC)
  have hjoin :
      (∑ j ∈ J,∑ k ∈ F,advTerm d q R u j k)+
      (∑ j ∈ J,∑ k ∈ F,diffTerm d q R u j k)+
      (∑ j ∈ J,∑ k ∈ F,outTerm d q R u j k)=mixedMajorant d q R u J F := by
    unfold mixedMajorant advMajorant diffMajorant outMajorant advTerm diffTerm outTerm
    simp only [Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  rw [hjoin] at H
  exact H.trans (mixedMajorant_bound d q hR hK u hD J F (fun j hj => (low j).mp hj))

/-- The absolute cap-difference summands are dominated by the average
of the two weighted absolute transfers. The second is the reindexed
first on the invariant mixed region. -/
theorem mixedCapWork_bound {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R K D : ℝ}
    (hR : 1 ≤ R) (hK : 1 ≤ K) {t : ℝ} (ht : 0 ≤ t)
    (hD : HasSum (dissMode d q R (p.1 t)) D)
    (J : Finset (Lattice d)) (low : ∀ j,j ∈ J ↔ waveRadius d j ≤ K) :
    ‖mixedCapWork d q R K (p.1 t)‖ ≤
      4*(1+K)^(q+1)*(∑ j ∈ J,amp d (p.1 t) j)*D := by
  classical
  let u := p.1 t
  let τ := swapTriad d
  let f (x : Pair d) := if mixedRegion d K x then capDifference d q R u x else 0
  let g (x : Pair d) := if mixedRegion d K x then weightedAbs d q R u x else 0
  let C := 4*(1+K)^(q+1)*(∑ j ∈ J,amp d u j)*D
  have hR0 := zero_le_one.trans hR
  have hg (P : Finset (Pair d)) : (∑ x ∈ P,g x) ≤ C :=
    finite_mixed_weight_bound p q hR hK ht hD J low P
  have hpoint (x : Pair d) : ‖f x‖ ≤ (1/2:ℝ)*(g x+g (τ x)) := by
    by_cases hx : mixedRegion d K x
    · have hy := (mixedRegion_swap d K x).mpr hx
      simp only [f,g,hx,hy,if_true,capDifference,weightedAbs,
        norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      have hs : transfer d u (τ x)= -transfer d u x := transfer_swap p ht x
      rw [hs,norm_neg]
      change (1/2:ℝ)*‖capWeight q R (waveRadius d x.1)-
          capWeight q R (waveRadius d (x.1-x.2))‖*‖transfer d u x‖ ≤ _
      have h := norm_sub_le (capWeight q R (waveRadius d x.1))
        (capWeight q R (waveRadius d (x.1-x.2)))
      rw [Real.norm_of_nonneg (cap_nonneg q hR0 (waveRadius_nonneg d x.1)),
        Real.norm_of_nonneg (cap_nonneg q hR0 (waveRadius_nonneg d (x.1-x.2)))] at h
      have H := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (norm_nonneg (transfer d u x)))
        (by norm_num : (0:ℝ)≤1/2)
      exact (by change _ ≤ (1/2:ℝ)*
        (capWeight q R (waveRadius d x.1)*‖transfer d u x‖+
          capWeight q R (waveRadius d (x.1-x.2))*‖transfer d u x‖)
                linarith only [H])
    · have hy : ¬mixedRegion d K (τ x) := fun h => hx ((mixedRegion_swap d K x).mp h)
      simp [f,g,hx,hy]
  have hfinite (P : Finset (Pair d)) : (∑ x ∈ P,‖f x‖) ≤ C := by
    have H := Finset.sum_le_sum (s:=P) (fun x _ => hpoint x)
    rw [← Finset.mul_sum,Finset.sum_add_distrib] at H
    have H' : (∑ x ∈ P,g (τ x)) ≤ C := by
      rw [← Finset.sum_map P τ.toEmbedding g]
      exact hg (P.map τ.toEmbedding)
    linarith only [H,hg P,H']
  have ha : Summable (fun x => ‖f x‖) := summable_of_sum_le (fun _ => norm_nonneg _) hfinite
  change ‖∑' x,f x‖ ≤ C
  exact (norm_tsum_le_tsum_norm ha).trans (hasSum_le_of_sum_le ha.hasSum hfinite)

/-- A fixed finite low band becomes uniformly absorbable at late time.
No lattice cardinal asymptotics are needed for this version. -/
theorem fixed_band_uniform_absorption {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (hν : 0 < ν) (q : ℕ) {K θ : ℝ} (hK : 1 ≤ K) (hθ : 0 < θ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (p : LHPath (periodic d) ν a) (t R D : ℝ),
      S ≤ t → 1 ≤ R → HasSum (dissMode d q R (p.1 t)) D →
      ‖mixedCapWork d q R K (p.1 t)‖ ≤ θ*ν*D := by
  obtain ⟨J,low⟩ := exists_low_set d K
  let C : ℝ := 4*(1+K)^(q+1)*(J.card:ℝ)
  let δ : ℝ := θ*ν/(C+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S,hS,kinetic⟩ := uniform_kinetic_depletion hν a (δ^2) (by positivity)
  refine ⟨S,hS,?_⟩
  intro p t R D ht hR hD
  have ht0 := hS.le.trans ht
  have hd : 0 ≤ D := by
    simpa using sum_le_hasSum (∅ : Finset (Lattice d))
      (fun j _ => capMode_nonneg d q 2 (zero_le_one.trans hR) (p.1 t) j) hD
  have hnorm : ‖p.1 t‖ ≤ δ :=
    le_of_sq_le_sq (kinetic p t ht) hδ.le
  have hL : (∑ j ∈ J,amp d (p.1 t) j) ≤ (J.card:ℝ)*δ := calc
    _ ≤ ∑ j ∈ J,δ := Finset.sum_le_sum (fun j _ => by
      rw [path_amp_eq_norm p ht0]
      exact (modal_bound d (p.1 t) j).trans hnorm)
    _ = _ := by simp
  have hcoef : C*δ ≤ θ*ν := by
    have H : (C+1)*δ=θ*ν := by
      dsimp [δ]
      field_simp [show C+1 ≠ 0 by positivity] <;> ring
    linarith only [H,hδ.le]
  calc
    _ ≤ 4*(1+K)^(q+1)*(∑ j ∈ J,amp d (p.1 t) j)*D :=
      mixedCapWork_bound p q hR hK ht0 hD J low
    _ ≤ C*δ*D := by
      dsimp only [C]
      have H := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4*(1+K)^(q+1) by positivity)
      exact mul_le_mul_of_nonneg_right (H.trans_eq (by ring)) hd
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hd

#check @finite_mixed_weight_bound
#check @mixedCapWork_bound
#check @fixed_band_uniform_absorption

end
end AttackOnStokes.Bridges.O2PeriodicMixedWork
