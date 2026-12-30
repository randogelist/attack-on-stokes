import NOWHERE_DENSE_SPECTRAL_SET.TernaryRepairCertificate

/-! A compressed 16-state common-spectrum chain (15 transitions).
Unlike pairwise-disjoint packing, the states may overlap, but an
erased site never returns. Any two states separated by four or more
transitions are disjoint. The finite spectral lift is constructive.
This is not a uniform arbitrary-depth certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
noncomputable section

namespace NowhereDenseSpectralNative

open scoped BigOperators
open Complex Polynomial

def delayChainRow : Fin 16 → Fin 6 → SeedPoint :=
  ![
  ![![0,0,0,0],![1,0,0,0],![0,1,0,0],![0,0,1,0],![0,0,0,1],![2,2,2,2]],
  ![![0,0,1,0],![0,0,0,1],![0,0,1,1],![2,0,1,1],![0,2,1,1],![1,1,2,2]],
  ![![2,1,0,0],![0,0,1,1],![0,2,1,1],![1,2,1,1],![0,2,2,1],![0,2,1,2]],
  ![![1,1,2,0],![0,0,1,1],![0,0,0,2],![0,0,1,2],![2,0,1,2],![0,2,1,2]],
  ![![2,2,0,0],![0,0,1,1],![1,0,1,1],![0,1,1,1],![0,0,2,1],![0,0,1,2]],
  ![![1,1,0,0],![0,0,2,1],![0,0,1,2],![0,0,2,2],![2,0,2,2],![0,2,2,2]],
  ![![0,2,2,0],![2,1,1,1],![0,2,0,2],![0,0,2,2],![0,2,2,2],![1,2,2,2]],
  ![![1,0,1,0],![0,2,0,1],![0,1,0,2],![0,2,0,2],![2,2,0,2],![0,2,2,2]],
  ![![1,2,0,0],![0,1,2,1],![1,0,0,2],![1,2,0,2],![2,2,0,2],![1,2,1,2]],
  ![![1,2,0,0],![1,1,1,0],![0,2,1,0],![1,2,1,0],![2,0,2,1],![1,2,1,2]],
  ![![0,2,1,0],![1,0,0,1],![1,0,2,1],![2,0,2,1],![1,1,2,1],![1,0,2,2]],
  ![![2,0,0,0],![1,0,0,1],![2,0,0,1],![2,2,0,1],![2,0,2,1],![0,1,1,2]],
  ![![2,1,1,0],![1,0,0,1],![0,1,1,2],![2,1,1,2],![2,2,1,2],![2,1,2,2]],
  ![![2,2,2,0],![1,1,1,1],![1,1,0,2],![1,0,1,2],![0,1,1,2],![1,1,1,2]],
  ![![0,0,2,0],![1,1,0,1],![2,1,0,1],![1,2,0,1],![1,1,1,1],![1,1,0,2]],
  ![![0,1,1,0],![0,0,2,0],![0,1,2,0],![2,1,2,0],![1,2,0,1],![0,1,2,2]]
  ]

def delayChainTernary (s : Fin 16) : Finset SeedPoint :=
  Finset.univ.image (delayChainRow s)

def delayChainState (s : Fin 16) : Finset (GridIndex 4) :=
  prefixSites (delayChainTernary s)

theorem NDS_delayChain_card : ∀ s : Fin 16, (delayChainState s).card = 6 := by decide

theorem NDS_delayChain_histogram :
    ∀ s : Fin 16, ∀ i j : Fin 6, i ≠ j → ∀ r : Fin 3,
      ( (delayChainState s).filter (fun a =>
        gridExponent 3 a (prefixDecode (seedLrow i))
          (prefixDecode (seedLrow j)) % 3 = r.val)).card = 2 := by decide

/-- An erased coarse site is never admitted at a later state. -/
theorem NDS_delayChain_no_reentry :
    ∀ i : Fin 15, ∀ j : Fin 16, i.val < j.val →
      Disjoint (delayChainState i.castSucc \ delayChainState i.succ)
        (delayChainState j) := by decide

/-- Every coarse site can be excluded within at most four more state
increments. This permits delayed instead of immediate hole deadlines. -/
theorem NDS_delayChain_four_apart :
    ∀ i j : Fin 16, i.val + 4 ≤ j.val →
      Disjoint (delayChainState i) (delayChainState j) := by decide

/-- At every switch at least one of the six sites is retained, and
at most two are retained. The deletion cost is four or five cells. -/
theorem NDS_delayChain_overlap :
    ∀ i : Fin 15,
      1 ≤ (delayChainState i.castSucc ∩ delayChainState i.succ).card ∧
      (delayChainState i.castSucc ∩ delayChainState i.succ).card ≤ 2 := by decide

theorem NDS_delayChain_state_spectral (s : Fin 16) :
    gridCyclotomicPair 3 (delayChainState s) seedL := by
  have hc := NDS_delayChain_card s
  refine ⟨by decide,?_,?_,by rw [hc]; decide,hc.trans NDS_seedL_card.symm,?_⟩
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro a ha i
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
    exact (b i).isLt
  · intro l hl l' hl' hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    have hp : IsPrimitiveRoot (gridRoot 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
    rw [cyclotomic_eq_minpoly_rat hp (by decide),minpoly.dvd_iff]
    apply NDS_ternary_mask_zero_of_hist
    exact NDS_delayChain_histogram s i j (fun h => hne (by rw [h]))

def delayModulus : ℕ → ℕ
  | 0 => 3
  | n+1 => 2 * delayModulus n

def delaySpectrum : ℕ → Finset (GridIndex 4)
  | 0 => seedL
  | n+1 => switchSpectrum (k := 2) (delayModulus n) (delaySpectrum n)

def delayLift : ℕ → ℕ → Finset (GridIndex 4)
  | 0,s => delayChainState ⟨s % 16,Nat.mod_lt _ (by decide)⟩
  | n+1,s => switchCarrier (k := 2)
      (fun b => delayLift n (s + if b = (fun _ => 0) then 1 else 0))

theorem NDS_delayModulus_pos (n : ℕ) : 0 < delayModulus n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by decide) ih

theorem NDS_delayModulus_eq (n : ℕ) : delayModulus n = 3 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [delayModulus,ih,pow_succ]
    ring

/-- The exponentially large finite grids are genuine spectral pairs
by induction over the shared-spectrum fibers, not enumerated arrays. -/
theorem NDS_delayLift_spectral :
    ∀ n s : ℕ, s+n ≤ 15 →
      gridCyclotomicPair (delayModulus n) (delayLift n s) (delaySpectrum n) := by
  intro n
  induction n with
  | zero =>
    intro s _
    exact NDS_delayChain_state_spectral _
  | succ n ih =>
    intro s hs
    change gridCyclotomicPair (2 * delayModulus n)
      (switchCarrier (k := 2) (fun b => delayLift n
        (s + if b = (fun _ => 0) then 1 else 0)))
      (switchSpectrum (k := 2) (delayModulus n) (delaySpectrum n))
    apply NDS_gridCyclotomic_fiberSwitch (NDS_delayModulus_pos n) (by decide)
    intro b
    apply ih
    split <;> omega

/-- The actual compressed depth-15 carrier has its complete
cyclotomic spectrum, without materializing its 6*16^15 sites. -/
theorem NDS_delayLift_depth15 :
    gridCyclotomicPair 98304 (delayLift 15 0) (delaySpectrum 15) := by
  exact NDS_delayLift_spectral 15 0 (by decide)

#print axioms NDS_delayChain_no_reentry
#print axioms NDS_delayChain_four_apart
#print axioms NDS_delayChain_overlap
#print axioms NDS_delayChain_state_spectral
#print axioms NDS_delayLift_spectral
#print axioms NDS_delayLift_depth15

end NowhereDenseSpectralNative
