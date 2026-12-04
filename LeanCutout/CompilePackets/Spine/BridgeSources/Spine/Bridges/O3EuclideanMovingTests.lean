import Spine.Bridges.O3DecodedJetTrajectory

/-!
# O3.4: Euclidean compact moving-reference tests

Assemble the native weighted compact core, finite-rank time
approximation, physical jet readout and momentum-work convergence.

For a positive-time C¹ normalized Bessel trajectory, no further
spatial density, spatial jet identity, or convergence of integrated
momentum work is needed as a premise. The reference's realization
as that trajectory remains an independent graph-level obligation.

Candidate source; native compilation is pending.
-/
namespace AttackOnStokes.Bridges.O3EuclideanMovingTests

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace SchwartzMap LineDeriv
open D3_QFB.EnergyPath
open O3EuclideanCurlCore O3WeightedCompactCore O3BesselJetReadout
open O3DecodedJetTrajectory O3WindowWorkConvergence
open O3FiniteRankTests

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem schwartz_mem {d : ℕ} (f : RTest d) :
    MemLp (fun x => f x) 2 volume :=
  (Lp.memLp (f.toLp 2 volume)).ae_eq (f.coeFn_toLp 2 volume)

/-- A single genuine compact solenoidal spacetime test approximates
all four physical jets on any closed positive time window. -/
theorem one_window_test (d : ℕ) (hd : 0<d) (q dq : ℝ → Sol d)
    (reg : PositiveC1 d q dq) {s T : ℝ} (hs : 0<s) (hT : s≤T)
    {eps : ℝ} (heps : 0<eps) :
    ∃ phi : Velocity (d:=d) (Ω:=Vec d),
      weakTest (euclidean d) phi ∧
      ∀ t∈Icc s T,Slice (euclidean d) phi t ∧
        SmallError (euclidean d) phi (decoded d q) t eps := by
  obtain ⟨C,hC,H⟩ := native_jet_errors d hd
  let L : ℝ := 4+3*(T-s)
  have hL : 0<L := by dsimp [L]; linarith
  let e : ℝ := eps/(C*L)
  have he : 0<e := div_pos heps (mul_pos hC hL)
  have eq : C*e*L=eps := by
    dsimp [e]
    field_simp [hC.ne',hL.ne'] <;> ring
  have E0 : C*(e*(1+3*(T-s)))≤eps := by
    calc
      _ = C*e*(1+3*(T-s)) := by ring
      _ ≤ C*e*L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith)
        (mul_nonneg hC.le he.le)
      _ = eps := eq
  have E1 : C*(3*e)≤eps := by
    calc
      _ = C*e*3 := by ring
      _ ≤ C*e*L := mul_le_mul_of_nonneg_left (by dsimp [L]; linarith)
        (mul_nonneg hC.le he.le)
      _ = eps := eq
  obtain ⟨m,f,c,hc,hval,hrate⟩ := rank_lift d hd q dq reg hs hT he
  let F (t : ℝ) : RTest d := ∑ j,c j t • (f j).val
  let D (t : ℝ) : RTest d := ∑ j,deriv (c j) t • (f j).val
  let z (j : Option (Fin m)) (x : Vec d) := (f j).val x
  have tests (j : Option (Fin m)) := native_test (f j)
  obtain ⟨phi,hphi,win⟩ := compact_window (euclidean d) c z hc
    (fun j => (tests j).1) (fun j => (tests j).2) hs hT
  refine ⟨phi,hphi,?_⟩
  intro t ht
  have vEq : phi t=fun x => F t x := by
    rw [(win t ht).1]
    funext x
    simp [F,finiteField,z,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
  have tEq : timeJet phi t=fun x => D t x := by
    rw [(win t ht).2.1]
    funext x
    rw [finite_timeJet c z hc]
    simp [D,z,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
  have xEq (i : Fin d) : spaceJet (euclidean d) phi t i =
      fun x => realJet (some i) (F t) x := by
    unfold spaceJet
    rw [vEq]
    exact (funext (realJet_dx i (F t))).symm
  have refDt : timeJet (decoded d q) t =
      fun x => realPoint d none x (dq t).val :=
    funext (decoded_dt d q dq (reg.derivative t (hs.trans_le ht.1)))
  have refDx (i : Fin d) : spaceJet (euclidean d) (decoded d q) t i =
      fun x => realPoint d (some i) x (q t).val :=
    funext (decoded_dx d hd (q t) i)
  have memV : MemLp (phi t) 2 volume := by
    rw [vEq]; exact schwartz_mem (F t)
  have memT : MemLp (timeJet phi t) 2 volume := by
    rw [tEq]; exact schwartz_mem (D t)
  have memX (i : Fin d) : MemLp (spaceJet (euclidean d) phi t i) 2 volume := by
    rw [xEq]; exact schwartz_mem (realJet (some i) (F t))
  obtain ⟨K,hK,bound⟩ := common_real_bound d
  have bounded : ∃ K : ℝ,0≤K ∧ ∀ i x,
      ‖spaceJet (euclidean d) phi t i x‖≤K := by
    refine ⟨K*‖normalized d (d+2) (F t)‖,by positivity,?_⟩
    intro i x
    rw [xEq,← realPoint_on_core]
    exact (bound (some i) (normalized d (d+2) (F t))).2 x
  refine ⟨⟨memV,memT,memX,bounded⟩,?_⟩
  have valueBound := mul_le_mul_of_nonneg_left (hval t ht) hC.le
  have rateBound := mul_le_mul_of_nonneg_left (hrate t ht) hC.le
  constructor
  · rw [vEq]
    change O3SerrinHolder.N volume 2 (fun x =>
      realJet none (F t) x-realPoint d none x (q t).val)≤eps
    exact (H (q t) (F t) none).2.1.trans (valueBound.trans E0)
  · rw [tEq,refDt]
    change O3SerrinHolder.N volume 2 (fun x =>
      realJet none (D t) x-realPoint d none x (dq t).val)≤eps
    exact (H (dq t) (D t) none).2.1.trans (rateBound.trans E1)
  · intro i
    rw [xEq i,refDx i]
    exact (H (q t) (F t) (some i)).2.1.trans (valueBound.trans E0)
  · intro i x
    rw [xEq i,refDx i]
    exact ((H (q t) (F t) (some i)).2.2 x).trans (valueBound.trans E0)

/-- Sequential approximation in the exact format required by the
physical momentum-work convergence theorem. -/
theorem window_sequence (d : ℕ) (hd : 0<d) (q dq : ℝ → Sol d)
    (reg : PositiveC1 d q dq) {s T : ℝ} (hs : 0<s) (hT : s≤T) :
    ∃ (phi : ℕ → Velocity (d:=d) (Ω:=Vec d)) (eps : ℕ → ℝ),
      (∀ n,weakTest (euclidean d) (phi n)) ∧
      (∀ n,0≤eps n ∧ eps n≤1) ∧ Tendsto eps atTop (𝓝 0) ∧
      (∀ t∈Icc s T,Slice (euclidean d) (decoded d q) t) ∧
      ∀ n t,t∈Icc s T → Slice (euclidean d) (phi n) t ∧
        SmallError (euclidean d) (phi n) (decoded d q) t (eps n) := by
  let eps (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have hp (n : ℕ) : 0<eps n := by dsimp [eps]; positivity
  have h1 (n : ℕ) : eps n≤1 := by
    unfold eps
    exact inv_le_one_of_one_le₀ (by positivity)
  have ex (n : ℕ) := one_window_test d hd q dq reg hs hT (hp n)
  choose phi hphi bound using ex
  have lim : Tendsto eps atTop (𝓝 0) := by
    simpa [eps,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact ⟨phi,eps,hphi,fun n => ⟨(hp n).le,h1 n⟩,lim,
    fun t ht => decoded_slice d hd q dq (reg.derivative t (hs.trans_le ht.1)),bound⟩

/-- Euclidean cross testing is now reduced to the strongly C¹ native
normalized reference and its velocity readout. The test-limit
hypothesis has been constructed rather than postulated. -/
theorem euclidean_positive_boundary_of_C1 (d : ℕ) (hd : 0<d)
    {nu : ℝ} (hnu : 0<nu) {a : Field (euclidean d)}
    {U V : ℝ → Field (euclidean d)}
    (h : Witness (euclidean d) nu a U) (v : Witness (euclidean d) nu a V)
    (q dq : ℝ → Sol d) (reg : PositiveC1 d q dq)
    (rep : ∀ t,0<t → (fun x => V t x)=ᵐ[volume] decoded d q t) :
    O3CrossBoundaryLimit.PositiveBoundary (euclidean d) h v (decoded d q) := by
  let M := euclidean d
  letI : SFinite M.μ := by
    change SFinite (volume : Measure (Vec d))
    infer_instance
  letI : IsFiniteMeasureOnCompacts M.μ := by
    change IsFiniteMeasureOnCompacts (volume : Measure (Vec d))
    infer_instance
  have inputs := O3TestRealization.inputs_of_jets M h
    (fun _ hp => O3TestGeometry.euclidean_compactJets d hp)
  have R := O3CompactPairingBounds.regular_pairings_of_test_bounds M h hnu inputs
  exact positive_boundary_of_jet_approximation M h hnu
    (O3TestGeometry.origin M (O3TestGeometry.euclideanCover d))
    R v (decoded d q) rep (fun s T hs hT => window_sequence d hd q dq reg hs hT)

#check @one_window_test
#check @window_sequence
#check @euclidean_positive_boundary_of_C1
end
end AttackOnStokes.Bridges.O3EuclideanMovingTests
