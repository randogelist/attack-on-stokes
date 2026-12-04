import Spine.Bridges.O2PeriodicShellInjection

/-!
# O2: dyadic signed injection admission receiver

Every finite physical frequency set lies in finitely many disjoint
dyadic shells, except the omitted zero mode. The preceding finite
shell budget supplies an upper bound uniform over those sets. The
existing nonnegative-charge and common-horizon essential-infimum
receivers then give the actual periodic Hilbert admission.

The single nonlinear premise is a uniformly small positive signed
shell-injection budget on path-dependent late windows. This premise
is not derived from energy control. This is uncompiled source.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicShellAdmission

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticDecay O2PeriodicLateWindow
open O2PeriodicKineticDefect O2PeriodicWindowBalance O2PeriodicShellInjection

noncomputable section

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

theorem finite_shell_cover (d : ℕ) (F : Finset (Lattice d)) :
    ∃ I : Finset ℕ, ∀ k ∈ F, k ≠ 0 → k ∈ I.biUnion (shell d) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | insert k F hk ih =>
      obtain ⟨I,hI⟩ := ih
      by_cases hz : k=0
      · refine ⟨I,?_⟩
        intro j hj hj0
        rcases Finset.mem_insert.mp hj with h | h
        · exact False.elim (hj0 (h.trans hz))
        · exact hI j h hj0
      · obtain ⟨n,hn⟩ := shell_cover d k hz
        refine ⟨insert n I,?_⟩
        intro j hj hj0
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact Finset.mem_biUnion.mpr ⟨n,Finset.mem_insert_self _ _,hn⟩
        · obtain ⟨m,hm,hs⟩ := Finset.mem_biUnion.mp (hI j h hj0)
          exact Finset.mem_biUnion.mpr ⟨m,Finset.mem_insert_of_mem hm,hs⟩

theorem shell_compare (d q : ℕ) (n : ℕ)
    (u : Field (periodic d)) :
    finiteSq d (q+2) (shell d n) u ≤
      (2:ℝ)^q*(scale q n*finiteSq d 2 (shell d n) u) := by
  classical
  unfold finiteSq
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  by_cases hz : k=0
  · simp [modeSq,hz]
  · have H := (mem_shell d n k).mp hk
    have hr : waveRadius d k ≤ 2*radius n := by
      have K := H.2.le
      simpa [radius,pow_succ,mul_comm] using K
    have hp := pow_le_pow_left₀ (waveRadius_nonneg d k) hr q
    rw [mul_pow] at hp
    simp only [modeSq,hz,if_false,pow_add,scale]
    have K := mul_le_mul_of_nonneg_right hp
      (mul_nonneg (sq_nonneg (waveRadius d k)) (sq_nonneg ‖torusFourier d u k‖))
    convert K using 1 <;> ring

/-- The nonzero frequency convention permits arbitrary finite cutoffs,
including the zero mode. -/
theorem finite_cutoff_shell_compare (d q : ℕ)
    (F : Finset (Lattice d)) (I : Finset ℕ)
    (cover : ∀ k ∈ F,k ≠ 0 → k ∈ I.biUnion (shell d))
    (u : Field (periodic d)) :
    finiteSq d (q+2) F u ≤
      (2:ℝ)^q*(∑ n ∈ I,scale q n*finiteSq d 2 (shell d n) u) := by
  classical
  let G := I.biUnion (shell d)
  let F' := F.filter (fun k => k ≠ 0)
  have he : finiteSq d (q+2) F' u=finiteSq d (q+2) F u := by
    unfold F' finiteSq
    apply Finset.sum_filter_of_ne
    intro k _ h
    intro hz
    exact h (by simp [modeSq,hz])
  have sub : F' ⊆ G := by
    intro k hk
    exact cover k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2
  have hd : Set.PairwiseDisjoint (↑I : Set ℕ) (shell d) :=
    fun i _ j _ hij => shell_disjoint d hij
  calc
    _ = finiteSq d (q+2) F' u := he.symm
    _ ≤ finiteSq d (q+2) G u := finiteSq_mono d (q+2) sub u
    _ = ∑ n ∈ I,finiteSq d (q+2) (shell d n) u := by
      unfold G finiteSq
      exact Finset.sum_biUnion hd
    _ ≤ ∑ n ∈ I,(2:ℝ)^q*(scale q n*finiteSq d 2 (shell d n) u) :=
      Finset.sum_le_sum (fun n _ => shell_compare d q n u)
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Uniform finite shell budgets control every finite critical
cutoff on the final half-window. -/
theorem shell_late_finite (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (q : ℕ) {S κ ε b : ℝ} (hS : 0 ≤ S)
    (kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ)
    (work : ∀ I : Finset ℕ, (∑ n ∈ I,scale q n*max 0 (shellJ p q S n)) ≤ ε)
    (error : (2:ℝ)^q*(weightError q ν 1*κ+ε) ≤ ν*halfWeight q*(b/2))
    (F : Finset (Lattice d)) :
    (∫ t in lateWindow S,finiteSq d (q+2) F (p.1 t)) ≤ b/2 := by
  classical
  obtain ⟨I,cover⟩ := finite_shell_cover d F
  have hsub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  let v (n : ℕ) (t : ℝ) :=
    weight q S t*finiteSq d 2 (shell d n) (p.1 t)
  have hi (n : ℕ) : IntegrableOn (v n) (window S) :=
    ((weight_continuous q S).continuousOn.mul
      ((finiteSq_continuous p 2 (shell d n)).mono hsub)).integrableOn_Icc
  have hf : IntegrableOn
      (fun t => ∑ n ∈ I,scale q n*v n t) (window S) :=
    integrable_finsetSum I (fun n _ => (hi n).const_mul (scale q n))
  have C := native_window_balance d q ν hν a p S hS
  have H : weightedV d q S F p.1 ≤
      (2:ℝ)^q*(∑ n ∈ I,scale q n*shellV p q S n) := by
    have dom : ∀ᵐ t ∂volume.restrict (window S),
        weight q S t*finiteSq d (q+2) F (p.1 t) ≤
          (2:ℝ)^q*(∑ n ∈ I,scale q n*v n t) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
        with t ht
      have hw : 0 ≤ weight q S t := by
        unfold weight momentWeight
        exact pow_nonneg (div_nonneg (sub_nonneg.mpr ht.1) zero_le_one) _
      have B := mul_le_mul_of_nonneg_left
        (finite_cutoff_shell_compare d q F I cover (p.1 t)) hw
      calc
        _ ≤ weight q S t*((2:ℝ)^q*
            (∑ n ∈ I,scale q n*finiteSq d 2 (shell d n) (p.1 t))) := B
        _ = _ := by
          unfold v
          rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
    have B := integral_mono_ae (C.weightedIntegrable F) (hf.const_mul ((2:ℝ)^q)) dom
    rw [integral_const_mul,integral_finsetSum I (fun n _ => (hi n).const_mul (scale q n))] at B
    simp only [integral_const_mul] at B
    exact B
  have B := finite_shell_budget p hν q I hS kinetic
  have hpos : 0 ≤ ∑ n ∈ I,scale q n*finiteSq d 0 (shell d n) (p.1 (S+1)) :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (by unfold scale; positivity)
      (finiteSq_nonneg d 0 (shell d n) (p.1 (S+1))))
  have hB : ν*(∑ n ∈ I,scale q n*shellV p q S n) ≤
      weightError q ν 1*κ+ε := by
    linarith only [B,hpos,work I]
  have hνhalf : 0 < ν*halfWeight q := mul_pos hν (by unfold halfWeight; positivity)
  apply le_of_mul_le_mul_left _ hνhalf
  calc
    _ = ν*(halfWeight q*(∫ t in lateWindow S,finiteSq d (q+2) F (p.1 t))) := by ring
    _ ≤ ν*weightedV d q S F p.1 :=
      mul_le_mul_of_nonneg_left (late_le_weighted C F) hν.le
    _ ≤ ν*((2:ℝ)^q*(∑ n ∈ I,scale q n*shellV p q S n)) :=
      mul_le_mul_of_nonneg_left H hν.le
    _ = (2:ℝ)^q*(ν*(∑ n ∈ I,scale q n*shellV p q S n)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hB (by positivity)).trans error

/-- Open analytical input. The windows are chosen once per path and
must have a common horizon independent of the path. The finite-shell
budget must hold on every finite set of shell indices on that window. -/
def SignedInjectionDepletion (d q : ℕ) (ν : ℝ) : Prop :=
  ∀ a : Field (periodic d),Admissible (periodic d) a →
    ∀ ε S₀ : ℝ,0 < ε → 0 < S₀ →
      ∃ H : ℝ,S₀+1 ≤ H ∧
        ∀ p : LHPath (periodic d) ν a,
          ∃ S : ℝ,S₀ ≤ S ∧ S+1 ≤ H ∧
            ∀ I : Finset ℕ, (∑ n ∈ I,scale q n*max 0 (shellJ p q S n)) ≤ ε

theorem O2_PERIODIC_ADMISSION_OF_SIGNED_INJECTION_DEPLETION
    (d : ℕ) (hd : 4 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (depletion : SignedInjectionDepletion d (d-4) ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  intro a ha
  let q := d-4
  let b : ℝ := (ν/(2*D))^2/2
  let C := weightError q ν 1
  let A := ν*halfWeight q*(b/2)/(2:ℝ)^q
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C,weightError]; positivity
  have hA : 0 < A := by dsimp [A,halfWeight]; positivity
  let κ := A/(2*C)
  let ε := A/2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : C*κ+ε=A := by dsimp [κ,ε]; field_simp [hC.ne'] <;> ring
  have herror : (2:ℝ)^q*(C*κ+ε) ≤ ν*halfWeight q*(b/2) := by
    rw [he]
    dsimp [A]
    apply le_of_eq
    field_simp <;> ring
  obtain ⟨S₀,hS₀,kin⟩ := uniform_kinetic_depletion hν a κ hκ
  obtain ⟨H,hH,windows⟩ := depletion a ha ε S₀ hε hS₀
  have full : ∀ p : LHPath (periodic d) ν a,∃ S : ℝ,0 ≤ S ∧ S+1 ≤ H ∧
      (∫⁻ t in lateWindow S,torusSq d (q+2) (p.1 t)) ≤ ENNReal.ofReal (b/2) := by
    intro p
    obtain ⟨S,hS,hSH,work⟩ := windows p
    have hS0 := hS₀.le.trans hS
    have K : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ :=
      fun t ht => kin p t (hS.trans ht.1)
    have Cw := native_window_balance d q ν hν a p S hS0
    exact ⟨S,hS0,hSH,full_window_cap p.1 (lateWindow S) (b/2)
      (fun F => (Cw.criticalIntegrable F).mono_set (late_subset S))
      (shell_late_finite p hν q hS0 K work herror)⟩
  have hm : q+2=d-2 := by dsimp [q]; omega
  rw [hm] at full
  have hsmall : ENNReal.ofReal b < criticalThreshold D ν := by
    unfold criticalThreshold
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change (ν/(2*D))^2/2 < _
    nlinarith only [show 0 < (ν/(2*D))^2 by positivity]
  exact ⟨H,by linarith,(Q_le_of_path_windows hb.le full).trans_lt hsmall⟩

#check @finite_cutoff_shell_compare
#check @shell_late_finite
#check @O2_PERIODIC_ADMISSION_OF_SIGNED_INJECTION_DEPLETION

end
end AttackOnStokes.Bridges.O2PeriodicShellAdmission
