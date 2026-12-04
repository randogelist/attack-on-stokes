import Spine.Bridges.O2PeriodicCappedAdmission
import Mathlib.Data.Nat.Find

/-!
# O2: finite dyadic positive signed injection receiver

The exact finite modal balances are regrouped into disjoint dyadic
shells. The positive part is taken only after integrating the signed
net injection into a shell. The finite shell budget is the receiving inequality for a subsequent
cofinal nonnegative-charge limit on late windows.

No full cubic energy cancellation, vanishing kinetic defect, or
critical Sobolev membership is assumed. The proof uses only finite
shell sums and the existing extended nonnegative charge receiver.

Uncompiled source candidate. The signed shell budget in d >= 5 is
still an open analytical condition, not an ordinary energy estimate.
See endpoints/O2_DYADIC_SIGNED_INJECTION.md for the on-paper derivation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicShellInjection

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Interval
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicKineticDecay
open O2PeriodicLateWindow O2PeriodicWindowBalance O2PeriodicKineticDefect
open O2PeriodicCappedEnergyCore O2PeriodicCapComplement O2PeriodicCappedAdmission

noncomputable section

def radius (n : ℕ) : ℝ := (2:ℝ)^n
def scale (q n : ℕ) : ℝ := radius n^q

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_mono {n m : ℕ} (h : n ≤ m) : radius n ≤ radius m :=
  pow_le_pow_right₀ (by norm_num) h

def shell (d n : ℕ) : Finset (Lattice d) :=
  (capCover d (radius (n+1))).filter
    (fun k => radius n ≤ waveRadius d k ∧ waveRadius d k < radius (n+1))

theorem mem_shell (d n : ℕ) (k : Lattice d) :
    k ∈ shell d n ↔ radius n ≤ waveRadius d k ∧ waveRadius d k < radius (n+1) := by
  classical
  unfold shell
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    by_contra hn
    exact (not_lt_of_ge (capCover_spec d (radius (n+1)) k hn)) h.2

theorem shell_disjoint (d : ℕ) {n m : ℕ} (h : n ≠ m) :
    Disjoint (shell d n) (shell d m) := by
  apply Finset.disjoint_left.mpr
  intro k hn hm
  have H := (mem_shell d n k).mp hn
  have K := (mem_shell d m k).mp hm
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (not_lt_of_ge ((radius_mono (Nat.succ_le_of_lt hlt)).trans K.1)) H.2
  · exact (not_lt_of_ge ((radius_mono (Nat.succ_le_of_lt hgt)).trans H.1)) K.2

theorem shell_cover (d : ℕ) (k : Lattice d) (hk : k ≠ 0) :
    ∃ n : ℕ,k ∈ shell d n := by
  classical
  have hg (n : ℕ) : (n:ℝ)+1 ≤ radius n := by
    induction n with
    | zero => norm_num [radius]
    | succ n ih =>
      rw [radius,pow_succ]
      change (↑(n+1):ℝ)+1 ≤ radius n*2
      push_cast
      linarith only [ih,show (0:ℝ)≤n by positivity]
  obtain ⟨N,hN⟩ := exists_nat_gt (waveRadius d k)
  have ex : ∃ n : ℕ,waveRadius d k < radius (n+1) :=
    ⟨N,hN.trans_le (by have H := hg (N+1); push_cast at H; linarith)⟩
  let n := Nat.find ex
  have hhi : waveRadius d k < radius (n+1) := Nat.find_spec ex
  have hlo : radius n ≤ waveRadius d k := by
    by_contra! h
    have hn : n ≠ 0 := by
      intro hz
      rw [hz] at h
      exact (not_lt_of_ge (waveRadius_one d hk)) (by simpa [radius] using h)
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have H := Nat.find_min ex (show m < Nat.find ex by change m<n; omega)
    exact H (by simpa [hm] using h)
  exact ⟨n,(mem_shell d n k).mpr ⟨hlo,hhi⟩⟩

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

def shellV (p : LHPath (periodic d) ν a) (q : ℕ) (S : ℝ) (n : ℕ) : ℝ :=
  ∫ t in window S,weight q S t*finiteSq d 2 (shell d n) (p.1 t)

def shellJ (p : LHPath (periodic d) ν a) (q : ℕ) (S : ℝ) (n : ℕ) : ℝ :=
  ∫ t in window S,weight q S t*signedWork d 0 (shell d n) (p.1 t)

def kineticCoeff (d q : ℕ) (k : Lattice d) : ℝ :=
  if k=0 then 0 else (waveRadius d k^q)⁻¹

theorem kineticCorrection (d q m : ℕ) (F : Finset (Lattice d))
    (u : Field (periodic d)) :
    finiteCorrection d (q+m) F (kineticCoeff d q) u=finiteSq d m F u := by
  classical
  unfold finiteCorrection finiteSq
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=0
  · simp [kineticCoeff,modeSq,hk]
  · have hpos : 0 < waveRadius d k := zero_lt_one.trans_le (waveRadius_one d hk)
    simp only [kineticCoeff,modeSq,hk,if_false,pow_add]
    field_simp [pow_ne_zero q hpos.ne'] <;> ring

theorem kineticWorkCorrection (d q : ℕ) (F : Finset (Lattice d))
    (u : Field (periodic d)) :
    finiteWorkCorrection d q F (kineticCoeff d q) u=signedWork d 0 F u := by
  classical
  unfold finiteWorkCorrection signedWork
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=0
  · simp [kineticCoeff,modeWork,hk]
  · have hpos : 0 < waveRadius d k := zero_lt_one.trans_le (waveRadius_one d hk)
    simp only [kineticCoeff,modeWork,hk,if_false,pow_zero,mul_one]
    field_simp [pow_ne_zero q hpos.ne'] <;> ring

theorem shell_balance (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    finiteSq d 0 (shell d n) (p.1 (S+1))+2*ν*shellV p q S n =
      (∫ t in window S,rate q S t*finiteSq d 0 (shell d n) (p.1 t))+
      shellJ p q S n := by
  have H := finite_complement_balance p hν q (shell d n) (kineticCoeff d q) hS
  simp only [← Nat.add_zero q] at H
  simp_rw [kineticCorrection,kineticWorkCorrection] at H
  exact H

private theorem win_nonneg {S : ℝ} (hS : 0 ≤ S) :
    window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1

theorem shellV_nonneg (p : LHPath (periodic d) ν a) (q n : ℕ) (S : ℝ) :
    0 ≤ shellV p q S n := by
  unfold shellV
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
    with t ht
  exact mul_nonneg (by unfold weight momentWeight; positivity [ht.1])
    (finiteSq_nonneg d 2 (shell d n) (p.1 t))

theorem shell_rate_dom (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q n : ℕ) {S t : ℝ} (ht : t ∈ window S) :
    scale q n*(rate q S t*finiteSq d 0 (shell d n) (p.1 t)) ≤
      ν*(scale q n*(weight q S t*finiteSq d 2 (shell d n) (p.1 t)))+
        weightError q ν 1*finiteSq d 0 (shell d n) (p.1 t) := by
  classical
  have hs : t-S ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold finiteSq
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  by_cases hz : k=0
  · simp [modeSq,hz]
  · have H := capped_time_absorption q hν (radius_pos n).le
        (waveRadius_nonneg d k) hs
    have hmin : capWeight q (radius n) (waveRadius d k)=scale q n :=
      min_eq_right (pow_le_pow_left₀ (radius_pos n).le ((mem_shell d n k).mp hk).1 _)
    rw [hmin] at H
    have K := mul_le_mul_of_nonneg_right H (sq_nonneg ‖torusFourier d (p.1 t) k‖)
    simp only [modeSq,hz,if_false,pow_zero,one_mul,weight,rate]
    convert K using 1 <;> ring

/-- Single-shell budget. The positive part is of the actual signed
time-integrated injection, not the integral of absolute nonlinear work. -/
theorem shell_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q n : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    scale q n*finiteSq d 0 (shell d n) (p.1 (S+1))+
      ν*(scale q n*shellV p q S n) ≤
      weightError q ν 1*(∫ t in window S,finiteSq d 0 (shell d n) (p.1 t))+
      scale q n*max 0 (shellJ p q S n) := by
  have sub := win_nonneg hS
  have hE := ((finiteSq_continuous p 0 (shell d n)).mono sub).integrableOn_Icc
  have hr := ((rate_continuous q S).continuousOn.mul
    ((finiteSq_continuous p 0 (shell d n)).mono sub)).integrableOn_Icc
  have hv := ((weight_continuous q S).continuousOn.mul
    ((finiteSq_continuous p 2 (shell d n)).mono sub)).integrableOn_Icc
  have dom : ∀ᵐ t ∂volume.restrict (window S),
      scale q n*(rate q S t*finiteSq d 0 (shell d n) (p.1 t)) ≤
        ν*(scale q n*(weight q S t*finiteSq d 2 (shell d n) (p.1 t)))+
        weightError q ν 1*finiteSq d 0 (shell d n) (p.1 t) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    exact shell_rate_dom p hν q n ht
  have H := integral_mono_ae (hr.const_mul (scale q n))
    (((hv.const_mul (scale q n)).const_mul ν).add (hE.const_mul _)) dom
  rw [integral_add ((hv.const_mul (scale q n)).const_mul ν) (hE.const_mul _)] at H
  simp only [integral_const_mul] at H
  change scale q n*(∫ t in window S,rate q S t*finiteSq d 0 (shell d n) (p.1 t)) ≤
    ν*(scale q n*shellV p q S n)+_ at H
  have B := congrArg (fun x : ℝ => scale q n*x) (shell_balance p hν q n hS)
  have P := mul_le_mul_of_nonneg_left (le_max_right 0 (shellJ p q S n))
    (show 0 ≤ scale q n by unfold scale; positivity)
  linarith only [H,B,P]

/-- A finite collection of disjoint shells spends only the original
kinetic integral once, rather than one kinetic error per shell. -/
theorem finite_shell_budget (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (I : Finset ℕ) {S κ : ℝ} (hS : 0 ≤ S)
    (kinetic : ∀ t ∈ window S,‖p.1 t‖^2 ≤ κ) :
    (∑ n ∈ I,scale q n*finiteSq d 0 (shell d n) (p.1 (S+1)))+
      ν*(∑ n ∈ I,scale q n*shellV p q S n) ≤
      weightError q ν 1*κ+∑ n ∈ I,scale q n*max 0 (shellJ p q S n) := by
  classical
  have disj : Set.PairwiseDisjoint (↑I : Set ℕ) (shell d) :=
    fun i _ j _ hij => shell_disjoint d hij
  let F := I.biUnion (shell d)
  have eq (t : ℝ) : finiteSq d 0 F (p.1 t)=
      ∑ n ∈ I,finiteSq d 0 (shell d n) (p.1 t) := by
    unfold F finiteSq
    exact Finset.sum_biUnion disj
  have hsub := win_nonneg hS
  have he (n : ℕ) : IntegrableOn (fun t => finiteSq d 0 (shell d n) (p.1 t))
      (window S) :=
    ((finiteSq_continuous p 0 (shell d n)).mono hsub).integrableOn_Icc
  have ht : (∑ n ∈ I,∫ t in window S,finiteSq d 0 (shell d n) (p.1 t)) ≤ κ := by
    rw [← integral_finsetSum I (fun n _ => he n)]
    simp_rw [← eq]
    have hi : IntegrableOn (fun _ : ℝ => κ) (window S) := by
      unfold window
      exact integrableOn_const (by simp)
    have H := integral_mono_ae
      (((finiteSq_continuous p 0 F).mono hsub).integrableOn_Icc) hi (show
        ∀ᵐ t ∂volume.restrict (window S),finiteSq d 0 F (p.1 t) ≤ κ from by
          filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
            with t ht
          exact (native_bessel d (p.1 t) F).trans (kinetic t ht))
    have hc : (∫ _ : ℝ in window S,κ)=κ := by
      unfold window
      rw [setIntegral_const,Measure.real_def,Real.volume_Icc,show S+1-S=1 by ring]
      simp
    exact H.trans_eq hc
  have B := Finset.sum_le_sum (s:=I) (fun n _ => shell_budget p hν q n hS)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at B
  exact B.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by unfold weightError; positivity)) _)

#check @shell_cover
#check @shell_balance
#check @shell_budget
#check @finite_shell_budget

end
end AttackOnStokes.Bridges.O2PeriodicShellInjection
