import Spine.Bridges.O2PeriodicKineticDefect

/-!
# O2: finite complementary multiplier balance

Subtract a finite spectral correction from a constant multiple of the
actual kinetic-energy defect identity. Every correction is a finite
sum of the original physical Fourier modes. The full weak kinetic
energy is never differentiated, and no infinite cubic energy
cancellation is used.

For the bounded cap min(rho^q,R^q), take lambda=R^q and, on a finite
set covering the support of the complementary multiplier, take
c(k)=(R^q-min(rho^q,R^q))/rho^q on nonzero frequencies.
The identification of the resulting physical difference expressions
with the full capped spectral sums requires the separate Parseval
calibration, and is not asserted by this module.

Source candidate only; no compilation or final admission receipt.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicCapComplement

open MeasureTheory Set Filter
open scoped ENNReal BigOperators
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicLateWindow O2PeriodicWindowBalance
open O2PeriodicKineticDefect O2PeriodicCappedEnergyCore

noncomputable section

def finiteCorrection (d m : ℕ) (F : Finset (Lattice d))
    (c : Lattice d → ℝ) (u : Field (periodic d)) : ℝ :=
  ∑ k ∈ F, c k*modeSq d m u k

def finiteWorkCorrection (d q : ℕ) (F : Finset (Lattice d))
    (c : Lattice d → ℝ) (u : Field (periodic d)) : ℝ :=
  ∑ k ∈ F, c k*modeWork d q u k

private theorem scale_integral {I : Set ℝ} (c : ℝ) (f g : ℝ → ℝ) :
    (∫ t in I,f t*(c*g t))=c*(∫ t in I,f t*g t) := by
  rw [← integral_const_mul]
  apply integral_congr
  intro t
  ring

/-- An arbitrary finite real multiplier of the native modal balance.
The time-weight order q stays fixed, independently of the spatial
correction coefficient c(k). -/
theorem finite_complement_balance {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (F : Finset (Lattice d)) (c : Lattice d → ℝ)
    {S : ℝ} (hS : 0 ≤ S) :
    finiteCorrection d q F c (p.1 (S+1))+
      2*ν*(∫ t in window S,weight q S t*finiteCorrection d (q+2) F c (p.1 t)) =
      (∫ t in window S,rate q S t*finiteCorrection d q F c (p.1 t))+
      (∫ t in window S,weight q S t*finiteWorkCorrection d q F c (p.1 t)) := by
  classical
  have sub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have rint (k : Lattice d) :
      IntegrableOn (fun t => rate q S t*(c k*modeSq d q (p.1 t) k)) (window S) := by
    exact ((rate_continuous q S).continuousOn.mul
      (continuousOn_const.mul ((modeSq_continuous p q k).mono sub))).integrableOn_Icc
  have vint (k : Lattice d) :
      IntegrableOn (fun t => weight q S t*(c k*modeSq d (q+2) (p.1 t) k)) (window S) := by
    exact ((weight_continuous q S).continuousOn.mul
      (continuousOn_const.mul ((modeSq_continuous p (q+2) k).mono sub))).integrableOn_Icc
  have wint (k : Lattice d) :
      IntegrableOn (fun t => weight q S t*(c k*modeWork d q (p.1 t) k)) (window S) := by
    apply ((weighted_modeWork_integrable p hν q k hS).const_mul (c k)).congr
    exact .of_forall fun t => by unfold weight; ring
  have H (k : Lattice d) :
      c k*modeSq d q (p.1 (S+1)) k+
        2*ν*(∫ t in window S,weight q S t*(c k*modeSq d (q+2) (p.1 t) k)) =
        (∫ t in window S,rate q S t*(c k*modeSq d q (p.1 t) k))+
        (∫ t in window S,weight q S t*(c k*modeWork d q (p.1 t) k)) := by
    simp only [scale_integral,weight,rate]
    have K := congrArg (fun x : ℝ => c k*x) (single_window_identity p hν q k hS)
    linarith only [K]
  have K := Finset.sum_congr (s:=F) rfl (fun k _ => H k)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at K
  unfold finiteCorrection finiteWorkCorrection
  simp only [Finset.mul_sum]
  rw [integral_finsetSum F (fun k _ => vint k),
    integral_finsetSum F (fun k _ => rint k),
    integral_finsetSum F (fun k _ => wint k)]
  exact K

def correctedEnergy {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) (lambda : ℝ)
    (F : Finset (Lattice d)) (c : Lattice d → ℝ) (t : ℝ) : ℝ :=
  lambda*‖p.1 t‖^2-finiteCorrection d q F c (p.1 t)

def correctedDissipation {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) (lambda : ℝ)
    (F : Finset (Lattice d)) (c : Lattice d → ℝ) (t : ℝ) : ℝ :=
  lambda*dissip (periodic d) p.2.grad t-finiteCorrection d (q+2) F c (p.1 t)

def correctedWork {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ)
    (F : Finset (Lattice d)) (c : Lattice d → ℝ) (t : ℝ) : ℝ :=
  -finiteWorkCorrection d q F c (p.1 t)

private theorem correction_continuous {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (m : ℕ) (F : Finset (Lattice d))
    (c : Lattice d → ℝ) :
    ContinuousOn (fun t => finiteCorrection d m F c (p.1 t)) (Ici 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteCorrection]
  | insert k F hk ih =>
      simpa only [finiteCorrection,Finset.sum_insert hk] using
        (continuousOn_const.mul (modeSq_continuous p m k)).add ih

/-- Exact defect-preserving balance for the physical kinetic energy
minus its finite correction. No assumption of energy equality. -/
theorem corrected_balance {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (lambda : ℝ) (F : Finset (Lattice d)) (c : Lattice d → ℝ)
    {S : ℝ} (hS : 0 ≤ S) :
    correctedEnergy p q lambda F c (S+1)+
      2*ν*(∫ t in window S,weight q S t*correctedDissipation p q lambda F c t)+
      lambda*kineticDefect q S p =
      (∫ t in window S,rate q S t*correctedEnergy p q lambda F c t)+
      (∫ t in window S,weight q S t*correctedWork p q F c t) := by
  have hs : S ≤ S+1 := by linarith
  have hT : 0 ≤ S+1 := by linarith
  have sub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have sub' : window S ⊆ Icc (0:ℝ) (S+1) := fun _ h => ⟨hS.trans h.1,h.2⟩
  have hg := (p.2.finiteDissipation (S+1) hT).mono_set sub'
  have he := kinetic_integrable p hν hS
  have hr : IntegrableOn (fun t => rate q S t*‖p.1 t‖^2) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 he).continuousOn_mul
        (rate_continuous q S).continuousOn)
  have hw : IntegrableOn
      (fun t => weight q S t*dissip (periodic d) p.2.grad t) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hg).continuousOn_mul
        (weight_continuous q S).continuousOn)
  have hfr : IntegrableOn (fun t => rate q S t*finiteCorrection d q F c (p.1 t))
      (window S) :=
    ((rate_continuous q S).continuousOn.mul ((correction_continuous p q F c).mono sub)).integrableOn_Icc
  have hfw : IntegrableOn (fun t => weight q S t*finiteCorrection d (q+2) F c (p.1 t))
      (window S) :=
    ((weight_continuous q S).continuousOn.mul
      ((correction_continuous p (q+2) F c).mono sub)).integrableOn_Icc
  have E :
      (∫ t in window S,rate q S t*correctedEnergy p q lambda F c t)=
        lambda*(∫ t in window S,rate q S t*‖p.1 t‖^2)-
        (∫ t in window S,rate q S t*finiteCorrection d q F c (p.1 t)) := by
    unfold correctedEnergy
    simp_rw [mul_sub]
    rw [integral_sub ((hr.const_mul lambda).congr (.of_forall fun _ => by ring)) hfr,
      scale_integral]
  have V :
      (∫ t in window S,weight q S t*correctedDissipation p q lambda F c t)=
        lambda*(∫ t in window S,weight q S t*dissip (periodic d) p.2.grad t)-
        (∫ t in window S,weight q S t*finiteCorrection d (q+2) F c (p.1 t)) := by
    unfold correctedDissipation
    simp_rw [mul_sub]
    rw [integral_sub ((hw.const_mul lambda).congr (.of_forall fun _ => by ring)) hfw,
      scale_integral]
  have W :
      (∫ t in window S,weight q S t*correctedWork p q F c t)=
        -(∫ t in window S,weight q S t*finiteWorkCorrection d q F c (p.1 t)) := by
    simp only [correctedWork,mul_neg,integral_neg]
  have H := finite_complement_balance p hν q F c hS
  rw [E,V,W]
  unfold correctedEnergy kineticDefect
  linear_combination -H

/-- Natural complementary coefficient for the bounded spectral cap.
The zero mode is omitted. For a finite set covering rho<R, the
correction is supported on that set. -/
def capCoefficient (d q : ℕ) (R : ℝ) (k : Lattice d) : ℝ :=
  if k=0 then 0 else
    deficitWeight q R (waveRadius d k)/(waveRadius d k^q)

theorem capCoefficient_above (d q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (k : Lattice d) (hk : R ≤ waveRadius d k) :
    capCoefficient d q R k=0 := by
  classical
  by_cases hz : k=0
  · simp [capCoefficient,hz]
  · have H : R^q ≤ waveRadius d k^q := pow_le_pow_left₀ hR hk _
    simp [capCoefficient,hz,deficitWeight,capWeight,min_eq_right H]

#check @finite_complement_balance
#check @corrected_balance
#check @capCoefficient_above

end
end AttackOnStokes.Bridges.O2PeriodicCapComplement
