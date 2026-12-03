import MeasuremanPeriodicEnergy
import PriorityBase.PeriodicCylinder

/-! The cylindrical embedding of the native Fourier–Galerkin dynamics. The
new first frequency and velocity component both vanish, as for PeriodicCylinder. -/
namespace PriorityBase.CylinderTower
open ModifiedNSE ModifiedNSE.Wiener Measureman
noncomputable section
variable {d : ℕ}

def liftMode (p : Mode d) : Mode (d+1) := Fin.cons 0 p
def baseMode (k : Mode (d+1)) : Mode d := fun i => k i.succ
def liftCoeff (v : Coeff d) (k : Mode (d+1)) : Fin (d+1) → ℂ :=
  if k 0 = 0 then Fin.cons 0 (v (baseMode k)) else 0

@[simp] theorem liftMode_zero (p : Mode d) : liftMode p 0 = 0 := rfl
@[simp] theorem liftMode_succ (p : Mode d) (i : Fin d) : liftMode p i.succ = p i := rfl
@[simp] theorem base_lift (p : Mode d) : baseMode (liftMode p) = p := rfl
@[simp] theorem liftCoeff_on (v : Coeff d) (p : Mode d) :
    liftCoeff v (liftMode p) = Fin.cons 0 (v p) := by simp [liftCoeff]
@[simp] theorem liftCoeff_off (v : Coeff d) {k : Mode (d+1)} (hk : k 0 ≠ 0) :
    liftCoeff v k = 0 := if_neg hk

theorem lift_base {k : Mode (d+1)} (hk : k 0 = 0) : liftMode (baseMode k) = k := by
  funext i
  exact Fin.cases hk.symm (fun _ => rfl) i

@[simp] theorem liftMode_eq_zero {p : Mode d} : liftMode p = 0 ↔ p = 0 := by
  constructor
  · intro h
    exact congrArg baseMode h
  · rintro rfl
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

@[simp] theorem latticeSq_lift (p : Mode d) : latticeSq (liftMode p) = latticeSq p := by
  rw [latticeSq, Fin.sum_univ_succ]; simp; rfl

@[simp] theorem lift_sub (k p : Mode d) : liftMode k-liftMode p = liftMode (k-p) := by
  funext j
  exact Fin.cases (by simp) (fun _ => rfl) j

@[simp] theorem lift_neg (k : Mode d) : -(liftMode k) = liftMode (-k) := by
  funext j
  exact Fin.cases (by simp) (fun _ => rfl) j

/-- Adding a zero frequency preserves the exact native cutoff, including its
cube indexing, ball constraint, and exclusion of the zero mode. -/
@[simp] theorem liftMode_mem (p : Mode d) (N : ℕ) :
    liftMode p ∈ unitModes (d+1) N ↔ p ∈ unitModes d N := by
  unfold unitModes
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and,latticeSq_lift,ne_eq,liftMode_eq_zero]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨q,h⟩
    exact ⟨fun i => q i.succ,funext (fun i => congrFun h i.succ)⟩
  · rintro ⟨q,h⟩
    let mid : Fin (2*N+1) := ⟨N, by omega⟩
    refine ⟨Fin.cons mid q,funext (fun i => Fin.cases ?_ (fun j => congrFun h j) i)⟩
    change (N : ℤ)-N = 0
    simp

private theorem sum_lift {E : Type*} [AddCommMonoid E] (N : ℕ) (f : Mode (d+1) → E)
    (off : ∀ k, k 0 ≠ 0 → f k = 0) :
    (∑ k ∈ unitModes (d+1) N, f k) = ∑ p ∈ unitModes d N, f (liftMode p) := by
  classical
  let S := (unitModes d N).image liftMode
  have sub : S ⊆ unitModes (d+1) N := by
    rintro _ h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact (liftMode_mem _ _).mpr hp
  rw [← Finset.sum_subset (f := f) sub (fun k hk ho => off k (fun h => ho
    (Finset.mem_image.mpr ⟨baseMode k, (liftMode_mem _ _).mp ((lift_base h).symm ▸ hk),lift_base h⟩)))]
  exact Finset.sum_image fun _ _ _ _ h => congrArg baseMode h

private theorem transport_slices (N : ℕ) (v : Coeff d) (k : Mode (d+1)) (j : Fin (d+1)) :
    transportMode N (liftCoeff v) k j =
      ∑ p ∈ unitModes d N, (∑ i, v p i * ((k i.succ-p i : ℤ) : ℂ)) *
        ((2*Real.pi:ℝ):ℂ) * Complex.I * liftCoeff v (k-liftMode p) j := by
  unfold transportMode
  rw [sum_lift N _ (fun r hr => by simp [liftCoeff_off v hr])]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fin.sum_univ_succ]
  simp

/-- Transport commutes with the cylindrical embedding before Leray projection. -/
theorem transport_lift (N : ℕ) (v : Coeff d) :
    transportMode N (liftCoeff v) = liftCoeff (transportMode N v) := by
  funext k j
  rw [transport_slices]
  by_cases hk : k 0 = 0
  · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base hk⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [transportMode]
  · have off (p : Mode d) : (k-liftMode p) 0 ≠ 0 := by simpa using hk
    simp [liftCoeff_off _ hk,liftCoeff_off _ (off _)]

private theorem leray_lift (v : Coeff d) (k : Mode (d+1)) :
    lerayMode k (liftCoeff v k) = liftCoeff (fun p => lerayMode p (v p)) k := by
  by_cases h : k 0 = 0
  · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
    by_cases hz : p = 0
    · rw [liftCoeff_on, liftCoeff_on]
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> simp [lerayMode,hz]
    · have hL : liftMode p ≠ 0 := mt liftMode_eq_zero.mp hz
      rw [liftCoeff_on, liftCoeff_on]
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;>
        simp [lerayMode,hL,hz,Fin.sum_univ_succ]
  · have hn : k ≠ 0 := fun q => h (congrFun q 0)
    funext j
    simp [liftCoeff_off _ h,lerayMode,hn]

/-- Every component of the projected Galerkin right-hand side, including
the off-cylinder and transverse components, commutes with the lift. -/
theorem rhs_lift (ν : ℝ) (N : ℕ) (v : Coeff d) :
    periodicGalerkinRhs ν N (liftCoeff v) = liftCoeff (periodicGalerkinRhs ν N v) := by
  funext k j
  unfold periodicGalerkinRhs
  rw [transport_lift,leray_lift]
  by_cases h : k 0 = 0
  · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  · simp [liftCoeff_off _ h]

/-- The actual Galerkin family lifted at every cutoff and time. -/
def liftTower {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) :
    PeriodicGalerkinTower ν (liftCoeff a) where
  coeff := fun N t => liftCoeff (g.coeff N t)
  support := by
    intro N t ht k ho j
    by_cases h : k 0 = 0
    · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
      have hp : p ∉ unitModes d N := mt (liftMode_mem _ _).mpr ho
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [g.support N t ht p hp]
    · simp [liftCoeff_off _ h]
  reality := by
    intro N t ht k j
    by_cases h : k 0 = 0
    · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [g.reality N t ht]
    · have hn : (-k) 0 ≠ 0 := by simpa using h
      simp [liftCoeff_off _ h,liftCoeff_off _ hn]
  solenoidal := by
    intro N t ht k
    by_cases h : k 0 = 0
    · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
      rw [Fin.sum_univ_succ]
      simp [g.solenoidal N t ht]
    · simp [liftCoeff_off _ h]
  initial := by
    intro N k j
    by_cases h : k 0 = 0
    · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [g.initial]
    · simp [liftCoeff_off _ h]
  equation := by
    intro N t ht k hk j
    rw [rhs_lift]
    by_cases h : k 0 = 0
    · obtain ⟨p,rfl⟩ : ∃ p, liftMode p = k := ⟨_,lift_base h⟩
      have hp := (liftMode_mem _ _).mp hk
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt (s := Set.Ici 0)
      · simpa using g.equation N t ht p hp i
    · simpa [liftCoeff_off _ h] using (hasDerivAt_const t (0:ℂ)).hasDerivWithinAt (s := Set.Ici 0)

@[simp] theorem liftTower_coeff {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ) (t : ℝ) :
    (liftTower g).coeff N t = liftCoeff (g.coeff N t) := rfl

private theorem wiener_lift (v : Coeff d) (p : Mode d) : mass (liftCoeff v) (liftMode p) = mass v p := by
  unfold mass
  rw [Fin.sum_univ_succ]
  simp

private theorem wiener_off (v : Coeff d) {k : Mode (d+1)} (hk : k 0 ≠ 0) : mass (liftCoeff v) k = 0 := by
  simp [mass,liftCoeff_off _ hk]

@[simp] theorem periodicMass_lift (N : ℕ) (v : Coeff d) : periodicMass N (liftCoeff v) = periodicMass N v := by
  unfold periodicMass
  rw [sum_lift N _ (fun k h => wiener_off v h)]
  simp_rw [wiener_lift]

@[simp] theorem periodicDissipation_lift (N : ℕ) (v : Coeff d) :
    periodicDissipation N (liftCoeff v) = periodicDissipation N v := by
  unfold periodicDissipation
  rw [sum_lift N _ (fun k h => by simp [wiener_off v h])]
  simp_rw [wiener_lift,torusAngularFrequency,latticeSq_lift]

@[simp] theorem periodicInverseMass_lift (N : ℕ) (v : Coeff d) :
    periodicInverseMass N (liftCoeff v) = periodicInverseMass N v := by
  unfold periodicInverseMass
  rw [sum_lift N _ (fun k h => by simp [wiener_off v h])]
  simp_rw [wiener_lift,torusAngularFrequency,latticeSq_lift]

open MeasureTheory Periodic PeriodicCylinder

private theorem circle_volume : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simpa only [ENNReal.ofReal_one,one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := (1:ℝ)))

private theorem coeff_integral (f : Torus d → ℂ) (k : Mode d) :
    UnitAddTorus.mFourierCoeff f k = ∫ x, UnitAddTorus.mFourier (-k) x * f x := by
  change (∫ x, _ ∂Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) = _
  rw [← circle_volume]
  rfl

private theorem separate_integral (f : UnitAddCircle → ℂ) (g : Torus d → ℂ) :
    (∫ x : Torus (d+1), f (x 0) * g (basePoint x)) = (∫ x, f x) * ∫ y, g y := by
  have H := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0).integral_comp'
    (fun z => f z.1 * g z.2)
  calc
    _ = ∫ z : UnitAddCircle × Torus d, f z.1 * g z.2 := by
      convert H using 1
      apply integral_congr_ae
      filter_upwards with x
      congr 2
    _ = _ := by rw [Measure.volume_eq_prod]; exact integral_prod_mul f g

private theorem integral_fourier (n : ℤ) :
    (∫ x : UnitAddCircle, fourier (-n) x) = if n = 0 then 1 else 0 := by
  have H := congrFun (fourierCoeff_fourier (T := (1:ℝ)) 0) n
  rw [circle_volume]
  simpa only [fourierCoeff, fourier_zero, smul_eq_mul,mul_one,Pi.single_apply,eq_comm (a := 0)] using H

/-- Haar coefficients of the actual physical cylinder coincide with the
coefficient lift, including every frequency off the base hyperplane. -/
theorem coeff_liftField (v : Physical.Field d) :
    Physical.coeff (liftField v) = liftCoeff (Physical.coeff v) := by
  have factor (k : Mode (d+1)) (x : Torus (d+1)) :
      UnitAddTorus.mFourier (-k) x = fourier (-(k 0)) (x 0) *
        UnitAddTorus.mFourier (-(baseMode k)) (basePoint x) := by
    change (∏ j, fourier (-(k j)) (x j)) = _
    rw [Fin.prod_univ_succ]
    rfl
  funext k j
  unfold Physical.coeff
  rw [coeff_integral]
  refine Fin.cases ?_ (fun i => ?_) j
  · have z (x : Torus (d+1)) : liftField v x 0 = 0 := rfl
    by_cases h : k 0 = 0 <;> simp [z,liftCoeff,h]
  · have comp (x : Torus (d+1)) : liftField v x i.succ = v (basePoint x) i := rfl
    simp_rw [comp,factor,mul_assoc]
    rw [separate_integral (fun x => fourier (-(k 0)) x)
      (fun y => UnitAddTorus.mFourier (-(baseMode k)) y * ((v y i : ℝ):ℂ)),integral_fourier]
    by_cases h : k 0 = 0 <;> simp [liftCoeff,h,coeff_integral]

/-- Cylinder tower with exactly the physical Fourier datum expected by the
higher-dimensional existence and stability theorems. -/
def physicalLiftTower {ν : ℝ} {a : Physical.Field d} (g : PeriodicGalerkinTower ν (Physical.coeff a)) :
    PeriodicGalerkinTower ν (Physical.coeff (liftField a)) :=
  (coeff_liftField a).symm ▸ liftTower g

private theorem cast_tower_coeff {ν : ℝ} {a b : Coeff d} (h : a = b) (g : PeriodicGalerkinTower ν a) :
    (h ▸ g : PeriodicGalerkinTower ν b).coeff = g.coeff := by subst b; rfl

@[simp] theorem physicalLiftTower_coeff {ν : ℝ} {a : Physical.Field d}
    (g : PeriodicGalerkinTower ν (Physical.coeff a)) (N : ℕ) (t : ℝ) :
    (physicalLiftTower g).coeff N t = liftCoeff (g.coeff N t) := by
  unfold physicalLiftTower
  rw [cast_tower_coeff]
  rfl

end
end PriorityBase.CylinderTower
