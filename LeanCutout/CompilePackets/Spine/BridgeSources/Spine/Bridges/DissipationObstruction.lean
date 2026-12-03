import Spine.Bridges.FourierScale
import Spine.Bridges.AnnularPacket
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AttackOnStokes.Bridges.D3_QFB.HighFrequency
open MeasureTheory Set FourierTrace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

/-- Squared Fourier homogeneous norm of order n/2 in the wave coordinate ρ.
Indices 0, 2 and d−2 are kinetic energy, gradient energy and critical energy. -/
def energy {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] (μ : Measure Ω) (ρ : Ω → ℝ) (n : ℕ) (u : Ω → V) :=
  ∫ k, ρ k^n*‖u k‖^2 ∂μ

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (ρ : Ω → ℝ)

private theorem kinetic (u : solenoidal M) : energy M.μ ρ 0 u.1 = ‖u‖^2 := by
  simpa only [energy,pow_zero,one_mul,coefficients,neg_zero,zero_div,Real.rpow_zero,one_smul] using (weighted_norm M 0 u).symm

private theorem band {A B : ℝ} (hA : 1 ≤ A) (_hB : 0 ≤ B) (hρ : Measurable ρ) (hr : ∀ k, 0 ≤ ρ k)
    (u : solenoidal M) (hu : ‖u‖=1) (support : ∀ᵐ k ∂M.μ, u.1 k≠0 → A ≤ ρ k ∧ ρ k ≤ B)
    (j : ℕ) : energy M.μ ρ 0 u.1=1 ∧ 1 ≤ energy M.μ ρ 2 u.1 ∧
      A*energy M.μ ρ 2 u.1 ≤ energy M.μ ρ (j+3) u.1 ∧
      ∀ n : ℕ, Integrable (fun k => ρ k^n*‖u.1 k‖^2) M.μ := by
  have int (n : ℕ) : Integrable (fun k => ρ k^n*‖u.1 k‖^2) M.μ := by
    have I := ((Lp.memLp u.1).integrable_norm_pow (p:=2) (by decide)).const_mul (B^n)
    refine I.mono' ((hρ.pow_const _).mul ((Lp.stronglyMeasurable u.1).norm.measurable.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [support] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hr k) _) (sq_nonneg _))]
    by_cases hz : u.1 k=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr k) (hk hz).2 n) (sq_nonneg _)
  have one : energy M.μ ρ 0 u.1=1 := by rw [kinetic,hu,one_pow]
  refine ⟨one,one.ge.trans ?_,?_,int⟩
  · apply integral_mono_ae (int 0) (int 2)
    filter_upwards [support] with k hk
    by_cases hz : u.1 k=0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (by rw [pow_zero]; exact one_le_pow₀ (hA.trans (hk hz).1)) (sq_nonneg _)
  · unfold energy
    rw [← integral_const_mul]
    apply integral_mono_ae ((int 2).const_mul _) (int (j+3))
    filter_upwards [support] with k hk
    by_cases hz : u.1 k=0
    · simp [hz]
    · have h1 := hA.trans (hk hz).1
      have hh : A*ρ k^2 ≤ ρ k^(j+3) := by
        calc A*ρ k^2 ≤ ρ k*ρ k^2 := mul_le_mul_of_nonneg_right (hk hz).1 (sq_nonneg _)
             _ = ρ k^3 := by ring
             _ ≤ ρ k^(j+3) := pow_le_pow_right₀ h1 (by omega)
      exact (mul_assoc A (ρ k^2) _).symm.le.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

/-- The two energy bounds fail to control the unrestricted squared
critical norm in every dimension d=j+5. These are native real solenoidal
Euclidean Fourier fields with bounded spectral support. -/
theorem euclidean (j : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let M := FourierTrace.euclidean (j+5)
    let ρ (k : FourierTrace.Euclidean (j+5)) := 2*Real.pi*‖k‖
    ∃ u : solenoidal M, ‖u‖=1 ∧ (∀ n : ℕ, Integrable (fun k => ρ k^n*‖u.1 k‖^2) M.μ) ∧
      C*(energy M.μ ρ 0 u.1 + energy M.μ ρ 2 u.1) < energy M.μ ρ (j+3) u.1 := by
  let M := FourierTrace.euclidean (j+5)
  let ρ (k : FourierTrace.Euclidean (j+5)) := 2*Real.pi*‖k‖
  let A := 2*C+1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAp := zero_lt_one.trans_le hA
  let i : Fin (j+5) := ⟨0,by omega⟩
  let l : Fin (j+5) := ⟨1,by omega⟩
  have il : i≠l := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨u,hn,supp⟩ := EuclideanPacket.exists_unit i l (2*A) il (by positivity)
  have region : ∀ᵐ k ∂M.μ, u.1 k≠0 → A ≤ ρ k ∧ ρ k ≤ 2*Real.pi*(2*A) := by
    filter_upwards [supp] with k hp hz
    have q := not_not.mp (mt hp hz)
    change A ≤ 2*Real.pi*‖k‖ ∧ 2*Real.pi*‖k‖ ≤ 2*Real.pi*(2*A)
    exact ⟨(by linarith only [q.1] : A ≤ ‖k‖).trans (le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi),
      mul_le_mul_of_nonneg_left q.2.le (by positivity)⟩
  obtain ⟨E,G,H,I⟩ := band M ρ hA (by positivity : 0≤2*Real.pi*(2*A)) (by dsimp [ρ]; fun_prop)
    (fun k => by dsimp [ρ]; positivity) u hn region j
  refine ⟨u,hn,I,lt_of_lt_of_le ?_ H⟩
  rw [E]
  have h := mul_le_mul_of_nonneg_left G hC
  dsimp only [A]; nlinarith only [h,G]


private theorem periodic_shell {d : ℕ} (i l : Fin d) (hil : i ≠ l) (N : ℕ) (hom : Bool) :
    let M := FourierTrace.periodic d hom
    let r := 2*Real.pi*(N+1)
    ∃ a : solenoidal M, ‖a‖=1 ∧ ∀ᵐ ξ ∂M.μ, a.1 ξ ≠ 0 → Real.sqrt (latticeEigen ξ)=r := by
  classical
  let M := FourierTrace.periodic d hom
  let k : Fin d → ℤ := Pi.single i (N+1)
  have hk : k ≠ 0 := by
    intro h
    have H := congrFun h i
    simp [k] at H
    omega
  let kp : Lattice d := ⟨k,hk⟩
  let km : Lattice d := M.reflect kp
  let S : Set (Lattice d) := {kp,km}
  let v : Velocity d := EuclideanSpace.single l 1
  let g : Lattice d → Velocity d := S.indicator (fun _ => v)
  have fin : S.Finite := Set.toFinite _
  have mem : MemLp g 2 M.μ := memLp_indicator_const _ fin.measurableSet v (Or.inr (by
    change Measure.count S ≠ ⊤
    exact (Measure.count_apply_lt_top.mpr fin).ne))
  have refl (z : Lattice d) : M.reflect (M.reflect z)=z := Subtype.ext (neg_neg z.1)
  have sym (z : Lattice d) : M.reflect z ∈ S ↔ z ∈ S := by
    change (M.reflect z=kp ∨ M.reflect z=km) ↔ z=kp ∨ z=km
    constructor
    · rintro (h|h)
      · exact Or.inr ((refl z).symm.trans (congrArg M.reflect h))
      · exact Or.inl (((refl z).symm.trans (congrArg M.reflect h)).trans (refl kp))
    · rintro (rfl|rfl)
      · exact Or.inr rfl
      · exact Or.inl (refl kp)
  have hkl : kp.1 l=0 := by simp [kp,k,hil.symm]
  have hml : km.1 l=0 := by change -kp.1 l=0; simp [hkl]
  let x := mem.toLp g
  have coeff (z : Lattice d) : x z=g z := Measure.ae_count_iff.mp mem.coeFn_toLp z
  have adm : admissible M x := by
    apply Measure.ae_count_iff.mpr
    intro z
    rw [coeff,coeff]
    by_cases hz : z ∈ S
    · rw [show g (M.reflect z)=v from Set.indicator_of_mem ((sym z).mpr hz) _,show g z=v from Set.indicator_of_mem hz _]
      constructor
      · intro w
        by_cases h : w=l <;> simp [v,PiLp.single_apply,h]
      · have ht : z.1 l=0 := by rcases (show z=kp ∨ z=km from hz) with rfl|rfl <;> assumption
        change ∑ w, ((z.1 w : ℝ):ℂ)*v w=0
        simp [v,PiLp.single_apply,mul_ite,ht]
    · rw [show g (M.reflect z)=0 from Set.indicator_of_notMem (fun h => hz ((sym z).mp h)) _,show g z=0 from Set.indicator_of_notMem hz _]
      simp
  let y : solenoidal M := ⟨x,adm⟩
  have hy : y≠0 := by
    intro h
    have he : x=0 := congrArg Subtype.val h
    have hzero : x kp=0 := by rw [he]; exact Measure.ae_count_iff.mp (Lp.coeFn_zero _ _ _) kp
    have hv : g kp=v := Set.indicator_of_mem (by simp [S]) _
    have := (coeff kp).symm.trans hzero
    simp [hv,v] at this
  have nk : latticeEigen kp=(2*Real.pi*((N:ℝ)+1))^2 := by
    simp [latticeEigen,kp,k,Pi.single_apply,ite_pow]; ring
  have nm : latticeEigen km=latticeEigen kp := by simp [latticeEigen,km,M,FourierTrace.periodic]
  refine ⟨‖y‖⁻¹ • y,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  · filter_upwards [Lp.coeFn_smul ‖y‖⁻¹ x] with z h hz
    have hz' : z ∈ S := by
      by_contra hn
      apply hz
      change (‖y‖⁻¹ • x) z=0
      rw [h]; change ‖y‖⁻¹ • x z=0
      rw [coeff,show g z=0 from Set.indicator_of_notMem hn _,smul_zero]
    have he : latticeEigen z=(2*Real.pi*((N:ℝ)+1))^2 := by
      rcases (show z=kp ∨ z=km from hz') with rfl|rfl
      · exact nk
      · exact nm.trans nk
    rw [he,Real.sqrt_sq (by positivity)]

/-- The nonzero lattice likewise admits arbitrary critical-to-energy ratio,
on two conjugate modes with transverse vector amplitude. -/
theorem periodic (j : ℕ) (C : ℝ) (hC : 0 ≤ C) (hom : Bool) :
    let M := FourierTrace.periodic (j+5) hom
    let ρ (k : FourierTrace.Lattice (j+5)) := Real.sqrt (latticeEigen k)
    ∃ u : solenoidal M, ‖u‖=1 ∧ (∀ n : ℕ, Integrable (fun k => ρ k^n*‖u.1 k‖^2) M.μ) ∧
      C*(energy M.μ ρ 0 u.1 + energy M.μ ρ 2 u.1) < energy M.μ ρ (j+3) u.1 := by
  let M := FourierTrace.periodic (j+5) hom
  let ρ (k : FourierTrace.Lattice (j+5)) := Real.sqrt (latticeEigen k)
  let A := 2*C+1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt A
  let r : ℝ := 2*Real.pi*((N:ℝ)+1)
  have hr : A ≤ r := by
    apply (le_of_lt hN).trans
    dsimp [r]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg N) zero_le_one) FourierScale.one_le_two_pi)
  let i : Fin (j+5) := ⟨0,by omega⟩
  let l : Fin (j+5) := ⟨1,by omega⟩
  have il : i≠l := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨u,hn,supp⟩ := periodic_shell i l il N hom
  have region : ∀ᵐ k ∂M.μ, u.1 k≠0 → A ≤ ρ k ∧ ρ k ≤ r := by
    filter_upwards [supp] with k hk hz
    rw [show ρ k=r from hk hz]
    exact ⟨hr,le_rfl⟩
  obtain ⟨E,G,H,I⟩ := band M ρ hA (by dsimp [r]; positivity) (measurable_of_countable _)
    (fun k => Real.sqrt_nonneg _) u hn region j
  refine ⟨u,hn,I,lt_of_lt_of_le ?_ H⟩
  rw [E]
  have h := mul_le_mul_of_nonneg_left G hC
  dsimp only [A]; nlinarith only [h,G]


/-- Quadratic homogeneity holds on the native solenoidal quotient,
including for the representatives chosen by Lp. -/
theorem energy_smul (t : ℝ) (u : solenoidal M) (n : ℕ) :
    energy M.μ ρ n (t•u).1 = t^2*energy M.μ ρ n u.1 := by
  unfold energy
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul t u.1] with k hk
  change ρ k^n*‖(t•u.1) k‖^2 = _
  rw [hk]
  change ρ k^n*‖t•u.1 k‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Renormalization turns the unbounded energy ratios into native
fields with the same full kinetic-plus-gradient budget. -/
theorem normalize {C : ℝ} (j : ℕ) (u : solenoidal M) (hu : ‖u‖=1)
    (hu' : C*(energy M.μ ρ 0 u.1+energy M.μ ρ 2 u.1)<energy M.μ ρ (j+3) u.1) :
    ∃ v : solenoidal M, energy M.μ ρ 0 v.1+energy M.μ ρ 2 v.1=1 ∧ C<energy M.μ ρ (j+3) v.1 := by
  let G := energy M.μ ρ 0 u.1+energy M.μ ρ 2 u.1
  have two : 0 ≤ energy M.μ ρ 2 u.1 := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have pos : 0<G := by dsimp [G]; rw [kinetic,hu,one_pow]; linarith
  let c := (Real.sqrt G)⁻¹
  have hs : c^2=G⁻¹ := by rw [show c^2=((Real.sqrt G)^2)⁻¹ from inv_pow _ _,Real.sq_sqrt pos.le]
  refine ⟨c•u,?_,?_⟩
  · rw [energy_smul,energy_smul,←mul_add,hs]; exact inv_mul_cancel₀ pos.ne'
  · rw [energy_smul,hs]; exact (lt_inv_mul_iff₀ pos).mpr (by simpa only [mul_comm G C] using hu')

#print axioms normalize
#print axioms AttackOnStokes.Bridges.D3_QFB.HighFrequency.periodic

#print axioms euclidean
end
end AttackOnStokes.Bridges.D3_QFB.HighFrequency
