import ModifiedNSE.Kinetic
import ModifiedNSE.WienerConvolution

/-! The contribution of high transverse frequencies to an averaged output
mode in the native unit-torus Galerkin transport. -/
namespace PriorityBase.TransverseStress
open ModifiedNSE
noncomputable section
variable {d : ℕ}

def highModes (c : Fin d) (m : ℝ) (N : ℕ) : Finset (Mode d) :=
  (unitModes d N).filter (fun r => m ≤ |(r c : ℝ)|)

/-- Portion of the native kinetic energy in the transverse tail. -/
def highEnergy (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ r ∈ highModes c m N, ∑ j : Fin d, Complex.normSq (v r j)

/-- Restrict the advecting frequency in the native transport convolution.
At output k_c=0 the transported frequency also lies in the same tail. -/
def highTransport (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d) (k : Mode d) (i : Fin d) : ℂ :=
  ∑ r ∈ highModes c m N, (∑ j, v r j * ((k j - r j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * v (k-r) i

private def rowEnergy (v : Coeff d) (r : Mode d) : ℝ := ∑ j : Fin d, Complex.normSq (v r j)

private theorem row_nonneg (v : Coeff d) (r : Mode d) : 0 ≤ rowEnergy v r :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem component_le (v : Coeff d) (r : Mode d) (i : Fin d) :
    ‖v r i‖ ≤ Real.sqrt (rowEnergy v r) := by
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm]
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v r j)) (Finset.mem_univ i)

/-- Incompressibility moves the derivative to the fixed output frequency. -/
theorem dot_sub (v : Coeff d) (k r : Mode d) (sol : (∑ j, (r j : ℂ) * v r j) = 0) :
    (∑ j, v r j * ((k j - r j : ℤ) : ℂ)) = ∑ j, v r j * (k j : ℂ) := by
  have hz : (∑ j, v r j * (r j : ℂ)) = 0 := by simpa only [mul_comm] using sol
  simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib,hz,sub_zero]

private theorem dot_le (v : Coeff d) (k r : Mode d) :
    ‖∑ j, v r j * (k j : ℂ)‖ ≤ Real.sqrt (rowEnergy v r) * Real.sqrt (latticeSq k : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Complex.norm_intCast]
  simpa [rowEnergy,latticeSq,Complex.sq_norm,sq_abs] using
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖v r j‖) (fun j => |(k j : ℝ)|))

/-- Uniform in the cutoff and the dimension. The transverse threshold enters
only through the kinetic energy of the discarded slab. -/
theorem highTransport_le (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d) (k : Mode d) (i : Fin d)
    (hk : k c = 0) (support : ∀ r, r ∉ unitModes d N → ∀ j, v r j = 0)
    (sol : ∀ r, (∑ j, (r j : ℂ) * v r j) = 0) :
    ‖highTransport c m N v k i‖ ≤ (2*Real.pi * Real.sqrt (latticeSq k : ℝ)) * highEnergy c m N v := by
  classical
  let S := highModes c m N
  let P := S.filter (fun r => k-r ∈ S)
  let C := 2*Real.pi * Real.sqrt (latticeSq k : ℝ)
  let F (r : Mode d) := (∑ j, v r j * (k j : ℂ)) * ((2*Real.pi : ℝ) : ℂ) * Complex.I * v (k-r) i
  have pos : 0 ≤ C := by dsimp [C]; positivity
  have partner (r : Mode d) : |((k-r) c : ℝ)| = |(r c : ℝ)| := by simp [hk]
  have restrict_sum : (∑ r ∈ P, F r) = ∑ r ∈ S, F r := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr hnot
    have inactive : k-r ∉ unitModes d N := by
      intro h
      apply hnot
      exact Finset.mem_filter.mpr ⟨hr, Finset.mem_filter.mpr ⟨h,
        (partner r).symm ▸ (Finset.mem_filter.mp hr).2⟩⟩
    simp [F, support _ inactive]
  have rep : highTransport c m N v k i = ∑ r ∈ P, F r := by
    rw [restrict_sum]
    unfold highTransport
    exact Finset.sum_congr rfl fun r _ => by rw [dot_sub v k r (sol r)]
  have closed (r : Mode d) (hr : r ∈ P) : k-r ∈ P := by
    obtain ⟨mem, h⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h,by simpa using mem⟩
  have reindex : (∑ r ∈ P, rowEnergy v (k-r)) = ∑ r ∈ P, rowEnergy v r :=
    Finset.sum_nbij' (k-·) (k-·) closed closed (by simp) (by simp) (fun _ _ => rfl)
  have summand (r : Mode d) : ‖F r‖ ≤ C * ((rowEnergy v r + rowEnergy v (k-r))/2) := by
    have amgm : Real.sqrt (rowEnergy v r) * Real.sqrt (rowEnergy v (k-r)) ≤
        (rowEnergy v r + rowEnergy v (k-r))/2 := by
      nlinarith [sq_nonneg (Real.sqrt (rowEnergy v r)-Real.sqrt (rowEnergy v (k-r))),
        Real.sq_sqrt (row_nonneg v r), Real.sq_sqrt (row_nonneg v (k-r))]
    simp only [F,Complex.ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0:ℝ) < 2),Complex.norm_I,mul_one]
    calc
      _ ≤ (Real.sqrt (rowEnergy v r)*Real.sqrt (latticeSq k : ℝ)) * (2*Real.pi) *
          Real.sqrt (rowEnergy v (k-r)) := by gcongr; exacts [dot_le v k r, component_le v (k-r) i]
      _ = C * (Real.sqrt (rowEnergy v r) * Real.sqrt (rowEnergy v (k-r))) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left amgm pos
  rw [rep]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun r _ => summand r)).trans
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,reindex,add_self_div_two]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun r _ _ => row_nonneg v r)) pos

/-- Apply the instantaneous bound to the evolving native Galerkin coefficients. -/
theorem tower_highTransport_le {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (c : Fin d) (m : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) (hk : k c = 0) :
    ‖highTransport c m N (g.coeff N t) k i‖ ≤ (2*Real.pi * Real.sqrt (latticeSq k : ℝ)) *
      highEnergy c m N (g.coeff N t) :=
  highTransport_le c m N _ k i hk (g.support N t ht) (g.solenoidal N t ht)

theorem tower_projected_highTransport_le {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (c : Fin d) (m : ℝ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (k : Mode d) (i : Fin d) (hk : k c = 0) :
    ‖lerayMode k (highTransport c m N (g.coeff N t) k) i‖ ≤
      (((d:ℝ)+1) * (2*Real.pi * Real.sqrt (latticeSq k : ℝ))) * highEnergy c m N (g.coeff N t) := by
  apply (Wiener.leray_component_le _ _ _).trans
  apply (add_le_add (tower_highTransport_le g c m N ht k i hk)
    (Finset.sum_le_sum (fun j _ => tower_highTransport_le g c m N ht k j hk))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Keep only transverse frequencies strictly below m, without altering the
horizontal Galerkin cutoff. -/
def slab (c : Fin d) (m : ℝ) (v : Coeff d) (r : Mode d) (i : Fin d) : ℂ :=
  if m ≤ |(r c : ℝ)| then 0 else v r i

/-- At every averaged output, deleting both high-frequency copies of the input
removes exactly the high-transverse contribution. There are no mixed pairs. -/
theorem highTransport_eq_sub_slab (c : Fin d) (m : ℝ) (N : ℕ) (v : Coeff d)
    (k : Mode d) (i : Fin d) (hk : k c = 0) :
    highTransport c m N v k i = transportMode N v k i - transportMode N (slab c m v) k i := by
  classical
  rw [eq_sub_iff_add_eq]
  unfold highTransport highModes transportMode
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have partner : |((k-r) c : ℝ)| = |(r c : ℝ)| := by simp [hk]
  by_cases h : m ≤ |(r c : ℝ)| <;> simp only [slab,partner, h, if_false, if_true,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

private theorem leray_sub (k : Mode d) (u w : Fin d → ℂ) (i : Fin d) :
    lerayMode k (fun j => u j-w j) i = lerayMode k u i - lerayMode k w i := by
  classical
  by_cases h : k = 0
  · simp [lerayMode,h]
  · simp only [lerayMode, if_neg h, mul_sub, Finset.sum_sub_distrib]
    ring

/-- At retained averaged modes the viscous terms coincide, so the projected
tail is exactly the difference of the native Galerkin right-hand sides. -/
theorem projected_highTransport_eq_rhs_sub (c : Fin d) {m : ℝ} (hm : 0 < m)
    (N : ℕ) (v : Coeff d) (k : Mode d) (i : Fin d) (hk : k c = 0) (ν : ℝ) :
    lerayMode k (highTransport c m N v k) i =
      periodicGalerkinRhs ν N (slab c m v) k i - periodicGalerkinRhs ν N v k i := by
  have eq := funext (fun j => highTransport_eq_sub_slab c m N v k j hk)
  rw [eq,leray_sub]
  simp only [periodicGalerkinRhs,slab,hk, Int.cast_zero,abs_zero,not_le.mpr hm,if_false]
  abel

end
end PriorityBase.TransverseStress
