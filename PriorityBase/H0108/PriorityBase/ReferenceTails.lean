import MeasuremanPeriodicEnergy
import ModifiedNSE.FourierEvolutionLimit

/-! Compact tails in the inverse angular-frequency Wiener norm, uniformly on
balls of the native homogeneous Sobolev charge and over all active cutoffs. -/
namespace PriorityBase.ReferenceTails
open ModifiedNSE ModifiedNSE.Wiener Measureman
noncomputable section
variable {d : ℕ}

def lowMass (S : Finset (Mode d)) (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N ∩ S, mass v k

def highInverseMass (S : Finset (Mode d)) (N : ℕ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N \ S, (torusAngularFrequency k)⁻¹ * mass v k

private def kernel (k : Mode d) : ℝ := ((torusAngularFrequency k)^(d+1))⁻¹

private theorem angular_nonneg (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency
  positivity

private theorem kernel_nonneg (k : Mode d) : 0 ≤ kernel k := inv_nonneg.mpr (pow_nonneg (angular_nonneg _) _)

private theorem active_ne_zero {N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) : k ≠ 0 :=
  (Finset.mem_filter.mp hk).2.1

private theorem angular_ge_one {k : Mode d} (hk : k ≠ 0) : 1 ≤ torusAngularFrequency k := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have hl : 0 < latticeSq k :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i))
  have hl' : 1 ≤ (latticeSq k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ latticeSq k from hl)
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (Real.one_le_sqrt.mpr hl')

private theorem kernel_summable (d : ℕ) : Summable (@kernel d) := by
  let C := ((d:ℝ)+1)^(d+1)
  have major := (FourierEvolutionLimit.inverse_weight_summable d).mul_left C
  apply major.of_nonneg_of_le kernel_nonneg
  intro k
  by_cases hk : k = 0
  · subst k
    simp [kernel,torusAngularFrequency,latticeSq,LatticeMoments.wienerWeight,C]
    positivity
  have one := angular_ge_one hk
  have pos := zero_lt_one.trans_le one
  have coord (j : Fin d) : |(k j : ℝ)| ≤ torusAngularFrequency k := by
    have H : (k j)^2 ≤ latticeSq k :=
      Finset.single_le_sum (fun i _ => sq_nonneg (k i)) (Finset.mem_univ j)
    exact (Real.abs_le_sqrt (by exact_mod_cast H)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.pi_gt_three]))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => coord j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have len : 1 + ∑ j : Fin d, |(k j : ℝ)| ≤ ((d:ℝ)+1)*torusAngularFrequency k := by linarith
  have pw := pow_le_pow_left₀ (show 0 ≤ 1 + ∑ j : Fin d, |(k j : ℝ)| by positivity) len (d+1)
  rw [mul_pow] at pw
  change _ ≤ C * (LatticeMoments.wienerWeight (d+1) k)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < LatticeMoments.wienerWeight (d+1) k by
      unfold LatticeMoments.wienerWeight; positivity),kernel,inv_mul_eq_div,div_le_iff₀ (pow_pos pos _)]
  exact pw

private theorem factor (hd : 1 ≤ d) {k : Mode d} (hk : k ≠ 0) :
    Real.sqrt (kernel k) * Real.sqrt (frequencyWeight k) = (torusAngularFrequency k)⁻¹ := by
  let l := torusAngularFrequency k
  have hl : 0 < l := zero_lt_one.trans_le (angular_ge_one hk)
  change Real.sqrt ((l^(d+1))⁻¹) * Real.sqrt (l^(d-1)) = l⁻¹
  rw [show d+1 = (d-1)+2 by omega, pow_add, Real.sqrt_inv,
    Real.sqrt_mul (pow_nonneg hl.le _),Real.sqrt_sq hl.le]
  field_simp [Real.sqrt_ne_zero'.mpr (pow_pos hl (d-1))]

private theorem component_charge (N : ℕ) (v : Coeff d) (i : Fin d) (S : Finset (Mode d))
    (sub : S ⊆ unitModes d N) :
    (∑ k ∈ S, frequencyWeight k * Complex.normSq (v k i)) ≤ spectralSquare (unitModes d N) v := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ =>
    mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg (v k i)))).trans
  exact Finset.sum_le_sum fun k _ => Finset.single_le_sum (fun j _ =>
    mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg (v k j))) (Finset.mem_univ i)

/-- Quantitative Cauchy–Schwarz bound; the lattice sum at exponent d+1 is
independent of the state. -/
theorem highInverseMass_le (hd : 1 ≤ d) (S : Finset (Mode d)) (N : ℕ) (v : Coeff d) :
    highInverseMass S N v ≤ (d:ℝ) * Real.sqrt (∑ k ∈ unitModes d N \ S,
      ((torusAngularFrequency k)^(d+1))⁻¹) * Real.sqrt (spectralSquare (unitModes d N) v) := by
  let T := unitModes d N \ S
  have sub : T ⊆ unitModes d N := Finset.sdiff_subset
  have comp (i : Fin d) :
      (∑ k ∈ T, (torusAngularFrequency k)⁻¹ * ‖v k i‖) ≤
        Real.sqrt (∑ k ∈ T, kernel k) * Real.sqrt (spectralSquare (unitModes d N) v) := by
    calc
      _ = ∑ k ∈ T, Real.sqrt (kernel k) * (Real.sqrt (frequencyWeight k)*‖v k i‖) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← mul_assoc,factor hd (active_ne_zero (sub hk))]
      _ ≤ _ := by
        apply (Real.sum_mul_le_sqrt_mul_sqrt T (fun k => Real.sqrt (kernel k))
          (fun k => Real.sqrt (frequencyWeight k)*‖v k i‖)).trans
        simp_rw [Real.sq_sqrt (kernel_nonneg _),mul_pow,Real.sq_sqrt (frequencyWeight_nonneg _),Complex.sq_norm]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (component_charge N v i T sub)) (Real.sqrt_nonneg _)
  unfold highInverseMass mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (fun i _ => comp i)).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,T,kernel,mul_assoc]

theorem lowMass_le (S : Finset (Mode d)) (N : ℕ) (v : Coeff d) :
    lowMass S N v ≤ (S.card:ℝ) * (d:ℝ) * Real.sqrt (spectralSquare (unitModes d N) v) := by
  let T := unitModes d N ∩ S
  have comp (k : Mode d) (hk : k ∈ T) (j : Fin d) :
      ‖v k j‖ ≤ Real.sqrt (spectralSquare (unitModes d N) v) := by
    have hk' := (Finset.mem_inter.mp hk).1
    have fw : 1 ≤ frequencyWeight k := one_le_pow₀ (angular_ge_one (active_ne_zero hk'))
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]
    have sub : ({k} : Finset _) ⊆ unitModes d N := Finset.singleton_subset_iff.mpr hk'
    exact (le_mul_of_one_le_left (Complex.normSq_nonneg _) fw).trans
      (by simpa using component_charge N v j {k} sub)
  have total := Finset.sum_le_sum (s := T) (fun k hk =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => comp k hk j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have card : (T.card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : T ⊆ S)
  apply total.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right card (by positivity)

/-- One finite low set works for all cutoffs and all coefficient fields with
the given charge bound. In particular S is independent of viscosity and time. -/
theorem uniform_split (hd : 1 ≤ d) {B ε : ℝ} (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ S : Finset (Mode d), ∀ (N : ℕ) (v : Coeff d), spectralSquare (unitModes d N) v ≤ B →
      highInverseMass S N v < ε ∧ lowMass S N v ≤ (S.card:ℝ)*(d:ℝ)*Real.sqrt B := by
  let A := (d:ℝ)*Real.sqrt B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp : 0 < A+1 := by linarith
  let δ := ε/(A+1)
  have hδ : 0 < δ := div_pos hε hp
  obtain ⟨S,tail⟩ := summable_iff_vanishing_norm.mp (kernel_summable d) (δ^2) (sq_pos_of_pos hδ)
  refine ⟨S,fun N v hv => ⟨?_,?_⟩⟩
  · let T := unitModes d N \ S
    have q := tail T Finset.sdiff_disjoint
    have small : Real.sqrt (∑ k ∈ T, kernel k) < δ := by
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun k _ => kernel_nonneg k)] at q
      simpa only [Real.sqrt_sq hδ.le] using Real.sqrt_lt_sqrt (Finset.sum_nonneg fun k _ => kernel_nonneg k) q
    apply (highInverseMass_le hd S N v).trans_lt
    change (d:ℝ)*Real.sqrt (∑ k ∈ T, kernel k) * Real.sqrt _ < ε
    calc
      _ ≤ Real.sqrt (∑ k ∈ T, kernel k) * A := by
        dsimp [A]
        rw [← mul_assoc, mul_comm (Real.sqrt (∑ k ∈ T, kernel k)) (d:ℝ)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (by positivity)
      _ ≤ Real.sqrt (∑ k ∈ T, kernel k) * (A+1) := by gcongr; linarith
      _ < ε := (lt_div_iff₀ hp).mp small
  · exact (lowMass_le S N v).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (by positivity))

/-- A cofinal Sobolev peak supplies the same split and low bound for all
times on the window and for arbitrarily late Galerkin cutoffs. -/
theorem split_of_cofinal_peak (hd : 1 ≤ d) {f : Family d} {H ε : ℝ} (hε : 0 < ε)
    (peak : CofinalPeakBound (unitModes d) f H) :
    ∃ (S : Finset (Mode d)) (L : ℝ), 0 ≤ L ∧ ∀ n : ℕ, ∃ N ≥ n, ∀ t : ℝ, 0 ≤ t → t ≤ H →
      highInverseMass S N (f N t) < ε ∧ lowMass S N (f N t) ≤ L := by
  obtain ⟨B,hB⟩ := peak
  obtain ⟨S,split⟩ := uniform_split (B := max B 0) hd (le_max_right _ _) hε
  refine ⟨S, (S.card:ℝ)*(d:ℝ)*Real.sqrt (max B 0),by positivity,?_⟩
  intro n
  obtain ⟨N,hN,bound⟩ := hB n
  exact ⟨N,hN,fun t ht htH => split N (f N t) ((bound t ht htH).trans (le_max_left _ _))⟩

end
end PriorityBase.ReferenceTails
