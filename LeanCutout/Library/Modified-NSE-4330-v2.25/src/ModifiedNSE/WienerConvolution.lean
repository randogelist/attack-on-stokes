import ModifiedNSE.Dynamics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A finite Fourier convolution estimate in a weighted Wiener norm. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators

noncomputable section
namespace ModifiedNSE.Wiener

variable {d : ℕ}

def mass (v : Coeff d) (k : Mode d) : ℝ := ∑ i : Fin d, ‖v k i‖

def eigenvalue (k : Mode d) : ℝ := (2 * Real.pi) ^ 2 * (latticeSq k : ℝ)

def X (N : ℕ) (w : Mode d → ℝ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, w k * mass v k

def Y (N : ℕ) (w : Mode d → ℝ) (v : Coeff d) : ℝ :=
  ∑ k ∈ unitModes d N, (w k * eigenvalue k) * mass v k

def C (d : ℕ) : ℝ := (d : ℝ) + 1

theorem mass_nonneg (v : Coeff d) (k : Mode d) : 0 ≤ mass v k :=
  Finset.sum_nonneg fun i _ => norm_nonneg (v k i)

private theorem lattice_nonneg (k : Mode d) : 0 ≤ latticeSq k :=
  Finset.sum_nonneg fun j _ => sq_nonneg (k j)

theorem eigenvalue_nonneg (k : Mode d) : 0 ≤ eigenvalue k :=
  mul_nonneg (sq_nonneg _) (by exact_mod_cast lattice_nonneg k)

theorem C_pos (d : ℕ) : 0 < C d := by unfold C; positivity

theorem X_nonneg (N : ℕ) (w : Mode d → ℝ) (v : Coeff d) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ X N w v :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (mass_nonneg v k)

theorem Y_nonneg (N : ℕ) (w : Mode d → ℝ) (v : Coeff d) (hw : ∀ k, 0 ≤ w k) :
    0 ≤ Y N w v :=
  Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw k) (eigenvalue_nonneg k)) (mass_nonneg v k)

private theorem coordinate_sq_le (k : Mode d) (i : Fin d) :
    (k i : ℝ) ^ 2 ≤ (latticeSq k : ℝ) := by
  have h : (k i) ^ 2 ≤ latticeSq k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  exact_mod_cast h

private theorem coord_norm (z : ℤ) : ‖(z : ℂ)‖ = |(z : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

private theorem coord_le_sqrt (k : Mode d) (i : Fin d) :
    ‖(k i : ℂ)‖ ≤ Real.sqrt (latticeSq k : ℝ) := by
  rw [coord_norm]
  exact Real.abs_le_sqrt (coordinate_sq_le k i)

private theorem pair_le_lattice (k : Mode d) (i j : Fin d) :
    ‖(k i : ℂ)‖ * ‖(k j : ℂ)‖ ≤ (latticeSq k : ℝ) := by
  have hn : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast lattice_nonneg k
  calc
    _ ≤ Real.sqrt (latticeSq k : ℝ) * Real.sqrt (latticeSq k : ℝ) :=
      mul_le_mul (coord_le_sqrt k i) (coord_le_sqrt k j) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn

private theorem lattice_pos (k : Mode d) (hk : k ≠ 0) : 0 < (latticeSq k : ℝ) := by
  have h : ∃ i : Fin d, k i ≠ 0 := by
    by_contra! hc
    exact hk (funext hc)
  obtain ⟨i, hi⟩ := h
  have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact (sq_pos_of_ne_zero hi').trans_le (coordinate_sq_le k i)

/-- Each matrix entry of the correction to the identity in the Leray multiplier
has modulus at most one, independently of the Fourier radius. -/
theorem leray_component_le (k : Mode d) (v : Fin d → ℂ) (i : Fin d) :
    ‖lerayMode k v i‖ ≤ ‖v i‖ + ∑ j : Fin d, ‖v j‖ := by
  classical
  by_cases hk : k = 0
  · simpa only [lerayMode, if_pos hk, Pi.zero_apply, norm_zero] using
      (add_nonneg (norm_nonneg (v i)) (Finset.sum_nonneg fun j _ => norm_nonneg (v j)))
  · have hm := lattice_pos k hk
    simp only [lerayMode, if_neg hk]
    apply (norm_sub_le _ _).trans
    refine add_le_add (le_refl ‖v i‖) ?_
    rw [norm_div, norm_mul, coord_norm (latticeSq k), abs_of_pos hm]
    apply (div_le_iff₀ hm).mpr
    calc
      _ ≤ ‖(k i : ℂ)‖ * ∑ j : Fin d, ‖(k j : ℂ) * v j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ = ∑ j : Fin d, (‖(k i : ℂ)‖ * ‖(k j : ℂ)‖) * ‖v j‖ := by
        simp only [Finset.mul_sum, norm_mul, mul_assoc]
      _ ≤ ∑ j : Fin d, (latticeSq k : ℝ) * ‖v j‖ :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (pair_le_lattice k i j) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, mul_comm]

theorem leray_mass_le (k : Mode d) (v : Fin d → ℂ) :
    (∑ i : Fin d, ‖lerayMode k v i‖) ≤ C d * ∑ i : Fin d, ‖v i‖ := by
  calc
    _ ≤ ∑ i : Fin d, (‖v i‖ + ∑ j : Fin d, ‖v j‖) :=
      Finset.sum_le_sum fun i _ => leray_component_le k v i
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, C]
      ring

private theorem gradient_symbol_le (k : Mode d) (i : Fin d) :
    ‖(k i : ℂ)‖ * (2 * Real.pi) ≤ eigenvalue k := by
  have hn : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast lattice_nonneg k
  have hgap : Real.sqrt (latticeSq k : ℝ) ≤ (latticeSq k : ℝ) := by
    apply Real.sqrt_le_self_iff.mpr
    by_cases h : latticeSq k = 0
    · exact Or.inl (by exact_mod_cast h)
    · have h0 := lattice_nonneg k
      have h1 : (1 : ℤ) ≤ latticeSq k := by omega
      exact Or.inr (by exact_mod_cast h1)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi2 : 2 * Real.pi ≤ (2 * Real.pi) ^ 2 := by
    calc
      _ = (2 * Real.pi) * 1 := (mul_one _).symm
      _ ≤ (2 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hpi (by positivity)
      _ = _ := (pow_two _).symm
  calc
    _ ≤ (latticeSq k : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right ((coord_le_sqrt k i).trans hgap) (by positivity)
    _ ≤ (latticeSq k : ℝ) * (2 * Real.pi) ^ 2 := mul_le_mul_of_nonneg_left hpi2 hn
    _ = _ := mul_comm _ _

private theorem advection_dot_le (v : Coeff d) (p q : Mode d) :
    ‖∑ j : Fin d, v p j * (q j : ℂ)‖ * (2 * Real.pi) ≤ mass v p * eigenvalue q := by
  calc
    _ ≤ (∑ j : Fin d, ‖v p j * (q j : ℂ)‖) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ j : Fin d, ‖v p j‖ * (‖(q j : ℂ)‖ * (2 * Real.pi)) := by
      simp only [Finset.sum_mul, norm_mul, mul_assoc]
    _ ≤ ∑ j : Fin d, ‖v p j‖ * eigenvalue q :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (gradient_symbol_le q j) (norm_nonneg _)
    _ = _ := by rw [mass, Finset.sum_mul]

private theorem transport_mass_le (N : ℕ) (v : Coeff d) (k : Mode d) :
    (∑ i : Fin d, ‖transportMode N v k i‖) ≤
      ∑ p ∈ unitModes d N, (mass v p * eigenvalue (k - p)) * mass v (k - p) := by
  have htwo : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ ∑ i : Fin d, ∑ p ∈ unitModes d N,
        (mass v p * eigenvalue (k - p)) * ‖v (k - p) i‖ := by
      apply Finset.sum_le_sum
      intro i _
      unfold transportMode
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro p _
      simp only [norm_mul, Complex.norm_I, mul_one, htwo]
      exact mul_le_mul_of_nonneg_right (advection_dot_le v p (k - p)) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [mass, Finset.mul_sum]

private theorem translate_sum_le (s : Finset (Mode d)) (p : Mode d) (f : Mode d → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hsupp : ∀ k, k ∉ s → f k = 0) :
    (∑ k ∈ s, f (k - p)) ≤ ∑ k ∈ s, f k := by
  classical
  let q := s.image (fun k => k - p)
  have hsum : (∑ k ∈ q, f k) = ∑ k ∈ s, f (k - p) :=
    Finset.sum_image (fun _ _ _ _ h => by
      have hh := congrArg (fun z : Mode d => z + p) h
      simpa only [sub_add_cancel] using hh)
  rw [← hsum]
  calc
    _ ≤ ∑ k ∈ q ∪ s, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun k _ _ => hf k)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun k _ hk => hsupp k hk)).symm

/-- The weighted nonlinear estimate is independent of the Fourier cutoff.
The symbol derivative on the transported factor is absorbed by its Laplacian. -/
theorem projected_transport_le (N : ℕ) (w : Mode d → ℝ) (v : Coeff d)
    (hw : ∀ k, 0 ≤ w k) (hsub : ∀ p q, w (p + q) ≤ w p * w q)
    (hsupp : ∀ k, k ∉ unitModes d N → ∀ i, v k i = 0) :
    (∑ k ∈ unitModes d N, w k * ∑ i : Fin d, ‖lerayMode k (transportMode N v k) i‖) ≤
      C d * X N w v * Y N w v := by
  classical
  let s := unitModes d N
  let A := fun k => w k * mass v k
  let B := fun k => (w k * eigenvalue k) * mass v k
  have hb (k : Mode d) : 0 ≤ B k := mul_nonneg (mul_nonneg (hw k) (eigenvalue_nonneg k)) (mass_nonneg v k)
  have hbsupp (k : Mode d) (hk : k ∉ s) : B k = 0 := by
    simp [B, mass, hsupp k hk]
  have htransport (k : Mode d) :
      w k * (∑ i : Fin d, ‖transportMode N v k i‖) ≤ ∑ p ∈ s, A p * B (k - p) := by
    apply (mul_le_mul_of_nonneg_left (transport_mass_le N v k) (hw k)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have hkp : w k ≤ w p * w (k - p) := by
      have hmode : p + (k - p) = k := by abel
      simpa only [hmode] using hsub p (k - p)
    calc
      _ ≤ (w p * w (k - p)) * (mass v p * eigenvalue (k - p) * mass v (k - p)) :=
        mul_le_mul_of_nonneg_right hkp
          (mul_nonneg (mul_nonneg (mass_nonneg v p) (eigenvalue_nonneg _)) (mass_nonneg v _))
      _ = _ := by dsimp [A, B]; ring
  have hconv : (∑ k ∈ s, w k * ∑ i : Fin d, ‖transportMode N v k i‖) ≤ X N w v * Y N w v := by
    apply (Finset.sum_le_sum (fun k (_ : k ∈ s) => htransport k)).trans
    rw [Finset.sum_comm]
    change (∑ p ∈ s, ∑ k ∈ s, A p * B (k - p)) ≤ (∑ p ∈ s, A p) * ∑ k ∈ s, B k
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (translate_sum_le s p B hb hbsupp) (mul_nonneg (hw p) (mass_nonneg v p))
  calc
    _ ≤ ∑ k ∈ s, w k * (C d * ∑ i : Fin d, ‖transportMode N v k i‖) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (leray_mass_le k (transportMode N v k)) (hw k)
    _ = ∑ k ∈ s, C d * (w k * ∑ i : Fin d, ‖transportMode N v k i‖) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = C d * ∑ k ∈ s, w k * ∑ i : Fin d, ‖transportMode N v k i‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ C d * (X N w v * Y N w v) := mul_le_mul_of_nonneg_left hconv (C_pos d).le
    _ = _ := (mul_assoc _ _ _).symm

end ModifiedNSE.Wiener
end
