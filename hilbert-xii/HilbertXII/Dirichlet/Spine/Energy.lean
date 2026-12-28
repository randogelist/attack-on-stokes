import HilbertXII.Dirichlet.Spine.Height
import HilbertXII.Dirichlet.Spine.Modes

/-! BX109. The finite Fourier transform is unnormalized. We bound every
nonidentity displacement simultaneously, including at the central point. -/

namespace HilbertXII.Dirichlet

noncomputable section

open scoped ComplexConjugate Topology
open Filter

variable {G : Type*} [CommGroup G] [Fintype G]

section Parseval

variable [Fintype (G →* ℂˣ)]

private theorem sum_dual_ne_one (g : G) (hg : g ≠ 1) :
    (∑ χ : G →* ℂˣ, (χ g : ℂ)) = 0 := by
  let c : (G →* ℂˣ) →* ℂˣ := {
    toFun := fun χ => χ g
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hc : c ≠ 1 := by
    intro he
    apply hg
    apply (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp
    intro χ
    rw [map_one]
    exact DFunLike.congr_fun he χ
  simpa [mode, c] using mode_const hc (1 : ℂ)

private theorem dual_orthogonal [DecidableEq G] (i j : G) :
    (∑ χ : G →* ℂˣ, (χ i : ℂ) * conj (χ j : ℂ)) =
      if i = j then (Fintype.card (G →* ℂˣ) : ℂ) else 0 := by
  have he (χ : G →* ℂˣ) : conj (χ j : ℂ) = (χ (j⁻¹) : ℂ) := by
    have hp : (χ j : ℂ) ^ Nat.card G = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one] <;> rfl
    have hn := Complex.norm_eq_one_of_pow_eq_one hp (Nat.card_pos.ne')
    apply mul_left_cancel₀ (χ j).ne_zero
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, ← Units.val_mul,
      ← map_mul, mul_inv_cancel, map_one] <;> simp
  simp only [he, ← Units.val_mul, ← map_mul]
  by_cases hij : i = j
  · subst i
    simp
  · rw [if_neg hij, sum_dual_ne_one (i * j⁻¹) (mt mul_inv_eq_one.mp hij)]

/-- Parseval for the mode convention used in BX107. -/
theorem mode_parseval (v : G → ℂ) :
    (∑ χ : G →* ℂˣ, ‖mode χ v‖ ^ 2) =
      (Fintype.card (G →* ℂˣ) : ℝ) * ∑ g, ‖v g‖ ^ 2 := by
  classical
  have hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hn]
  calc
    _ = ∑ χ : G →* ℂˣ, ∑ i : G, ∑ j : G,
          ((χ i : ℂ) * conj (χ j : ℂ)) * (v i * conj (v j)) := by
      refine Finset.sum_congr rfl ?_
      intro χ _
      unfold mode
      rw [map_sum, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [map_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, dual_orthogonal, ite_mul, zero_mul]
      simp

private theorem dual_distance (t : G) (ht : t ≠ 1) :
    (∑ χ : G →* ℂˣ, ‖(χ t : ℂ) - 1‖ ^ 2) =
      (Fintype.card (G →* ℂˣ) : ℝ) * 2 := by
  classical
  let v : G → ℂ := fun g => (if g = t then 1 else 0) - (if g = 1 then 1 else 0)
  have he (χ : G →* ℂˣ) : mode χ v = (χ t : ℂ) - 1 := by
    simp [mode, v, mul_sub, Finset.sum_sub_distrib, mul_ite]
  have hv : (∑ g, ‖v g‖ ^ 2) = 2 := by
    have hw (g : G) : ‖v g‖ ^ 2 =
        (if g = t then (1 : ℝ) else 0) + (if g = 1 then 1 else 0) := by
      by_cases hg : g = t
      · simp [v, hg, ht]
      · by_cases hg' : g = 1
        · simp [v, hg', Ne.symm ht]
        · simp [v, hg, hg']
    simp only [hw, Finset.sum_add_distrib]
    simp [one_add_one_eq_two]
  simpa only [he, hv] using mode_parseval v

end Parseval

/-- Squared translation distance at t. -/
def displacement (v : G → ℂ) (t : G) : ℝ :=
  ∑ g, ‖v (t * g) - v g‖ ^ 2

theorem mode_translation_sub (χ : G →* ℂˣ) (v : G → ℂ) (t : G) :
    mode χ (fun g => v (t * g) - v g) =
      ((χ (t⁻¹) : ℂ) - 1) * mode χ v := by
  have h : (∑ g, (χ g : ℂ) * v (t * g)) = (χ (t⁻¹) : ℂ) * mode χ v := by
    have hr : mode χ v = ∑ g, (χ (t * g) : ℂ) * v (t * g) :=
      (Equiv.sum_comp (Equiv.mulLeft t) (fun g => (χ g : ℂ) * v g)).symm
    rw [hr, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    rw [← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
  simp only [mode, mul_sub, Finset.sum_sub_distrib] at h ⊢
  rw [h, sub_mul, one_mul]

/-- Every nonidentity displacement has the full lower bound, even if the
trivial mode is small compared with the others when the bound is used. -/
theorem displacement_lower (v : G → ℂ) {δ : ℝ} (hd : 0 ≤ δ)
    (hb : ∀ χ, δ ≤ ‖mode χ v‖) (t : G) (ht : t ≠ 1) :
    2 * δ ^ 2 ≤ displacement v t := by
  classical
  letI : Fintype (G →* ℂˣ) := Fintype.ofEquiv G
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm.toEquiv
  let n : ℝ := Fintype.card (G →* ℂˣ)
  have hn : 0 < n := by
    unfold n
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (G →* ℂˣ) from ⟨1⟩))
  refine le_of_mul_le_mul_left ?_ hn
  calc
    n * (2 * δ ^ 2) =
        (∑ χ : G →* ℂˣ, ‖(χ (t⁻¹) : ℂ) - 1‖ ^ 2) * δ ^ 2 := by
      rw [dual_distance _ (inv_ne_one.mpr ht), mul_assoc]
    _ ≤ ∑ χ : G →* ℂˣ, ‖mode χ (fun g => v (t * g) - v g)‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum ?_
      intro χ _
      rw [mode_translation_sub, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (hb χ) _) (sq_nonneg _)
    _ = n * displacement v t := mode_parseval _

/-- BX109. A single open disc works for all nonidentity translations. -/
theorem displacement_near_one (V : G → ℂ → ℂ)
    (hc : ∀ g, ContinuousAt (V g) 1) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ χ, δ ≤ ‖mode χ (fun g => V g 1)‖) :
    (∀ t : G, t ≠ 1 → 2 * δ ^ 2 ≤ displacement (fun g => V g 1) t) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℂ, dist s 1 < r →
      ∀ t : G, t ≠ 1 → δ ^ 2 / 2 ≤ displacement (fun g => V g s) t := by
  have h₀ := displacement_lower (fun g => V g 1) hd.le hb
  refine ⟨h₀, ?_⟩
  have he : ∀ᶠ s in 𝓝 (1 : ℂ),
      ∀ t : G, t ≠ 1 → δ ^ 2 / 2 ≤ displacement (fun g => V g s) t := by
    refine eventually_all.mpr fun t => ?_
    by_cases ht : t = 1
    · exact Eventually.of_forall fun _ h => False.elim (h ht)
    have hcont : ContinuousAt (fun s => displacement (fun g => V g s) t) 1 := by
      unfold displacement
      refine tendsto_finsetSum
        (f := fun g s => ‖V (t * g) s - V g s‖ ^ 2)
        (a := fun g => ‖V (t * g) 1 - V g 1‖ ^ 2) Finset.univ ?_
      intro g _
      exact ((hc (t * g)).sub (hc g)).norm.pow 2
    have hlt : δ ^ 2 / 2 < displacement (fun g => V g 1) t := by
      refine lt_of_lt_of_le ?_ (h₀ t ht)
      nlinarith [sq_pos_of_pos hd]
    have hsmall : ∀ᶠ s in 𝓝 (1 : ℂ),
        δ ^ 2 / 2 < displacement (fun g => V g s) t :=
      hcont.tendsto.eventually_const_lt hlt
    exact hsmall.mono fun _ hs _ => le_of_lt hs
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r, hr, fun _ hs => h hs⟩

/-- The explicit separation constant of (180). -/
def modeMargin (M l D k : ℕ) : ℝ := ((D : ℝ) * (M : ℝ) ^ (l * (k * D)))⁻¹

/-- The scaled integral certificates for nontrivial modes give the advertised
simultaneous margin. The trivial mode is handled by trace normalization. -/
theorem scaled_displacement_near_one {P : Type*} [Field P] [NumberField P]
    (V : G → ℂ → ℂ) (hc : ∀ g, ContinuousAt (V g) 1)
    {M l r D k : ℕ} (σ : P →+* ℂ)
    (hM : 2 ≤ M) (hr : r ≤ D) (hD : 0 < D) (hd : Module.finrank ℚ P ≤ k * D)
    (hs : ∑ g, V g 1 = 1) (hne : ∀ χ, mode χ (fun g => V g 1) ≠ 0) (hrp : 0 < r)
    (hb : ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ x : P, IsIntegral ℤ x ∧
      σ x = (r : ℂ) * (M : ℂ) ^ l * mode χ (fun g => V g 1) ∧
      ∀ τ : P →+* ℂ, ‖τ x‖ ≤ (M : ℝ) ^ l) :
    (∀ t : G, t ≠ 1 →
      2 * modeMargin M l D k ^ 2 ≤ displacement (fun g => V g 1) t) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, dist s 1 < ε →
      ∀ t : G, t ≠ 1 → modeMargin M l D k ^ 2 / 2 ≤ displacement (fun g => V g s) t := by
  have hm : 0 < M := by omega
  have hm' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  refine displacement_near_one V hc (δ := modeMargin M l D k)
    (by unfold modeMargin; positivity) ?_
  intro χ
  by_cases hχ : χ = 1
  · subst χ
    rw [mode_one, hs, norm_one]
    unfold modeMargin
    rw [inv_le_iff_one_le_mul₀' (by positivity), mul_one]
    exact one_le_mul_of_one_le_of_one_le hd' (one_le_pow₀ hm')
  obtain ⟨x, hx, he, hu⟩ := hb χ hχ
  have hx' : x ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hrp.ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))) (hne χ)) he.symm
  exact scaled_integer_norm_lower σ hx hx' hM hr hD hd he hu

end
end HilbertXII.Dirichlet
