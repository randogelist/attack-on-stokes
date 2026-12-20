import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.FiniteEnergy

/-! A fixed overestimate of the coefficient energy incurs a positive
cost floor. This distinguishes a local test from the global criterion. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

variable {d : ℕ} {A B : ℝ}

private theorem first_trial (q : Fin d → ℝ) :
    ∃ x : ℝ, ‖trialCoeff q 0‖^2 = (1-x)^2 ∧ x^2 ≤ (d:ℝ) * coeffMass q := by
  by_cases hd : 0 < d
  · let o : Fin d := ⟨0,hd⟩
    have hc : trialCoeff q 0 = ((1 - q o : ℝ) : ℂ) := by
      unfold trialCoeff
      rw [Finset.sum_eq_single o]
      · simp [o, shiftCoeff, baseCoeff_zero]
      · intro i _ hi
        have hn : ¬ i.val ≤ 0 := by
          intro h
          apply hi
          exact Fin.ext (Nat.eq_zero_of_le_zero h)
        simp [shiftCoeff, hn]
      · exact fun h => False.elim (h (Finset.mem_univ _))
    have hm : (q o)^2 ≤ coeffMass q :=
      Finset.single_le_sum (f := fun i => (q i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ o)
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
    refine ⟨q o, ?_, hm.trans (le_mul_of_one_le_left (coeffMass_nonneg q) h1)⟩
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · have he : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    refine ⟨0, ?_, by simp⟩
    have hz : (∑ i : Fin 0, (q i : ℂ) * shiftCoeff baseCoeff i.val 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [trialCoeff, hz]
    simp

theorem finiteCost_floor (ha : BaseBound A) (hab : A ≤ B) (q : Fin d → ℝ) (L : ℕ) :
    (B-A) / (1 + (B-A)) ≤ finiteCost B q L := by
  obtain ⟨x, hx, hx'⟩ := first_trial q
  have hp : (1-x)^2 ≤ ∑ k ∈ Finset.range (L+d+1), ‖trialCoeff q k‖^2 := by
    rw [← hx]
    exact Finset.single_le_sum (f := fun k => ‖trialCoeff q k‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.succ_pos _))
  have hd : 0 ≤ B-A := sub_nonneg.mpr hab
  have hn := add_pos_of_pos_of_nonneg zero_lt_one hd
  calc
    _ ≤ (1-x)^2 + x^2*(B-A) := by
      apply (div_le_iff₀ hn).mpr
      nlinarith only [sq_nonneg ((1+(B-A))*x-1)]
    _ ≤ finiteCost B q L :=
      add_le_add hp (mul_le_mul hx' (sub_le_sub_left (ha L) B) hd
        (mul_nonneg (Nat.cast_nonneg _) (coeffMass_nonneg q)))

theorem smallCosts_force_exact (hb : BaseBound B) (h : SmallCosts B) :
    BaseEnergy B := by
  obtain ⟨A, ha, hab⟩ := hb.energy_le
  rcases hab.eq_or_lt with he | hlt
  · exact he ▸ ha
  · have hd : 0 < B-A := sub_pos.mpr hlt
    have hp := div_pos hd (add_pos zero_lt_one hd)
    obtain ⟨n, x, L, hs⟩ := h _ hp
    exact False.elim ((not_lt_of_ge (finiteCost_floor ha.bound hab x L)) hs)

theorem bounded_costs_iff (hb : BaseBound B) :
    SmallCosts B ↔ BaseEnergy B ∧ hardyDefect = 0 := by
  constructor
  · intro hs
    have he := smallCosts_force_exact hb hs
    exact ⟨he, (smallCosts_iff_defect_zero he).mp hs⟩
  · exact fun h => (smallCosts_iff_defect_zero h.1).mpr h.2

end PrimeRadialHeatIsometry.PrincipalBridge

end
