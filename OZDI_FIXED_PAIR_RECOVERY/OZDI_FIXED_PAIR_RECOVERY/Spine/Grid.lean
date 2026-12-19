import OZDI_FIXED_PAIR_RECOVERY.Spine.Components
import OZDI_FIXED_PAIR_RECOVERY.Spine.Continue

/-! Continuation of a conjugated germ, followed by two disjoint grids.
Even points fix the phase and the reflected perturbation. Odd points then
kill the positive perturbation, without cancellation at a tangent zero. -/

noncomputable section
namespace OZDI.FixedPair
open Filter Polynomial
open scoped Topology

def large (k m : ℕ) := riemannZeta (2 * (k : ℂ) + 1 - 2 * (m : ℂ))
def small (k m : ℕ) := riemannZeta (2 * (k : ℂ) + 1 + 2 * (m : ℂ))
def middle (k m : ℕ) := riemannZeta (-(2 * (k : ℂ)) + 2 * (m : ℂ)) / (2 * (m : ℂ))

def evenL (k : ℕ) (V : Polynomial ℂ) (l : ℂ) (m : ℕ) :=
  (l * (m : ℂ)) * ((middle k m + V.eval (2 * (m : ℂ))) * V.eval (-(2 * (m : ℂ))))

def evenR (k : ℕ) (U P : Polynomial ℂ) (m : ℕ) :=
  P.eval (2 * (m : ℂ)) * (large k m + U.eval (2 * (m : ℂ))) *
    (small k m + U.eval (-(2 * (m : ℂ))))

def Grid (k : ℕ) (σ : ℂ ≃+* ℂ) (U V P : Polynomial ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, lhs k V (σ (Real.pi : ℂ)) (n : ℂ) =
    rhs k U P (σ (Real.pi : ℂ)) (n : ℂ)

theorem grid_exists (k : ℕ) (hg : ReflectionGerm k)
    (σ : ℂ ≃+* ℂ) (U V : Polynomial ℂ) (hU : Changes σ (A k) U)
    (hV : Changes σ (B k) V) : ∃ P : Polynomial ℂ, P ≠ 0 ∧ Grid k σ U V P := by
  obtain ⟨P,hP,h⟩ := hg σ U V hU hV
  obtain ⟨hl,hr⟩ := regular k U V P (σ (Real.pi : ℂ))
  exact ⟨P,hP,continue_nat (singular k) hl hr h⟩

theorem grid_even (k : ℕ) (σ : ℂ ≃+* ℂ) (U V P : Polynomial ℂ)
    (h : Grid k σ U V P) :
    SampleIdentity σ (evenL k V (σ (Real.pi : ℂ))) (evenR k U P) := by
  have ht : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  unfold Grid at h
  unfold SampleIdentity
  filter_upwards [ht.eventually h, neg_samples k] with m hm hz
  change lhs k V _ ((2*m : ℕ) : ℂ) = rhs k U P _ ((2*m : ℕ) : ℂ) at hm
  simp only [lhs, rhs, plusBranch, minusBranch, Nat.cast_mul, Nat.cast_ofNat,
    hz, zero_add, sub_neg_eq_add, show 2 * (m : ℂ) / 2 = (m : ℂ) by ring] at hm
  exact hm

def oddL (k : ℕ) (V : Polynomial ℂ) (l : ℂ) (m : ℕ) :=
  (l * ((m : ℂ) + 1 / 2)) *
    (minusBranch k V (2 * (m : ℂ) + 1) * minusBranch k V (-(2 * (m : ℂ) + 1)))

def oddR (k : ℕ) (U P : Polynomial ℂ) (m : ℕ) :=
  P.eval (2*(m:ℂ)+1) * U.eval (2*(m:ℂ)+1) *
    (riemannZeta (2*(k:ℂ)+1+(2*(m:ℂ)+1)) + U.eval (-(2*(m:ℂ)+1)))

theorem grid_odd (k : ℕ) (σ : ℂ ≃+* ℂ) (U V P : Polynomial ℂ)
    (h : Grid k σ U V P) (hθ : σ theta = theta) :
    ∀ᶠ m : ℕ in atTop, oddR k U P m = 0 := by
  have ht : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  unfold Grid at h
  refine odd_samples_zero σ (oddL k V (σ (Real.pi : ℂ))) (oddR k U P) ?_ hθ
  filter_upwards [ht.eventually h, odd_samples k] with m hm hz
  change lhs k V _ ((2*m+1 : ℕ) : ℂ) = rhs k U P _ ((2*m+1 : ℕ) : ℂ) at hm
  simp only [lhs, rhs, plusBranch, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat, hz, zero_add, sub_neg_eq_add,
    show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring] at hm
  exact hm

theorem phase_limit (k : ℕ) (σ : ℂ ≃+* ℂ) (U V P : Polynomial ℂ)
    (hP : P ≠ 0) (h : Grid k σ U V P) : TangentLimit σ := by
  have hn : Tendsto (fun m : ℕ => ‖2 * (m : ℂ)‖) atTop atTop := by
    simp only [norm_mul, Complex.norm_two, Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two
  have hd (Q : Polynomial ℂ) :
      Tendsto (fun m : ℕ => ‖Q.eval (2 * (m : ℂ)) / large k m‖ * (4 : ℝ)^m)
        atTop (𝓝 0) := by
    have hh := (reflect_grows_exp k Q (2 : ℂ)).norm
    simp only [norm_zero, norm_div, norm_mul, norm_pow, Complex.norm_two, pow_mul,
      show (2:ℝ)^2 = 4 by norm_num] at hh
    refine hh.congr' (Eventually.of_forall ?_)
    intro m
    simp only [norm_div, large]
    ring
  obtain ⟨hnz,ht⟩ := sample_domination U V P (large k) (small k) (middle k)
    (σ (Real.pi : ℂ)) (reflect_grows k).1 hd (small_branch_inverse k U)
    (tendsto_neg_shift k) (nonzero_eval_floor P hP hn)
  exact tangentLimit_of_samples σ _ _ (grid_even k σ U V P h) hnz ht

theorem rigid_of_germ (k : ℕ) (hg : ReflectionGerm k) : Rigid k := by
  intro σ U V hU hV
  obtain ⟨P,hP,h⟩ := grid_exists k hg σ U V hU hV
  obtain ⟨U',hu⟩ := inverse_change σ _ _ hU
  obtain ⟨V',hv⟩ := inverse_change σ _ _ hV
  obtain ⟨Q,hQ,h'⟩ := grid_exists k hg σ.symm U' V' hu hv
  have hθ : σ theta = theta := theta_fixed σ (phase_limit k σ U V P hP h)
    (phase_limit k σ.symm U' V' Q hQ h')
  have hzero := samples_zero_of_theta_fixed σ _ _ (grid_even k σ U V P h) hθ
  refine ⟨kill_U k U P hP (grid_odd k σ U V P h hθ),
    kill_V V (middle k) (tendsto_neg_shift k) (eventually_neg_shift_ne k) ?_⟩
  have hp : σ (Real.pi : ℂ) ≠ 0 :=
    (map_ne_zero_iff σ σ.injective).mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  filter_upwards [hzero, eventually_gt_atTop (0 : ℕ)] with m hm hm0
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hp (Nat.cast_ne_zero.mpr hm0.ne'))

end OZDI.FixedPair
