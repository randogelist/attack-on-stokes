import RiemannWetzel.Spine.Replacement

/-!
The response of a finite block, measured in the original complex variable.
We work with analytic orders, so a zero outside the movable block can have
any multiplicity. The map to the squared variable is ramified at the center.
-/
noncomputable section
namespace RiemannWetzel.Spectrum.JetStep
open Set Polynomial
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {D : Spectrum} {b : Config} {B : Finset ℕ}

def node (s : ℂ) : ℂ := (s - half)^2

def ram (s : ℂ) : ℕ := if s = half then 2 else 1

def pivot (s : ℂ) : Fn := fun z => node z - node s

def evalSq (L : ℂ[X]) : Fn := fun z => L.eval (node z)

def wave (D : Spectrum) (b : Config) (B : Finset ℕ) (V : ℝ[X]) : Fn :=
  D.blockBase b B * atSquare V

def line (t : ℝ × ℝ) : Fn := fun z => (t.1 : ℂ) + (t.2 : ℂ) * node z

theorem at_of_diff {f : Fn} (hf : Differentiable ℂ f) (s : ℂ) : AnalyticAt ℂ f s :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr hf s (mem_univ _)

theorem evalSq_diff (L : ℂ[X]) : Differentiable ℂ (evalSq L) :=
  L.differentiable.comp (show Differentiable ℂ node by unfold node; fun_prop)

theorem square_diff (V : ℝ[X]) : Differentiable ℂ (atSquare V) :=
  evalSq_diff (V.map Complex.ofRealHom)

theorem wave_diff (hb : D.Box b) (B : Finset ℕ) (V : ℝ[X]) :
    Differentiable ℂ (wave D b B V) :=
  (blockBase_entire hb B).mul (square_diff V)

/-- The squared coordinate has local degree one except at the center. -/
theorem pivot_order (s : ℂ) : analyticOrderAt (pivot s) s = (ram s : ℕ∞) := by
  by_cases hs : s = half
  · subst s
    have e : pivot half = ((fun z : ℂ => z - half) ^ (2 : ℕ)) := by
      funext z
      simp only [pivot, node, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        sub_zero, Pi.pow_apply]
    rw [e, analyticOrderAt_centeredMonomial]
    simp [ram]
  · have hd : HasDerivAt (pivot s) (2 * (s-half)) s := by
      have hsq : HasDerivAt (fun z : ℂ => (z - half)^2) (2 * (s - half)) s := by
        refine (((hasDerivAt_id' s).sub_const half).pow 2).congr_deriv ?_
        norm_num
      exact hsq.sub_const (node s)
    have ha : AnalyticAt ℂ (pivot s) s := by unfold pivot node; fun_prop
    have hne : deriv (pivot s) s ≠ 0 := by
      rw [hd.deriv]
      exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
    rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [pivot]) hne]
    simp [ram, hs]

/-- Pull a factored polynomial back along the squared coordinate. -/
theorem square_order (s : ℂ) (V : ℝ[X]) (L : ℂ[X]) (m : ℕ)
    (hV : V.map Complex.ofRealHom = (X - C (node s))^m * L) :
    analyticOrderAt (atSquare V) s =
      (↑(m * ram s) : ℕ∞) + analyticOrderAt (evalSq L) s := by
  have he : atSquare V = pivot s ^ m * evalSq L := by
    funext z
    rw [atSquare, hV]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      Pi.mul_apply, Pi.pow_apply, pivot, evalSq, node]
  have hp : AnalyticAt ℂ (pivot s) s := by unfold pivot node; fun_prop
  rw [he, analyticOrderAt_mul (hp.pow m) (at_of_diff (evalSq_diff L) s),
    analyticOrderAt_pow hp m, pivot_order, nsmul_eq_mul, ENat.natCast_mul]

/-- With the selected monic factor a unit at the target, extraction preserves order. -/
theorem base_order (hb : D.Box b) {s : ℂ}
    (hne : atSquare (monicPart b B) s ≠ 0) :
    analyticOrderAt (D.blockBase b B) s = analyticOrderAt (D.curve b) s := by
  have he : D.curve b = D.blockBase b B * atSquare (monicPart b B) :=
    funext (separate hb B)
  have ha := at_of_diff (square_diff (monicPart b B)) s
  rw [he, analyticOrderAt_mul (at_of_diff (blockBase_entire hb B) s) ha,
    ha.analyticOrderAt_eq_zero.mpr hne, add_zero]

/-- Pick the mask multiplicity from the first nonzero derivative. -/
theorem target_gap (hb : D.Box b) (s : ℂ) (k : ℕ)
    (hn : iteratedDeriv k (D.curve b) s ≠ 0)
    (he : s = half → Even k) :
    ∃ m : ℕ, analyticOrderAt (D.curve b) s + (↑(m * ram s) : ℕ∞) = k := by
  by_cases hs : s = half
  · obtain ⟨m, hm⟩ := he hs
    refine ⟨m, ?_⟩
    subst s
    have ha := at_of_diff (D.bx04_entire hb) half
    rw [ha.analyticOrderAt_eq_zero.mpr (D.bx04_center hb), zero_add]
    rw [ram, if_pos rfl, mul_two, hm]
  · have hh : ∃ r : ℕ, iteratedDeriv r (D.curve b) s ≠ 0 := ⟨k,hn⟩
    let r := Nat.find hh
    have hr : r ≤ k := Nat.find_min' hh hn
    have hro : analyticOrderAt (D.curve b) s = (r : ℕ∞) := by
      refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := r)
        (at_of_diff (D.bx04_entire hb) s)).mpr ⟨?_, Nat.find_spec hh⟩
      intro i hi
      exact not_not.mp (Nat.find_min hh hi)
    refine ⟨k-r, ?_⟩
    rw [hro, ram, if_neg hs, mul_one, ← ENat.natCast_add, Nat.add_sub_of_le hr]

/-- The selected perturbation contributes first in order k. -/
theorem target_response (hb : D.Box b) {s : ℂ} {V : ℝ[X]} {L : ℂ[X]} {k m : ℕ}
    (hne : atSquare (monicPart b B) s ≠ 0)
    (hgap : analyticOrderAt (D.curve b) s + (↑(m * ram s) : ℕ∞) = k)
    (hV : V.map Complex.ofRealHom = (X - C (node s))^m * L) (hL : L.eval (node s) ≠ 0) :
    (∀ i < k, iteratedDeriv i (wave D b B V) s = 0) ∧
      iteratedDeriv k (wave D b B V) s ≠ 0 := by
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := k)
    (at_of_diff (wave_diff hb B V) s)).mp
  have ha := at_of_diff (evalSq_diff L) s
  unfold wave
  rw [analyticOrderAt_mul (at_of_diff (blockBase_entire hb B) s)
        (at_of_diff (square_diff V) s),
      base_order hb hne, square_order s V L m hV, ha.analyticOrderAt_eq_zero.mpr hL, add_zero]
  exact hgap

/-- At a protected orbit the mask suffices even without knowing the tail order. -/
theorem protected_response (hb : D.Box b) (B : Finset ℕ) (V : ℝ[X]) (s : ℂ) (d : ℕ)
    (hV : ((X - C (node s)) * (X - C (conj (node s))))^d ∣ V.map Complex.ofRealHom) :
    ∀ i < d, iteratedDeriv i (wave D b B V) s = 0 := by
  obtain ⟨L, hL⟩ := hV
  rw [mul_pow, mul_assoc] at hL
  have hram : d ≤ d * ram s := by
    unfold ram
    split <;> omega
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := d)
    (at_of_diff (wave_diff hb B V) s)).mp
  unfold wave
  rw [analyticOrderAt_mul (at_of_diff (blockBase_entire hb B) s)
        (at_of_diff (square_diff V) s),
      square_order s V _ d hL]
  exact (ENat.natCast_le_natCast.mpr hram).trans
    ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_left bot_le))

/-- Leibniz at the first possible nonzero derivative, including order zero. -/
theorem leading {F G : Fn} {k : ℕ} {s : ℂ} (hF : AnalyticAt ℂ F s) (hG : AnalyticAt ℂ G s)
    (h : ∀ i < k, iteratedDeriv i F s = 0) :
    iteratedDeriv k (F * G) s = iteratedDeriv k F s * G s := by
  rw [iteratedDeriv_mul (n := k) hF.contDiffAt hG.contDiffAt,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro j hj hjk
    have hj' : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hjk
    rw [h j hj', mul_zero, zero_mul]

theorem perturbed_deriv (hb : D.Box b) (B : Finset ℕ) (V : ℝ[X]) (t : ℝ × ℝ)
    (s : ℂ) (k : ℕ) (h : ∀ i < k, iteratedDeriv i (wave D b B V) s = 0) :
    iteratedDeriv k (D.perturbed b B V t) s =
       iteratedDeriv k (D.curve b) s + iteratedDeriv k (wave D b B V) s *
         ((t.1 : ℂ) + (t.2 : ℂ) * node s) := by
  have hW := at_of_diff (wave_diff hb B V) s
  have hL : AnalyticAt ℂ (line t) s := by unfold line node; fun_prop
  change iteratedDeriv k (D.curve b + wave D b B V * line t) s =
    iteratedDeriv k (D.curve b) s + iteratedDeriv k (wave D b B V) s * line t s
  rw [iteratedDeriv_add (n := k) (at_of_diff (D.bx04_entire hb) s).contDiffAt (hW.mul hL).contDiffAt,
    leading hW hL h]

end RiemannWetzel.Spectrum.JetStep
end
