import FRONTIER10C.DifferentialFieldAlgebra
import FRONTIER10C.DMDetect

/-! Coordinate derivatives and finite dependence of rational expressions. -/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open scoped Classical

private theorem partial_exists (i : Label) :
    ∃ d : Derivation ℚ K K, ∀ j : Label, d (gen j) = if j = i then 1 else 0 := by
  letI : Algebra.FormallyEtale RingPoly K :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors RingPoly)
  obtain ⟨d,hd⟩ := extend_derivation_of_formallyEtale K
    (MvPolynomial.pderiv i : Derivation ℚ RingPoly RingPoly)
  refine ⟨d, fun j => ?_⟩
  rw [gen, hd]
  split_ifs with h
  · rw [h, MvPolynomial.pderiv_X_self, map_one]
  · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]

def jetPartial (i : Label) : Derivation ℚ K K := Classical.choose (partial_exists i)

@[simp] theorem jetPartial_gen (i j : Label) :
    jetPartial i (gen j) = if j = i then 1 else 0 :=
  Classical.choose_spec (partial_exists i) j

theorem deriv_rat_zero (d : Derivation ℚ K K) (q : ℚ) : d (q : K) = 0 := by
  rw [← eq_ratCast (algebraMap ℚ K) q]
  exact d.map_algebraMap q

/-- A finite set controlling the value of every derivation at x. -/
theorem finite_deriv_data (x : K) :
    ∃ S : Finset Label, ∀ d e : Derivation ℚ K K,
      (∀ i ∈ S, d (gen i) = e (gen i)) → d x = e x := by
  refine field_induction (motive := fun y => ∃ S : Finset Label,
    ∀ d e : Derivation ℚ K K, (∀ i ∈ S, d (gen i) = e (gen i)) → d y = e y)
      x ?_ ?_ ?_ ?_ ?_
  · intro q
    exact ⟨∅, fun d e _ => (deriv_rat_zero d q).trans (deriv_rat_zero e q).symm⟩
  · intro i
    exact ⟨{i}, fun _ _ h => h i (Finset.mem_singleton_self i)⟩
  · rintro a b ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun d e h => ?_⟩
    rw [map_add, map_add, hS d e (fun i hi => h i (Finset.mem_union_left _ hi)),
      hT d e (fun i hi => h i (Finset.mem_union_right _ hi))]
  · rintro a b ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun d e h => ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz,
      hS d e (fun i hi => h i (Finset.mem_union_left _ hi)),
      hT d e (fun i hi => h i (Finset.mem_union_right _ hi))]
  · rintro a b _ ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨S ∪ T, fun d e h => ?_⟩
    rw [Derivation.leibniz_div, Derivation.leibniz_div,
      hS d e (fun i hi => h i (Finset.mem_union_left _ hi)),
      hT d e (fun i hi => h i (Finset.mem_union_right _ hi))]

theorem finite_partials (x : K) :
    ∃ S : Finset Label, ∀ i, jetPartial i x ≠ 0 → i ∈ S := by
  obtain ⟨S,hS⟩ := finite_deriv_data x
  refine ⟨S, fun i hi => ?_⟩
  by_contra hn
  apply hi
  refine (hS (jetPartial i) 0 ?_).trans (Derivation.zero_apply _)
  intro j hj
  have hji : j ≠ i := fun e => hn (e ▸ hj)
  rw [jetPartial_gen, if_neg hji, Derivation.zero_apply]

theorem ext_jet_deriv {d e : Derivation ℚ K K}
    (h : ∀ i, d (gen i) = e (gen i)) : d = e := by
  apply Derivation.ext
  intro x
  obtain ⟨S,hS⟩ := finite_deriv_data x
  exact hS d e (fun i _ => h i)

private theorem coord_sum_apply (S : Finset Label) (d : Derivation ℚ K K) (y : K) :
    (∑ i ∈ S, d (gen i) • jetPartial i : Derivation ℚ K K) y =
      ∑ i ∈ S, d (gen i) * jetPartial i y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, ih]

theorem finite_chain (x : K) :
    ∃ S : Finset Label, ∀ d : Derivation ℚ K K,
      d x = ∑ i ∈ S, d (gen i) * jetPartial i x := by
  obtain ⟨S,hS⟩ := finite_deriv_data x
  refine ⟨S, fun d => ?_⟩
  rw [← coord_sum_apply]
  refine hS d _ ?_
  intro j hj
  rw [coord_sum_apply]
  simp [jetPartial_gen, hj]

private theorem kill_delta (i j : Label) : D (jetPartial i (gen j)) = 0 := by
  rw [jetPartial_gen]
  split <;> simp [Derivation.map_one_eq_zero]

/-- At the bottom order the commutator vanishes. -/
theorem partial_D_zero (b : Den × Branch) (x : K) :
    jetPartial (b,0) (D x) = D (jetPartial (b,0) x) := by
  have h : ⁅jetPartial (b,0), D⁆ = (0 : Derivation ℚ K K) := by
    apply ext_jet_deriv
    intro i
    rw [Derivation.commutator_apply, kill_delta, D_gen, jetPartial_gen]
    simp [nextJet]
  have he := Derivation.congr_fun h x
  rw [Derivation.commutator_apply, Derivation.zero_apply] at he
  exact sub_eq_zero.mp he

/-- At higher orders the commutator is the preceding coordinate derivative. -/
theorem partial_D_succ (b : Den × Branch) (n : ℕ) (x : K) :
    jetPartial (b,n+1) (D x) = D (jetPartial (b,n+1) x) + jetPartial (b,n) x := by
  have h : ⁅jetPartial (b,n+1), D⁆ = jetPartial (b,n) := by
    apply ext_jet_deriv
    rintro ⟨c,k⟩
    rw [Derivation.commutator_apply, kill_delta, D_gen]
    simp [nextJet]
  have he := Derivation.congr_fun h x
  rw [Derivation.commutator_apply] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- Test whether a shift involves a chosen variable, including the case
where the variable lies outside the image of the relabelling. -/
theorem partial_shift_rule (r : Factor) (i : Label) (d : Derivation ℚ K K)
    (hd : ∀ j, jetPartial i (gen (move r j)) = shift r (d (gen j))) (x : K) :
    jetPartial i (shift r x) = shift r (d x) := by
  refine field_induction (motive := fun y =>
    jetPartial i (shift r y) = shift r (d y)) x ?_ ?_ ?_ ?_ ?_
  · intro q
    rw [map_ratCast, deriv_rat_zero, deriv_rat_zero, map_zero]
  · intro j
    rw [shift_gen, hd]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro a b ha hb
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ha, hb]
  · intro a b _ ha hb
    simp only [map_div₀, Derivation.leibniz_div, smul_eq_mul, map_inv₀, map_pow,
      map_sub, map_mul, ha, hb]

theorem partial_shift (r : Factor) (i : Label) (x : K) :
    jetPartial (move r i) (shift r x) = shift r (jetPartial i x) := by
  apply partial_shift_rule
  intro j
  simp only [jetPartial_gen, (move_injective r).eq_iff]
  split <;> simp

theorem partial_shift_preimage {r : Factor} {i : Label} {x : K}
    (h : jetPartial i (shift r x) ≠ 0) :
    ∃ j, move r j = i ∧ jetPartial j x ≠ 0 := by
  by_cases hi : ∃ j, move r j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [partial_shift] at h
    exact ⟨j,rfl,fun e => h (by rw [e,map_zero])⟩
  · exfalso
    apply h
    have hz : ∀ j, jetPartial i (gen (move r j)) = shift r ((0 : Derivation ℚ K K) (gen j)) := by
      intro j
      rw [jetPartial_gen, if_neg (fun e => hi ⟨j,e⟩), Derivation.zero_apply, map_zero]
    rw [partial_shift_rule r i 0 hz x, Derivation.zero_apply, map_zero]

end
end FRONTIER10C.DTA
