import PreLean.Spine.Admission.PAHVRBRDiagonalTest
import PreLean.Spine.Admission.PAHVRProduct
import PreLean.Spine.Admission.PAHVRBRRank

/-!
Fixed-site tests for ordinary odd zeta values. The fresh index in the
cofinal criterion is auxiliary. The prescribed value always stays fixed.
The square alternative uses only rational independence of 1, y and y².
No numerical independence theorem is imported.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter MvPolynomial

def Z (k : ℕ) : ℂ := zetaJet (k, 0)
def OutsideQ (x : ℂ) : Prop := ∀ q : ℚ, x ≠ (q : ℂ)

/-- Rational independence of 1, u and v. -/
def FreePair (u v : ℂ) : Prop :=
  ∀ a b q : ℚ, (a : ℂ) * u + (b : ℂ) * v = (q : ℂ) → a = 0 ∧ b = 0

def mix (x y : ℂ) (r : ℚ) : ℂ := x + (r : ℂ) * y

theorem mix_free {x y : ℂ} {r s : ℚ} (h : FreePair x y) (hrs : r ≠ s) :
    FreePair (mix x y r) (mix x y s) := by
  intro a b q he
  obtain ⟨hl, hr⟩ := h (a + b) (a * r + b * s) q (by
    rw [← he]
    unfold mix
    push_cast
    ring)
  have hb : b = -a := eq_neg_of_add_eq_zero_right hl
  have haz : a * (r - s) = 0 := by
    rw [mul_sub]
    simpa [hb, sub_eq_add_neg] using hr
  have ha := (mul_eq_zero.mp haz).resolve_right (sub_ne_zero.mpr hrs)
  exact ⟨ha, by simpa [ha] using hb⟩

/-- A single successful pair is a certificate for the prescribed old site. -/
theorem outside_of_mix {x y : ℂ} {r s : ℚ} (hrs : r ≠ s)
    (h : FreePair (mix x y r) (mix x y s)) : OutsideQ x := by
  intro q hq
  obtain ⟨hs, hr⟩ := h s (-r) ((s - r) * q) (by
    unfold mix
    rw [hq]
    push_cast
    ring)
  exact hrs ((neg_eq_zero.mp hr).trans hs.symm)

theorem free_of_escape {x y : ℂ} (hx : OutsideQ x) (W : Submodule ℚ ℂ)
    (h1 : (1 : ℂ) ∈ W) (hw : x ∈ W) (hy : y ∉ W) : FreePair x y := by
  intro a b q he
  have hb : b = 0 := by
    by_contra hb
    apply hy
    apply (W.smul_mem_iff hb).mp
    have hm := W.sub_mem (W.smul_mem q h1) (W.smul_mem a hw)
    rw [Rat.smul_def, eq_sub_of_add_eq' he]
    simpa only [Rat.smul_def, mul_one] using hm
  refine ⟨?_, hb⟩
  by_contra ha
  apply hx (q / a)
  rw [Rat.cast_div, eq_div_iff (by exact_mod_cast ha : (a : ℂ) ≠ 0), mul_comm]
  simpa [hb] using he

/-- One escaping site works for every pair of unequal rational slopes at once. -/
theorem cofinal_all_slopes (hBR : CX_BR) (k : ℕ) (hk : OutsideQ (Z k)) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ k < n ∧ ∀ r s : ℚ, r ≠ s →
      FreePair (mix (Z k) (Z n) r) (mix (Z k) (Z n) s) := by
  let W := Submodule.span ℚ ({1, Z k} : Set ℂ)
  have hW : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ (Set.Finite.insert _ (Set.finite_singleton _))
  obtain ⟨n, hn, hne⟩ := hBR.cofinal_escape W hW (max K (k+1))
  have h1 : (1 : ℂ) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hw : Z k ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hp : FreePair (Z k) (Z n) := free_of_escape hk W h1 hw hne
  exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn,
    fun _ _ hrs => mix_free hp hrs⟩

theorem fixed_iff_cofinal_mix (hBR : CX_BR) (k : ℕ) (r s : ℕ → ℚ)
    (hne : ∀ n, k < n → r n ≠ s n) :
    OutsideQ (Z k) ↔ ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ k < n ∧
      FreePair (mix (Z k) (Z n) (r n)) (mix (Z k) (Z n) (s n)) := by
  constructor
  · intro hk K
    obtain ⟨n, hn, hkn, hall⟩ := cofinal_all_slopes hBR k hk K
    exact ⟨n, hn, hkn, hall _ _ (hne n hkn)⟩
  · intro h
    obtain ⟨n, _, hkn, hp⟩ := h 0
    exact outside_of_mix (hne n hkn) hp

/-- If the free-pair test fails at an irrational x, the other entry is affine in x. -/
theorem affine_of_failure {x y : ℂ} (hx : OutsideQ x) (h : ¬ FreePair x y) :
    ∃ a b : ℚ, y = (a : ℂ) + (b : ℂ) * x := by
  by_contra hn
  let W := Submodule.span ℚ ({1, x} : Set ℂ)
  have h1 : (1 : ℂ) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hw : x ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply h
  apply free_of_escape hx W h1 hw
  intro hy
  apply hn
  let U : Submodule ℚ ℂ :=
    { carrier := {z | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * x}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        refine ⟨a+c,b+d,?_⟩
        push_cast
        ring
      smul_mem' := by
        rintro c _ ⟨a,b,rfl⟩
        refine ⟨c*a,c*b,?_⟩
        rw [Rat.smul_def]
        push_cast
        ring }
  have hsub : W ≤ U := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, 1, by simp⟩
  exact hsub hy

/-- Two rationally independent directions suffice. No field independence is used. -/
theorem two_directions {x y z : ℂ} (hx : OutsideQ x) (hy : FreePair y z) :
    FreePair x y ∨ FreePair x z := by
  by_cases h : FreePair x y
  · exact Or.inl h
  right
  by_contra h2
  obtain ⟨a,b,hb⟩ := affine_of_failure hx h
  obtain ⟨c,d,hd⟩ := affine_of_failure hx h2
  have hb0 : b ≠ 0 := by
    intro he
    have h1 := (hy 1 0 a (by simpa [he] using hb)).1
    exact one_ne_zero h1
  have hm : (d : ℂ) * y + ((-b : ℚ) : ℂ) * z = ((d*a-b*c : ℚ) : ℂ) := by
    rw [hd, hb]
    push_cast
    ring
  exact hb0 (neg_eq_zero.mp (hy d (-b) (d*a-b*c) hm).2)

/-- The two tests work at every auxiliary value with no relation of degree ≤ 2.
    In particular any transcendental site meets the auxiliary hypothesis. -/
theorem two_powers {x y : ℂ} (hx : OutsideQ x) (hy : FreePair y (y^2)) :
    FreePair x y ∨ FreePair x (y^2) :=
  two_directions hx hy

theorem power_mix_iff {x y : ℂ} {r s : ℚ} (hrs : r ≠ s)
    (hy : FreePair y (y^2)) :
    OutsideQ x ↔ FreePair (mix x y r) (mix x y s) ∨
      FreePair (mix x (y^2) r) (mix x (y^2) s) := by
  constructor
  · intro hx
    exact (two_powers hx hy).imp (fun h => mix_free h hrs) (fun h => mix_free h hrs)
  · exact fun h => h.elim (outside_of_mix hrs) (outside_of_mix hrs)

def affine (k : ℕ) (q : ℚ) : Poly := X (k, 0) - C q

theorem affine_relation (k : ℕ) (q : ℚ) :
    Relation (affine k q) ↔ Z k = (q : ℂ) := by
  simp only [relation_iff_eval_eq_zero, affine, map_sub, sub_eq_zero, evalP, aeval_X,
    aeval_C, Z]
  rfl

/-- Test the old site k even when the multiplier index goes to infinity. -/
theorem fixed_iff_diagonal (k : ℕ) :
    OutsideQ (Z k) ↔ ∀ q : ℚ, ∃ᶠ N in atTop,
      1 < ‖brRead (brCentered N * affine k q) N‖ := by
  constructor
  · intro hk q
    apply Eventually.frequently
    filter_upwards [brRead_diagonal_test (affine k q)] with N hN
    exact (hN N le_rfl).mpr (fun h => hk q ((affine_relation k q).mp h))
  · intro h q he
    apply h q
    filter_upwards [brRead_diagonal_test (affine k q)] with N hN
    exact fun hn => (hN N le_rfl).mp hn ((affine_relation k q).mpr he)

/-- A relation forces the anchored response to equal the anchor itself. -/
theorem anchor_response (k : ℕ) (q : ℚ) (hp : Relation (affine k q)) (j : ℕ) :
    gradient (X (j, 0) * affine k q) (k, 0) = Z j := by
  rw [gradient_mul_of_relation _ _ hp]
  simp [gradient, affine, evalP, Z]

/-- With one known irrational anchor, only the indicated response needs rational descent.
    Descent is the remaining hypothesis on the right, with no assertion that it holds. -/
theorem fixed_iff_anchor_descent (k j : ℕ) (hj : OutsideQ (Z j)) :
    OutsideQ (Z k) ↔ ∀ q : ℚ, Relation (affine k q) →
      ∃ r : ℚ, gradient (X (j, 0) * affine k q) (k, 0) = (r : ℂ) := by
  constructor
  · intro hk q hp
    exact (hk q ((affine_relation k q).mp hp)).elim
  · intro h q he
    have hp := (affine_relation k q).mpr he
    obtain ⟨r, hr⟩ := h q hp
    exact hj r ((anchor_response k q hp j).symm.trans hr)

#print axioms fixed_iff_cofinal_mix
#print axioms power_mix_iff
#print axioms fixed_iff_diagonal
#print axioms fixed_iff_anchor_descent

end Secondgen.Admission.Anchored

end
