import TheEndOfRH.GL2LitSymClassical.Spine.Anchor

/-! LocalLaws from a decomposition into shifted unitary constituents.
No lift is assumed to exist. Both zero and nonzero shifts are allowed. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler GL2Mismatch Filter
open scoped NumberField Classical

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K}

/-- The two real exponents sum to zero. A complementary spherical trace
has absolute value r + 1/r. A tempered parameter has only zero real
exponents in every symmetric power, also in the presence of monodromy. -/
structure RankTwoData (D : Parameters K) where
  slope : CuspTwo K → Place K → ℝ
  radius : ∀ π v, D.theta π v = |slope π v|
  spectrum : ∀ π v n, 0 < n →
    D.exponents v (n+1) (D.symPower v n (D.source π v)) =
      Set.range fun j : Fin (n+1) =>
        ((n : ℝ) - (j.val : ℝ)) * |slope π v| + (j.val : ℝ) * (-|slope π v|)
  complementaryTrace : ∀ π w, w ∉ (representative π).bad →
    0 < D.theta π (.inl w) → ∃ r : ℝ, 0 < r ∧ ‖hecke π w‖ = r + 1/r

theorem RankTwoData.spherical (R : RankTwoData D) : SphericalTempered D := by
  intro π w hw hsmall
  have hn : 0 ≤ D.theta π (.inl w) := by rw [R.radius]; exact abs_nonneg _
  rcases hn.eq_or_lt with he | hp
  · exact he.symm
  obtain ⟨r, hr, htrace⟩ := R.complementaryTrace π w hw hp
  have hx : 1 / r < 2 - r := by linarith only [hsmall, htrace]
  have hy : 1 < (2 - r) * r := (div_lt_iff₀ hr).mp hx
  nlinarith only [hy, sq_nonneg (r-1)]

theorem RankTwoData.weight_set (R : RankTwoData D) (π : CuspTwo K)
    (v : Place K) (n : ℕ) (hn : 0 < n) :
    D.exponents v (n+1) (D.symPower v n (D.source π v)) = weights n (D.theta π v) := by
  rw [R.spectrum π v n hn, R.radius π v]
  unfold weights
  apply congrArg Set.range
  funext j
  ring

/-- At every place a unitary cuspidal constituent has opposite exponents
inside (-1/2,1/2). Its real global shift translates that support.
Repeated blocks and repeated exponents can be forgotten here. -/
structure Blocks (D : Parameters K) where
  shifts : ∀ d, D.Isobaric d → Set ℝ
  offsets : ∀ d, D.Isobaric d → ℝ → Place K → Set ℝ
  present : ∀ d A s, s ∈ shifts d A → ∀ v, (offsets d A s v).Nonempty
  bounded : ∀ d A s, s ∈ shifts d A → ∀ v y, y ∈ offsets d A s v → |y| < 1 / 2
  support : ∀ d A v x, x ∈ D.exponents v d (D.component d A v) ↔
    ∃ s ∈ shifts d A, ∃ y ∈ offsets d A s v, x = s + y ∨ x = s - y
  unshifted : ∀ d A, D.unitarySum d A ↔ ∀ s ∈ shifts d A, s = 0

/-- A single place with only zero exponents kills every real global shift. -/
theorem Blocks.center (B : Blocks D) (d : ℕ) (A : D.Isobaric d) (v : Place K)
    (hz : ∀ x ∈ D.exponents v d (D.component d A v), x = 0) : D.unitarySum d A := by
  apply (B.unshifted d A).mpr
  intro s hs
  obtain ⟨y, hy⟩ := B.present d A s hs v
  have hp := hz (s+y) ((B.support d A v _).mpr ⟨s, hs, y, hy, Or.inl rfl⟩)
  have hm := hz (s-y) ((B.support d A v _).mpr ⟨s, hs, y, hy, Or.inr rfl⟩)
  linarith only [hp, hm]

theorem Blocks.bound (B : Blocks D) (d : ℕ) (A : D.Isobaric d)
    (h : D.unitarySum d A) (v : Place K) (x : ℝ)
    (hx : x ∈ D.exponents v d (D.component d A v)) : |x| < 1 / 2 := by
  obtain ⟨s, hs, y, hy, he⟩ := (B.support d A v x).mp hx
  have hz := (B.unshifted d A).mp h s hs
  have hbound := B.bounded d A s hs v y hy
  rcases he with he | he
  · rw [he, hz, zero_add]
    exact hbound
  · rw [he, hz, zero_sub, abs_neg]
    exact hbound

theorem buildLocalLaws (R : RankTwoData D) (B : Blocks D)
    (means : AbelSelfPair K) : LocalLaws D where
  nonneg := by
    intro π v
    rw [R.radius]
    exact abs_nonneg _
  complementary := fun π v n _ hn => R.weight_set π v n hn
  unitary_bound := B.bound
  summands := by
    intro π n A hn hmatch
    have hmany := (temperedPrimes_of_abel means R.spherical).frequently π
    obtain ⟨w, hw, he⟩ := (hmany.and_eventually hmatch).exists
    apply B.center (n+1) A (.inl w)
    intro x hx
    unfold MatchAt at he
    rw [he, R.weight_set π (.inl w) n hn, hw] at hx
    obtain ⟨j, hj⟩ := hx
    simpa only [mul_zero] using hj.symm

end R07GL2.LitSym
end
