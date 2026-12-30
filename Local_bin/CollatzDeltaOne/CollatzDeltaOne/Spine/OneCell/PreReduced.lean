import CollatzDeltaOne.Spine.OneCell.Extension

/-! Resolve zero inputs and the initial range before the integer
comparison. Keep the two enormous constant factors symbolic. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false

/-- A decision using just the input sizes. None means a comparison is needed. -/
def precheck (m X : ℕ) : Option Bool :=
  if m = 0 ∨ X = 0 then some false
  else if seedRange X = true then some true else none

noncomputable def reducedCheck (m X T : ℕ) : Bool :=
  match precheck m X with
  | some answer => answer
  | none => crossCheck cutNum cutDen m X (witnessed X T).card

private theorem reserve_nonneg (q l : ℕ) : 0 ≤ rationalReserve q l := by
  unfold rationalReserve
  positivity

private theorem zero_test (p : ℚ) (hp : 0 ≤ p) (m X T : ℕ) (h : m = 0 ∨ X = 0) :
    ¬ prefixCheck p m X T = true := by
  rw [prefixCheck,decide_eq_true_eq]
  rcases h with rfl | rfl
  · simp only [logFloor,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,div_zero,add_zero,
      mul_zero,zero_mul]
    exact not_lt_of_ge hp
  · simp only [Nat.cast_zero,div_zero,mul_zero]
    exact not_lt_of_ge hp

theorem seed_test {m X : ℕ} (hm : 0 < m) (hx : 0 < X)
    (hs : seedRange X = true) (T : ℕ) :
    prefixCheck (rationalReserve Q L) m X T = true :=
  initial_any_time m X T hm hx (initial_range X ((seedRange_iff X).mp hs))

theorem reduced_iff (m X T : ℕ) :
    reducedCheck m X T = true ↔ prefixCheck (rationalReserve Q L) m X T = true := by
  by_cases hz : m = 0 ∨ X = 0
  · have hn := zero_test (rationalReserve Q L) (reserve_nonneg Q L) m X T hz
    have hc : precheck m X = some false := by rw [precheck,if_pos hz]
    rw [reducedCheck,hc]
    change false = true ↔ _
    exact ⟨fun h => ((by decide : false ≠ true) h).elim,fun h => (hn h).elim⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he => hz (Or.inl he))
  have hx : 0 < X := Nat.pos_of_ne_zero (fun he => hz (Or.inr he))
  by_cases hs : seedRange X = true
  · have ht := seed_test hm hx hs T
    have hc : precheck m X = some true := by rw [precheck,if_neg hz,if_pos hs]
    rw [reducedCheck,hc]
    exact ⟨fun _ => ht,fun _ => rfl⟩
  · have hc : precheck m X = none := by rw [precheck,if_neg hz,if_neg hs]
    rw [reducedCheck,hc]
    exact (check_cross_iff hm hx T).symm

/-- The arithmetic predicate used for the remaining extension step. -/
def ReducedPasses (m : ℕ) : Prop :=
  ∃ X T : ℕ, m ≤ X ∧ reducedCheck m X T = true

theorem reduced_passes_iff (m : ℕ) :
    ReducedPasses m ↔ Passes (rationalReserve Q L) m := by
  unfold ReducedPasses Passes
  simp only [reduced_iff]

/-- Every doubling inside the initial range has the direct witness (2m,0). -/
theorem seed_double {m : ℕ} (hm : 0 < m) (hs : seedRange (2*m) = true) :
    ReducedPasses (2*m) := by
  have hp := Nat.mul_pos (by decide : 0 < (2:ℕ)) hm
  exact ⟨2*m,0,le_rfl,(reduced_iff _ _ _).mpr (seed_test hp hp hs 0)⟩

/-- The remaining implication is needed only when 2m exceeds the finite
range. No proof of this implication is assumed by the equivalence. -/
def ReducedExtension : Prop :=
  ∀ m : ℕ, seedRange (2*m) ≠ true → ReducedPasses m →
    ∃ k : ℕ, 2*m ≤ k ∧ ReducedPasses k

private theorem past_seed (m s : ℕ) (h : ¬ 2*m ≤ 5*s) : s ≤ m := by omega

theorem extension_iff_reduced : Extension ↔ ReducedExtension := by
  constructor
  · intro step m hout hm
    have hs : startPrecision ≤ m :=
      past_seed m startPrecision (fun h => hout ((seedRange_start (2*m)).mpr h))
    obtain ⟨k,hk,hpass⟩ := step m hs ((reduced_passes_iff m).mp hm)
    exact ⟨k,hk,(reduced_passes_iff k).mpr hpass⟩
  · intro step m hs hm
    by_cases h : seedRange (2*m) = true
    · exact ⟨2*m,le_rfl,(reduced_passes_iff _).mp (seed_double (start_pos.trans_le hs) h)⟩
    · obtain ⟨k,hk,hpass⟩ := step m h ((reduced_passes_iff m).mpr hm)
      exact ⟨k,hk,(reduced_passes_iff k).mp hpass⟩

theorem explicit_iff_reduced :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ ReducedExtension :=
  explicit_iff_extension.trans extension_iff_reduced

end CollatzDeltaOne.OneCell
