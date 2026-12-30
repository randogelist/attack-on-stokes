import CollatzDeltaOne.Prefix

/-!
Among the first X positive odd starts the limiting success proportion
is the ordinary density. This follows by removing the successful doubles
from the inclusive count through 2*X.
-/

namespace CollatzDeltaOne.ShortCut.Prefix

open CollatzAP Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def oddCount (X : ℕ) : ℕ :=
  ((Inverse.hits (2*X)).filter (fun n => n%2=1)).card

private def doubleStart : ℕ ↪ ℕ :=
  ⟨fun n => 2*n, fun a b h => by change 2*a = 2*b at h; omega⟩

theorem odd_card (X : ℕ) :
    oddCount X + (Inverse.hits X).card = (Inverse.hits (2*X)).card := by
  let O := (Inverse.hits (2*X)).filter (fun n => n%2=1)
  let E := (Inverse.hits X).map doubleStart
  have hd : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro n ho he
    have hn := (Finset.mem_filter.mp ho).2
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp he
    change 2*a = n at ha
    omega
  have hu : O ∪ E = Inverse.hits (2*X) := by
    ext n
    unfold O E
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_map, mem_hits (2*X) n]
    constructor
    · rintro (⟨hn, _⟩ | ⟨a, ha, rfl⟩)
      · exact hn
      · obtain ⟨hle, hh⟩ := (mem_hits X a).mp ha
        change 2*a ≤ 2*X ∧ hit (2*a)
        rw [← hit_step (2*a), h_double]
        exact ⟨by omega, hh⟩
    · rintro ⟨hle, hh⟩
      by_cases hodd : n%2 = 1
      · exact Or.inl ⟨⟨hle, hh⟩, hodd⟩
      · have he : n%2 = 0 := by omega
        have hn := (hit_step n).mpr hh
        rw [H, if_pos he] at hn
        exact Or.inr ⟨n/2, (mem_hits X _).mpr ⟨by omega, hn⟩,
          by change 2*(n/2) = n; omega⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  unfold E at hc
  rw [Finset.card_map] at hc
  exact hc.symm

theorem odd_share (X : ℕ) :
    (oddCount X : ℝ) / X = 2 * share (2*X) - share X := by
  have hc : (oddCount X : ℝ) + ((Inverse.hits X).card : ℝ) =
      ((Inverse.hits (2*X)).card : ℝ) := by
    exact_mod_cast odd_card X
  unfold share
  rw [← hits_count (2*X), ← hits_count X, ← hc, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hx : X = 0
  · subst X
    simp
  · have hp : (0 : ℝ) < X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    field_simp
    <;> ring

theorem odd_limit {δ : ℝ} (h : Tendsto share atTop (𝓝 δ)) :
    Tendsto (fun X : ℕ => (oddCount X : ℝ) / (X : ℝ)) atTop (𝓝 δ) := by
  have hd : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with X hX
    omega
  have ht := ((h.comp hd).const_mul 2).sub h
  rw [show 2*δ - δ = δ by ring] at ht
  apply ht.congr'
  exact Eventually.of_forall fun X => (odd_share X).symm

/-- A lower bound along arbitrarily large odd prefixes transfers to
the ordinary density, including equality at the threshold. -/
theorem odd_cofinal {δ c : ℝ} (h : Tendsto share atTop (𝓝 δ))
    (hw : ∃ᶠ X : ℕ in atTop, c * (X : ℝ) ≤ (oddCount X : ℝ)) :
    c ≤ δ := by
  by_contra! hlt
  have hu := (odd_limit h).eventually (gt_mem_nhds hlt)
  obtain ⟨X, hwX, huX, hpX⟩ :=
    (hw.and_eventually (hu.and (eventually_gt_atTop (0 : ℕ)))).exists
  have hp : (0 : ℝ) < X := Nat.cast_pos.mpr hpX
  change (oddCount X : ℝ) / (X : ℝ) < c at huX
  exact (not_lt_of_ge hwX) ((div_lt_iff₀ hp).mp huX)

end CollatzDeltaOne.ShortCut.Prefix
