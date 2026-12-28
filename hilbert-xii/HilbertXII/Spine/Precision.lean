import HilbertXII.Spine.Samples

/-! E01. A finite rational test, sound at every accepted stage.
Termination uses a certified family of shrinking enclosures. -/

namespace HilbertXII.RayIdentification

open Filter
open scoped Topology

variable {I : Type*}

def windowTest (δ : ℚ) (c : I → ℚ) : Prop :=
  0 < δ ∧ (∀ i, 4 * δ < c i) ∧ ∀ i j, i ≠ j → 6 * δ < |c i - c j|

/-- The test involves only rational comparisons on an enumerable type. -/
instance windowTestDecidable [Fintype I] [DecidableEq I] (δ : ℚ) (c : I → ℚ) :
    Decidable (windowTest δ c) := by
  unfold windowTest
  infer_instance

theorem windowTest_sound {x : I → ℝ} {δ : ℚ} {c : I → ℚ}
    (ht : windowTest δ c) (he : ∀ i, |x i - (c i : ℝ)| < (δ : ℝ)) :
    Windows x δ c :=
  ⟨ht.1, ht.2.1, he, ht.2.2⟩

theorem Windows.refine_test {x : I → ℝ} {ε : ℚ} {c : I → ℚ}
    (w : Windows x ε c) (δ : ℚ) (b : I → ℚ)
    (hd : 0 < δ) (hsmall : (δ : ℝ) < (ε : ℝ) / 2)
    (hclose : ∀ i, |x i - (b i : ℝ)| < (δ : ℝ)) : windowTest δ b := by
  have he : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast w.radius_pos
  have hmove (i : I) : |(c i : ℝ) - (b i : ℝ)| < (ε : ℝ) + (δ : ℝ) := by
    have hi := w.approx i
    rw [abs_sub_comm] at hi
    exact (abs_sub_le (c i : ℝ) (x i) (b i : ℝ)).trans_lt (add_lt_add hi (hclose i))
  refine ⟨hd, ?_, ?_⟩
  · intro i
    have hi : 4 * (ε : ℝ) < (c i : ℝ) := by exact_mod_cast w.center_pos i
    have hb : 4 * (δ : ℝ) < (b i : ℝ) := by
      linarith only [hi, he, hsmall, (abs_lt.mp (hmove i)).2]
    exact_mod_cast hb
  · intro i j hij
    by_contra hb
    have hb' : |(b i : ℝ) - (b j : ℝ)| ≤ 6 * (δ : ℝ) := by
      exact abs_le.mpr ⟨by exact_mod_cast (abs_le.mp (le_of_not_gt hb)).1,
        by exact_mod_cast (abs_le.mp (le_of_not_gt hb)).2⟩
    have hc : 6 * (ε : ℝ) < |(c i : ℝ) - (c j : ℝ)| := by
      by_contra hn
      have h := abs_le.mp (le_of_not_gt hn)
      exact (not_le_of_gt (w.separated i j hij))
        (abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
    have hj := hmove j
    rw [abs_sub_comm] at hj
    linarith only [hc, hsmall, hmove i, hj, hb',
      abs_sub_le (c i : ℝ) (b i : ℝ) (c j : ℝ),
      abs_sub_le (b i : ℝ) (b j : ℝ) (c j : ℝ)]

/-- In a dovetailed search some pair (n,j) succeeds above any requested cutoff.
The oracle bound is explicit. No exact real equality test is needed. -/
theorem Family.certified_stage {ι H V : Type*} [CommGroup ι] [Fintype ι]
    [Group H] [Fintype H] (D : Family ι H V) (s k N₀ : ℕ)
    (δ : ℕ → ℚ) (b : ℕ → ℕ → Subgroup ι → ℚ)
    (hpos : ∀ j, 0 < δ j)
    (hlim : Tendsto (fun j => (δ j : ℝ)) atTop (𝓝 0))
    (hbound : ∀ n, k < n → ∀ j A, |D.sample s n A - (b n j A : ℝ)| < (δ j : ℝ)) :
    ∃ n j, max k N₀ < n ∧ windowTest (δ j) (b n j) ∧
      Windows (D.sample s n) (δ j) (b n j) := by
  obtain ⟨n, hn, hw⟩ := D.common_windows s (max k N₀)
  obtain ⟨ε, c, w⟩ := hw n le_rfl
  have he : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast w.radius_pos
  have hev : ∀ᶠ j in atTop, (δ j : ℝ) < (ε : ℝ) / 2 :=
    (tendsto_order.1 hlim).2 _ (half_pos he)
  obtain ⟨j, hj⟩ := hev.exists
  have h := hbound n ((le_max_left k N₀).trans_lt hn) j
  have ht := w.refine_test (δ j) (b n j) (hpos j) hj h
  exact ⟨n, j, hn, ht, windowTest_sound ht h⟩

end HilbertXII.RayIdentification
