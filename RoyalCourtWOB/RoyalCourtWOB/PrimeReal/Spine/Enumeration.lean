import RoyalCourtWOB.PrimeReal.Spine.RootSeries

/-!
Convert unbounded sets of indices and finite windows of reserved
roots into the strictly increasing enumerations used by the series.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false

theorem enumerate_set {S : Set ℕ} (h : ∀ n : ℕ, ∃ r ∈ S, n < r) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ Set.range e = S := by
  classical
  let p : ℕ → Prop := fun r => r ∈ S
  have hi : (Set.ofPred p).Infinite := by
    intro hf
    obtain ⟨n,hn⟩ := hf.bddAbove
    obtain ⟨r,hr,hnr⟩ := h n
    exact (not_le_of_gt hnr) (hn (show r ∈ Set.ofPred p from hr))
  exact ⟨Nat.nth p, Nat.nth_strictMono hi, Nat.range_nth_of_infinite hi⟩

/-- If the i-th entry of the shifted enumeration exceeded the cutoff,
all witnesses would have indices in the first i slots. -/
private theorem window_bound {e : ℕ → ℕ} (he : StrictMono e)
    {s : Finset ℕ} {a i T : ℕ} (hi : i < s.card)
    (hw : ∀ r ∈ s, ∃ j : ℕ, e (a+j) = r ∧ r ≤ T) :
    e (a+i) ≤ T := by
  by_contra hn
  have sub : s ⊆ (Finset.range i).image (fun j => e (a+j)) := by
    intro r hr
    obtain ⟨j,hj,hT⟩ := hw r hr
    have hji : j < i := by
      apply lt_of_not_ge
      intro hle
      exact hn ((he.monotone (show a+i ≤ a+j by omega)).trans (hj.le.trans hT))
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hji,hj⟩
  have hcard : s.card ≤ (Finset.range i).card :=
    (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  exact (not_le_of_gt hi) hcard

theorem reserve_of_windows {e : ℕ → ℕ} (he : StrictMono e) (hr : ∀ i, Root (e i))
    (first : ∃ s : Finset ℕ, 7167 ≤ s.card ∧
      ∀ r ∈ s, r ∈ Set.range e ∧ r ≤ 2^24)
    (later : ∀ n, ∃ (K : ℕ) (s : Finset ℕ), 0 < K ∧ 2*K^2 ≤ s.card ∧
      ∀ r ∈ s, r ∈ Set.range e ∧ e n < r ∧ r ≤ K*e n) :
    ReserveIndices e := by
  refine ⟨he,hr,?_,?_⟩
  · intro i hi
    obtain ⟨s,hcount,hs⟩ := first
    rw [← Nat.zero_add i]
    apply window_bound he (lt_of_lt_of_le hi hcount)
    intro r hmem
    obtain ⟨⟨j,hj⟩,hT⟩ := hs r hmem
    exact ⟨j,by rw [Nat.zero_add, hj],hT⟩
  · intro n
    obtain ⟨K,s,hK,hcount,hs⟩ := later n
    refine ⟨K,hK,?_⟩
    intro i hi
    apply window_bound he (lt_of_lt_of_le hi hcount)
    intro r hmem
    obtain ⟨⟨j,hj⟩,hl,hT⟩ := hs r hmem
    have hnj : n < j := by
      apply lt_of_not_ge
      intro hle
      exact (not_le_of_gt hl) (hj.ge.trans (he.monotone hle))
    have hsum : n+1 + (j-(n+1)) = j := Nat.add_sub_of_le (show n+1 ≤ j from hnj)
    exact ⟨j-(n+1), (congrArg e hsum).trans hj, hT⟩

end RoyalCourtWOB.PrimeReal
