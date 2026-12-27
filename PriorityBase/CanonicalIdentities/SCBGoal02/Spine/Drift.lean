import SCBGoal01.main

/-!
Physical half of Goal 02. The cutoff is n+1 and the enstrophy level is m+1.
No machine, language, or complexity parameter enters this file.
-/

set_option autoImplicit false
noncomputable section
namespace SCBGoal02
open Set Filter MethbokeAddon.EhrenfestObstruction

/-- All times up to t must lie strictly below the fixed level. -/
def below (e : ℝ → ℝ) (m : ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ s : ℝ, 0 ≤ s → s ≤ t → e s < (m : ℝ) + 1

/-- Including 1 caps the infimum and assigns 1 to an empty time set. -/
def rates (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r : ℝ)
    (m n : ℕ) : Set ℝ :=
  {z | z = 1 ∨ ∃ t : ℝ, below (canonicalEnstrophy ν hν a n) m t ∧
    z = max 0 (-canonicalDrift ν hν a r n t)}

def floorAt (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r : ℝ)
    (m n : ℕ) : ℝ := sInf (rates ν hν a r m n)

section OneDatum
variable (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r : ℝ)

theorem rates_bdd (m n : ℕ) : BddBelow (rates ν hν a r m n) := by
  refine ⟨0, ?_⟩
  intro z hz
  rcases hz with h | ⟨t, _, h⟩
  · rw [h]
    exact zero_le_one
  · rw [h]
    exact le_max_left _ _

theorem floor_le_one (m n : ℕ) : floorAt ν hν a r m n ≤ 1 :=
  csInf_le (rates_bdd ν hν a r m n) (Or.inl rfl)

/-- Once the stopped law holds at this cutoff, no time at or beyond
1/γ can still be below a smaller threshold. This removes the time
restriction in PreHit before taking the infimum. -/
theorem drift_before_level (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ)
    (n m : ℕ) (R : ℝ) (hm : (m : ℝ) + 1 ≤ R)
    (hstop : ∀ t : ℝ, PreHit (canonicalEnstrophy ν hν a n) R (1 / γ) t →
      canonicalDrift ν hν a r n t ≤ -γ)
    (t : ℝ) (ht : below (canonicalEnstrophy ν hν a n) m t) :
    canonicalDrift ν hν a r n t ≤ -γ := by
  have hb : ∀ s : ℝ, 0 ≤ s → s ≤ t → canonicalEnstrophy ν hν a n s < R :=
    fun s hs hst => (ht.2 s hs hst).trans_le hm
  by_cases hlt : t < 1 / γ
  · exact hstop t ⟨ht.1, hlt, hb⟩
  have hT : 0 < (1 : ℝ) / γ := div_pos zero_lt_one hγ
  have hbudget : canonicalReciprocal ν hν a r n 0 ≤ γ * (1 / γ) := by
    have hmul : γ * (1 / γ) = 1 := by field_simp [ne_of_gt hγ]
    rw [hmul]
    exact (canonical_reciprocal_bounds ν hν a r hr n 0 le_rfl).2
  exfalso
  refine positive_terminal_contradiction
    (canonicalReciprocal ν hν a r n) (canonicalDrift ν hν a r n)
    (1 / γ) γ hT (canonical_reciprocal_continuousOn_Icc ν hν a r hr n _)
    (fun s hs => canonical_reciprocal_hasDerivAt ν hν a r hr n s hs.1)
    ?_ hbudget (canonical_reciprocal_bounds ν hν a r hr n _ hT.le).1
  intro s hs
  refine hstop s ⟨hs.1.le, hs.2, ?_⟩
  intro u hu hus
  exact hb u hu (hus.trans (hs.2.le.trans (le_of_not_gt hlt)))

/-- The order of the quantifiers matters. One slope works at every level.
Only the cutoff at which the bound starts may depend on the level. -/
def Persistent : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    δ ≤ floorAt ν hν a r m n

theorem persistent_of_stopped (γ : ℝ) (R : ℕ → ℝ)
    (hs : StoppedForDatum ν hν a r γ R) :
    Persistent ν hν a r := by
  obtain ⟨hr, hγ, _, hlim, n₀, hstop⟩ := hs
  refine ⟨min 1 γ, lt_min zero_lt_one hγ, ?_⟩
  intro m
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (eventually_ge_atTop ((m : ℝ) + 1)))
  refine ⟨max N n₀, ?_⟩
  intro n hn
  have hb := hN n ((le_max_left N n₀).trans hn)
  have hc := hstop n ((le_max_right N n₀).trans hn)
  unfold floorAt
  refine le_csInf ⟨1, Or.inl rfl⟩ ?_
  intro z hz
  rcases hz with h | ⟨t, ht, h⟩
  · rw [h]
    exact min_le_left _ _
  · rw [h]
    have hd := drift_before_level ν hν a r hr γ hγ n m (R n) hb hc t ht
    have hneg : γ ≤ -canonicalDrift ν hν a r n t := by
      simpa only [neg_neg] using neg_le_neg hd
    exact (min_le_right 1 γ).trans (hneg.trans (le_max_right _ _))

end OneDatum

/-- Diagonalize eventual bounds without any uniform onset in the level. -/
theorem diagonal_levels (G : ℕ → ℕ → Prop)
    (hG : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G m n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G (k n) n := by
  classical
  let F (n : ℕ) := (Finset.range (n + 1)).filter (fun m => G m n)
  let k (n : ℕ) := if h : (F n).Nonempty then (F n).max' h else 0
  have hmem (m n : ℕ) (hmn : m ≤ n) (h : G m n) : m ∈ F n :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), h⟩
  refine ⟨k, tendsto_atTop.2 ?_, ?_⟩
  · intro m
    obtain ⟨N, hN⟩ := hG m
    refine eventually_atTop.2 ⟨max m N, ?_⟩
    intro n hn
    have hm := hmem m n ((le_max_left m N).trans hn) (hN n ((le_max_right m N).trans hn))
    have hne : (F n).Nonempty := ⟨m, hm⟩
    unfold k
    rw [dif_pos hne]
    exact (F n).le_max' m hm
  · obtain ⟨N, hN⟩ := hG 0
    refine ⟨N, ?_⟩
    intro n hn
    have hne : (F n).Nonempty := ⟨0, hmem 0 n (Nat.zero_le n) (hN n hn)⟩
    have hm : k n ∈ F n := by
      unfold k
      rw [dif_pos hne]
      exact (F n).max'_mem hne
    exact (Finset.mem_filter.mp hm).2

theorem stopped_of_persistent (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (r : ℝ) (hr : 0 < r) (hp : Persistent ν hν a r) :
    ∃ (γ : ℝ) (R : ℕ → ℝ), StoppedForDatum ν hν a r γ R := by
  obtain ⟨δ, hδ, h⟩ := hp
  obtain ⟨k, hk, N, hN⟩ :=
    diagonal_levels (fun m n => δ ≤ floorAt ν hν a r m n) h
  refine ⟨δ, fun n => (k n : ℝ) + 1, hr, hδ, ?_, ?_, N, ?_⟩
  · intro n
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  · refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨j, hj⟩ := exists_nat_gt b
    filter_upwards [hk.eventually (eventually_ge_atTop j)] with n hn
    have hle : (j : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr hn
    exact hj.le.trans (hle.trans (le_add_of_nonneg_right zero_le_one))
  · intro n hn t ht
    have hm : max 0 (-canonicalDrift ν hν a r n t) ∈ rates ν hν a r (k n) n :=
      Or.inr ⟨t, ⟨ht.1, ht.2.2⟩, rfl⟩
    have hd := (hN n hn).trans (csInf_le (rates_bdd ν hν a r (k n) n) hm)
    have hneg : δ ≤ -canonicalDrift ν hν a r n t :=
      (le_max_iff.mp hd).resolve_left (not_le_of_gt hδ)
    simpa only [neg_neg] using neg_le_neg hneg

theorem scb_iff_persistent :
    SCBGoal01.SCB ↔ ∃ (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r : ℝ),
      0 < r ∧ Persistent ν hν a r := by
  constructor
  · rintro ⟨ν, hν, a, r, γ, R, hs⟩
    exact ⟨ν, hν, a, r, hs.1, persistent_of_stopped ν hν a r γ R hs⟩
  · rintro ⟨ν, hν, a, r, hr, hp⟩
    obtain ⟨γ, R, hs⟩ := stopped_of_persistent ν hν a r hr hp
    exact ⟨ν, hν, a, r, γ, R, hs⟩

end SCBGoal02
end
