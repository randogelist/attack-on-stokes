import CollatzDeltaOne.GoodPaths.NCNumbers
import CollatzDeltaOne.GoodPaths.Bands
import CollatzDeltaOne.GoodPaths.Schedule

/-!
Numerical deduction at a single ternary site. The three remaining inputs
are coverage of the residues, the rank mean and the indicated estimates
for the stopped masses. They are separate from GoodPaths.main.
-/
namespace CollatzDeltaOne.GoodPaths.Schedule
open Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- At each site, take u,v,w to be the three shifted tail suprema in NC113. -/
def Comparison (g b : ℝ) : Prop :=
  ∃ u v w : ℝ,
    g - b ≤ Reserve.fine (xx 0) * Real.sqrt u + 1 / 10^30 ∧
    u - b ≤ Reserve.fine (xx 1) * Real.sqrt v + 1 / 10^30 ∧
    v - b ≤ Reserve.fine (xx 2) * Real.sqrt w + 1 / 10^30 ∧
    w - b ≤ Reserve.coarse (xx 3) + 1 / 10^30

theorem lower_site {g b : ℝ} (hg : 1/13 ≤ g) (ht : Comparison g b) :
    3/50 < b := by
  obtain ⟨u,v,w,h₀,h₁,h₂,h₃⟩ := ht
  by_contra! h
  have hw : Real.sqrt w ≤ 144 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [h,h₃,h3]⟩
  have hv : Real.sqrt v ≤ 4 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [h,h₂,hw,mul_le_mul_of_nonneg_right d2
        (Real.sqrt_nonneg w)]⟩
  have hu : Real.sqrt u ≤ 13/25 := Real.sqrt_le_iff.mpr
    ⟨by norm_num, by linarith only [h,h₁,hv,mul_le_mul_of_nonneg_right d1
        (Real.sqrt_nonneg v)]⟩
  linarith only [hg,h,h₀,hu,mul_le_mul_of_nonneg_right d0 (Real.sqrt_nonneg u)]

private theorem large_site {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ)
    (hg : (1/13:ℝ) * n ≤ ∑ a, g a) : ∃ a, 1/13 ≤ g a := by
  by_contra! h
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have ht : (∑ a, g a) < (∑ _a : Fin n, (1:ℝ)/13) :=
    sum_lt_sum_of_nonempty hne (fun a _ => h a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at ht
  exact (not_lt_of_ge hg) ht

/-- Every rank-n residue occurs at one fixed depth d. -/
def Covers (n d : ℕ) : Prop :=
  ∀ a : Fin (3^n), ∃ y ∈ Inverse.layer d, y % 3^n = a.val

/-- Site estimates. In the paper proof, f is the sequence of stopped
masses, b its limit, and the final error comes from lengths above 8j. -/
def Site (y : ℕ) (g : ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (b : ℝ), Comparison g b ∧ Tendsto f atTop (𝓝 b) ∧
    ∀ᶠ j in atTop, f j ≤ band j y + 1/1000

theorem site_frequent {y : ℕ} {g : ℝ} (hg : 1/13 ≤ g) (hs : Site y g) :
    ∃ᶠ t : ℕ in atTop, (1:ℝ)/150 ≤ W t y := by
  obtain ⟨f,b,hc,hf,he⟩ := hs
  have ht := hf.eventually (lt_mem_nhds (lower_site hg hc))
  apply frequent_of_band
  filter_upwards [ht, he] with j hj hj'
  change 3/50 < f j at hj
  linarith only [hj,hj']

theorem witness_of_sites {n d : ℕ} (h : Covers n d)
    (g : Fin (3^n) → ℝ) (hg : (1/13:ℝ) * (↑(3^n:ℕ) : ℝ) ≤ ∑ a, g a)
    (hs : ∀ a : Fin (3^n), ∀ y ∈ Inverse.layer d, y % 3^n = a.val → Site y (g a)) :
    ∃ y ∈ Inverse.layer d, ∃ᶠ t : ℕ in atTop, (1:ℝ)/150 ≤ W t y := by
  obtain ⟨a,ha⟩ := large_site (by positivity) g hg
  obtain ⟨y,hy,hr⟩ := h a
  exact ⟨y,hy,site_frequent ha (hs a y hy hr)⟩

theorem explicit_of_sites (h : Covers q s)
    (g : Fin (3^q) → ℝ) (hg : (1/13:ℝ) * (↑(3^q:ℕ) : ℝ) ≤ ∑ a, g a)
    (hs : ∀ a : Fin (3^q), ∀ y ∈ Inverse.layer s, y % 3^q = a.val → Site y (g a)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY :=
  main (witness_of_sites (n := q) (d := s) h g hg hs)

#print axioms CollatzDeltaOne.GoodPaths.Schedule.explicit_of_sites

end
end CollatzDeltaOne.GoodPaths.Schedule
