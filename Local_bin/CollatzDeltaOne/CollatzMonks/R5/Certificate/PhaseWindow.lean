import CollatzMonks.R5.Certificate.Liminf

/-! A common phase for a finite window of prime-root sums.

Halving the miss fraction puts the phase in [0, 1/2], so that the only
integer phase is zero. Only fixed-phase estimates are used below.
-/
namespace CollatzMonks.R5.Certificate

open Filter Topology
set_option autoImplicit false

/-- Every cutoff in the window uses the same shell index and phase. -/
def Windows (W : ℕ → ℝ → ℝ) : Prop :=
  ∃ X₀ : ℕ, ∀ L : ℕ, ∃ m ≥ L, ∀ X : ℕ, X₀ ≤ X → X ≤ L →
    (1 : ℝ) / 12 < W X (misses m / 2)

/-- Fixed-phase separation turns the existence of common windows into the
vanishing liminf criterion. The estimates do not assert that windows exist. -/
theorem windows_iff (W : ℕ → ℝ → ℝ) (hc : ∀ X, Continuous (W X))
    (hz : ∀ᶠ X in atTop, (1 : ℝ) / 12 < W X 0)
    (hg : ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ᶠ X in atTop, W X a < 1/12) :
    Windows W ↔ liminf misses atTop = 0 := by
  rw [liminf_iff]
  constructor
  · rintro ⟨X₀, hwin⟩
    choose m hm hw using hwin
    obtain ⟨a, ha, φ, hφ, hsub⟩ := isCompact_Icc.tendsto_subseq
      (x := fun L => misses (m L)) (fun L => misses_mem (m L))
    have ht : Tendsto (fun n => misses (m (φ n))) atTop (𝓝 a) := hsub
    -- If the limiting phase is positive, one fixed cutoff excludes it.
    have ha0 : a = 0 := by
      by_contra hne
      have hpos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm hne)
      have hgap := hg (a/2) (by linarith) (by linarith only [ha.2])
      obtain ⟨X, hX, hbad⟩ := ((eventually_ge_atTop X₀).and hgap).exists
      have hcont : Tendsto (fun n => W X (misses (m (φ n)) / 2))
          atTop (𝓝 (W X (a/2))) :=
        ((hc X).tendsto (a/2)).comp (ht.div_const 2)
      have hlarge : ∀ᶠ n in atTop, X ≤ φ n :=
        hφ.tendsto_atTop.eventually (eventually_ge_atTop X)
      obtain ⟨n, hn, hlt⟩ := (hlarge.and ((tendsto_order.1 hcont).2 _ hbad)).exists
      exact (hw (φ n) X hX hn).not_ge hlt.le
    rw [ha0] at ht
    intro ε hε N
    have hlarge : ∀ᶠ n in atTop, N ≤ φ n :=
      hφ.tendsto_atTop.eventually (eventually_ge_atTop N)
    obtain ⟨n, hn, hsmall⟩ := (hlarge.and ((tendsto_order.1 ht).2 ε hε)).exists
    exact ⟨m (φ n), hn.trans (hm (φ n)), hsmall⟩
  · intro hsmall
    obtain ⟨X₀, hzero⟩ := eventually_atTop.1 hz
    refine ⟨X₀, ?_⟩
    intro L
    -- A finite intersection gives one neighbourhood for the entire window.
    have hfin : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ X ∈ Finset.Icc X₀ L, (1 : ℝ) / 12 < W X u := by
      rw [eventually_all_finset]
      intro X hX
      exact (tendsto_order.1 ((hc X).tendsto 0)).1 _ (hzero X (Finset.mem_Icc.mp hX).1)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hfin
    obtain ⟨m, hm, hmiss⟩ := hsmall δ hδ L
    have hdist : dist (misses m / 2) 0 < δ := by
      have hnn := (misses_mem m).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith : 0 ≤ misses m / 2)]
      linarith
    exact ⟨m, hm, fun X hx hy => hnear hdist X (Finset.mem_Icc.mpr ⟨hx, hy⟩)⟩

end CollatzMonks.R5.Certificate
