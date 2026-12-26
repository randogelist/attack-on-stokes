import MasterPackage.HardyLittlewood.RoughFourth.Spine.Calibration

/-!
# One- and two-prime outcomes of the finite model

A singleton above the quarter power gives U = 1. For a pair of marks
in the stated window, the earlier mark lies beyond the support of
the later mark's divisor profile. Both squares then equal one.
-/

set_option autoImplicit false
noncomputable section

namespace MasterPackage.HardyLittlewood.RoughFourth

theorem model_gt_one {j X : ℕ} : ∀ p ∈ modelPrimes j X, 1 < p := by
  intro p hp
  unfold modelPrimes at hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact hprime.two_le

theorem V_model_nonpos {j X : ℕ} {t : Finset ℕ} (ht : t ∈ (modelPrimes j X).powerset)
    (hne : t ≠ ∅) : V X t ≤ 0 := by
  apply V_nonpos
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hmem : p ∈ modelPrimes j X := (Finset.mem_powerset.mp ht) hp
  unfold modelPrimes at hmem
  have hroot : p ^ 2 ≤ 3 * X := (Finset.mem_filter.mp hmem).2.2.2
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hroot⟩⟩

theorem U_single_high {p X : ℕ} (j : ℕ) (hp : X < p ^ 4) : U j X {p} = 1 := by
  have hs : belowQuarter X {p} = ∅ := by
    simpa [belowQuarter] using hp
  rw [U, hs, upperOn_empty]

private theorem window_square_singleton {q : ℕ} {f : ℕ → ℝ} (h1 : f 1 = 1)
    (hq : f q = 0) : mobiusSquare {q} f = 1 := by
  have hpow : ({q} : Finset ℕ).powerset = {∅, {q}} := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases he : t = ∅
      · exact Or.inl he
      right
      obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have hmq : m = q := Finset.mem_singleton.mp (ht hm)
      ext n
      constructor
      · exact fun hn => ht hn
      · intro hn
        have hnm : n = m := (Finset.mem_singleton.mp hn).trans hmq.symm
        exact hnm.symm ▸ hm
    · rintro (rfl | rfl) <;> simp
  have hne : (∅ : Finset ℕ) ∉ ({({q} : Finset ℕ)} : Finset (Finset ℕ)) := by
    intro he
    have hmem : q ∈ (∅ : Finset ℕ) := by
      rw [Finset.mem_singleton.mp he]
      simp
    simp at hmem
  unfold mobiusSquare
  rw [hpow, Finset.sum_insert hne]
  simp [h1, hq]

theorem V_two_large {q p X : ℕ} (hX : 1 < X) (hq : 1 < q) (hqp : q < p)
    (hp : p ^ 2 ≤ 3 * X) (hqlog : (9 : ℝ) / 50 ≤ logScale X q) :
    V X {q, p} = -1 := by
  have hqroot : q ^ 2 ≤ 3 * X := (Nat.pow_le_pow_left hqp.le 2).trans hp
  have hs : belowRoot X {q, p} = {q, p} := by
    ext x
    simp only [belowRoot, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, ?_⟩
      rcases hx with rfl | rfl
      · exact hqroot
      · exact hp
  have hlog : logScale X q ≤ logScale X p := by
    have hx : (1 : ℝ) < X := by exact_mod_cast hX
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hle : (q : ℝ) ≤ p := by exact_mod_cast hqp.le
    exact div_le_div_of_nonneg_right (Real.log_le_log hqpos hle) (Real.log_pos hx).le
  let b := (sigmaLevel - logScale X p) / 2
  have hcut : b ≤ logScale X q := by
    dsimp [b, sigmaLevel, rho]
    linarith
  have hoff : ¬ logScale X q ≤ plateauRatio * b := by
    dsimp [plateauRatio, rho]
    linarith
  have hvanish : divisorProfile X (plateauRatio * b) b q = 0 := by
    simp only [divisorProfile, if_neg hq.ne', profile, if_neg hoff, if_pos hcut]
  have hfirst : oneMark X {q, p} q = 1 := by
    have hmin : ∀ n ∈ ({q, p} : Finset ℕ), q ≤ n := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · exact le_rfl
      · exact hqp.le
    unfold oneMark
    exact orderedSquare_first hmin _ _ _
  have hsecond : oneMark X {q, p} p = 1 := by
    have hf : ({q, p} : Finset ℕ).filter (· < p) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hlt⟩
        exact hx.resolve_right (ne_of_lt hlt)
      · rintro rfl
        exact ⟨Or.inl rfl, hqp⟩
    change mobiusSquare (({q, p} : Finset ℕ).filter (· < p))
      (divisorProfile X (plateauRatio * b) b) = 1
    rw [hf]
    exact window_square_singleton (by simp [divisorProfile]) hvanish
  have hne : q ∉ ({p} : Finset ℕ) := by simp [hqp.ne]
  rw [V, hs, lowerOn, Finset.sum_insert hne, Finset.sum_singleton, hfirst, hsecond]
  norm_num

end MasterPackage.HardyLittlewood.RoughFourth
