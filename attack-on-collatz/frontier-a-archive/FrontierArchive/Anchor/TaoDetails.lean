import FrontierArchive.Imports

namespace CollatzTaoLog

open Filter
open scoped Topology

noncomputable section

/- ============================================================
   1. COLLATZ DYNAMICS
   ============================================================ -/

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/- ============================================================
   2. HARMONIC / LOGARITHMIC PROBABILITY ON {1,...,X}
   ============================================================ -/

noncomputable def harmonicMass (X : ℕ) (E : Set ℕ) : ℝ := by
  classical
  exact
    Finset.sum (Finset.range X) (fun m =>
      if m + 1 ∈ E then (((m + 1 : ℕ) : ℝ)⁻¹) else 0)

noncomputable def harmonicNorm (X : ℕ) : ℝ :=
  Finset.sum (Finset.range X) (fun m => (((m + 1 : ℕ) : ℝ)⁻¹))

noncomputable def harmonicProb (X : ℕ) (E : Set ℕ) : ℝ :=
  harmonicMass X E / harmonicNorm X

theorem harmonicMass_nonneg (X : ℕ) (E : Set ℕ) :
    0 ≤ harmonicMass X E := by
  classical
  unfold harmonicMass
  apply Finset.sum_nonneg
  intro m hm
  by_cases hE : m + 1 ∈ E
  · simp only [hE, if_true]
    positivity
  · simp [hE]

theorem harmonicNorm_nonneg (X : ℕ) :
    0 ≤ harmonicNorm X := by
  unfold harmonicNorm
  apply Finset.sum_nonneg
  intro m hm
  positivity

theorem harmonicMass_mono {X : ℕ} {E F : Set ℕ} (hEF : E ⊆ F) :
    harmonicMass X E ≤ harmonicMass X F := by
  classical
  unfold harmonicMass
  apply Finset.sum_le_sum
  intro m hm
  by_cases hE : m + 1 ∈ E
  · have hF : m + 1 ∈ F := hEF hE
    simp [hE, hF]
  · by_cases hF : m + 1 ∈ F
    · simp [hE, hF]
      positivity
    · simp [hE, hF]

theorem harmonicProb_nonneg (X : ℕ) (E : Set ℕ) :
    0 ≤ harmonicProb X E := by
  unfold harmonicProb
  exact div_nonneg (harmonicMass_nonneg X E) (harmonicNorm_nonneg X)

theorem harmonicProb_mono {X : ℕ} {E F : Set ℕ} (hEF : E ⊆ F) :
    harmonicProb X E ≤ harmonicProb X F := by
  unfold harmonicProb
  exact
    div_le_div_of_nonneg_right
      (harmonicMass_mono hEF)
      (harmonicNorm_nonneg X)

/- ============================================================
   3. SURVIVOR / MOVING-BARRIER EVENTS
   ============================================================ -/

def survivesAbove (C : ℕ → ℕ) (Y : ℕ) : Set ℕ :=
  {n | ∀ k : ℕ, Y < (C^[k]) n}

def uncaptured (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {n | n ∈ I ∧ ∀ k : ℕ, g n < (C^[k]) n}

theorem uncaptured_subset_survivesAbove
    {C : ℕ → ℕ} {I : Set ℕ} {g : ℕ → ℕ} {Y : ℕ}
    (hFloor : ∀ n, n ∈ I → Y ≤ g n) :
    uncaptured C I g ⊆ survivesAbove C Y := by
  intro n hn
  rcases hn with ⟨hnI, hnOrbit⟩
  intro k
  exact lt_of_le_of_lt (hFloor n hnI) (hnOrbit k)

/- ============================================================
   4. TAO TAIL AND ABSTRACT LITERATURE INTERFACE
   ============================================================ -/

noncomputable def taoTail (A gamma : ℝ) (Y : ℕ) : ℝ :=
  A * (Real.log (Y : ℝ)) ^ (-gamma)

structure TaoLogAnchor (C : ℕ → ℕ) where
  A : ℝ
  gamma : ℝ
  A_pos : 0 < A
  gamma_pos : 0 < gamma
  bound :
    ∀ X Y : ℕ,
      2 ≤ X →
      2 ≤ Y →
      harmonicProb X (survivesAbove C Y) ≤ taoTail A gamma Y

/-!
EXTERNAL RESEARCH INPUT -- EXACT LITERATURE PROVENANCE

Terence Tao,
"Almost all orbits of the Collatz map attain almost bounded values",
Forum of Mathematics, Pi 10 (2022), e12, pp. 1-56.
DOI: 10.1017/fmp.2022.8
arXiv:1909.03562

Precise source used here:
  Theorem 3.1 ("Alternate form of main theorem"), together with the
  full-Collatz consequence stated immediately after that theorem.

Tao proves an absolute logarithmic exceptional-set bound, uniform in the
cutoff x and target N_0 (for x, N_0 >= 2).  In the full-Collatz formulation,
the logarithmic probability that the minimum Collatz iterate stays above
N_0 is O((log N_0)^(-c)) for an absolute c > 0.

`TaoLogAnchor collatz` is exactly the explicit-constant reformulation used
by this development: there exist absolute A > 0 and gamma > 0 such that

  harmonicProb X (survivesAbove collatz Y) <= taoTail A gamma Y

for all X, Y >= 2, where

  taoTail A gamma Y = A * (log Y)^(-gamma).

No part of Tao's proof is formalized or reproved here; only this published
quantitative consequence is injected as the unique research axiom.
-/
axiom TAO_2019_THM31_COLLATZ : TaoLogAnchor collatz

/- ============================================================
   5. FINITE MOVING-BARRIER TAO ANCHOR
   ============================================================ -/

theorem tao_log_anchor
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : Set ℕ)
    (g : ℕ → ℕ)
    (X Y : ℕ)
    (hX : 2 ≤ X)
    (hY : 2 ≤ Y)
    (hFloor : ∀ n, n ∈ I → Y ≤ g n) :
    harmonicProb X (uncaptured C I g) ≤ taoTail tao.A tao.gamma Y := by
  calc
    harmonicProb X (uncaptured C I g)
        ≤ harmonicProb X (survivesAbove C Y) :=
      harmonicProb_mono (uncaptured_subset_survivesAbove hFloor)
    _ ≤ taoTail tao.A tao.gamma Y := tao.bound X Y hX hY

/- ============================================================
   6. RESTART / FIRST-PASSAGE OBJECT
   none is dagger
   ============================================================ -/

noncomputable def restart
    (C : ℕ → ℕ)
    (g : ℕ → ℕ)
    (n : ℕ) : Option ℕ := by
  classical
  exact
    if h : ∃ k : ℕ, (C^[k]) n ≤ g n then
      some ((C^[Nat.find h]) n)
    else
      none

theorem restart_eq_none_iff_no_hit
    (C : ℕ → ℕ) (g : ℕ → ℕ) (n : ℕ) :
    restart C g n = none ↔ ¬ ∃ k : ℕ, (C^[k]) n ≤ g n := by
  classical
  by_cases h : ∃ k : ℕ, (C^[k]) n ≤ g n
  · simp [restart, h]
  · simp [restart, h]

theorem restart_eq_none_iff
    (C : ℕ → ℕ) (g : ℕ → ℕ) (n : ℕ) :
    restart C g n = none ↔ ∀ k : ℕ, g n < (C^[k]) n := by
  constructor
  · intro h k
    have hNoHit : ¬ ∃ r : ℕ, (C^[r]) n ≤ g n :=
      (restart_eq_none_iff_no_hit C g n).1 h
    exact lt_of_not_ge (fun hk => hNoHit ⟨k, hk⟩)
  · intro hAbove
    apply (restart_eq_none_iff_no_hit C g n).2
    rintro ⟨k, hk⟩
    exact (not_le_of_gt (hAbove k)) hk

def restartFailure (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {n | n ∈ I ∧ restart C g n = none}

def restartSuccess (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) : Set ℕ :=
  {n | n ∈ I ∧ restart C g n ≠ none}

theorem restartFailure_eq_uncaptured
    (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) :
    restartFailure C I g = uncaptured C I g := by
  ext n
  constructor
  · rintro ⟨hnI, hnFail⟩
    exact ⟨hnI, (restart_eq_none_iff C g n).1 hnFail⟩
  · rintro ⟨hnI, hnAbove⟩
    exact ⟨hnI, (restart_eq_none_iff C g n).2 hnAbove⟩

/- ============================================================
   7. QUANTITATIVE RESTART ANCHOR
   ============================================================ -/

theorem tao_restart_anchor
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : Set ℕ)
    (g : ℕ → ℕ)
    (X Y : ℕ)
    (hX : 2 ≤ X)
    (hY : 2 ≤ Y)
    (hFloor : ∀ n, n ∈ I → Y ≤ g n) :
    harmonicProb X (restartFailure C I g) ≤ taoTail tao.A tao.gamma Y := by
  rw [restartFailure_eq_uncaptured]
  exact tao_log_anchor tao I g X Y hX hY hFloor

/- ============================================================
   8. ASYMPTOTIC TAO TAIL
   ============================================================ -/

theorem taoTail_tendsto_zero
    (A gamma : ℝ)
    (hgamma : 0 < gamma)
    {Y : ℕ → ℕ}
    (hY : Tendsto Y atTop atTop) :
    Tendsto (fun j => taoTail A gamma (Y j)) atTop (nhds 0) := by
  have hcast :
      Tendsto (fun j => (Y j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hY
  have hlog :
      Tendsto (fun j => Real.log (Y j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hpow :
      Tendsto (fun j => (Real.log (Y j : ℝ)) ^ (-gamma)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hgamma).comp hlog
  have hconst : Tendsto (fun _ : ℕ => A) atTop (nhds A) :=
    tendsto_const_nhds
  simpa [taoTail] using hconst.mul hpow

/- ============================================================
   9. ASYMPTOTIC RESTART FAILURE
   ============================================================ -/

theorem tao_log_anchor_tendsto
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop) :
    Tendsto
      (fun j => harmonicProb (X j) (uncaptured C (I j) (g j)))
      atTop
      (nhds 0) := by
  apply squeeze_zero
  · intro j
    exact harmonicProb_nonneg (X j) (uncaptured C (I j) (g j))
  · intro j
    exact tao_log_anchor tao (I j) (g j) (X j) (Y j)
      (hX j) (hY j) (hFloor j)
  · exact taoTail_tendsto_zero tao.A tao.gamma tao.gamma_pos hYTop

theorem restart_failure_tendsto_zero
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop) :
    Tendsto
      (fun j => harmonicProb (X j) (restartFailure C (I j) (g j)))
      atTop
      (nhds 0) := by
  simpa only [restartFailure_eq_uncaptured] using
    tao_log_anchor_tendsto tao I g X Y hX hY hFloor hYTop

/- ============================================================
   10. SUCCESS / FAILURE PARTITION AND RELATIVE CAPTURE
   ============================================================ -/

theorem harmonicMass_restart_partition
    (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) (X : ℕ) :
    harmonicMass X (restartSuccess C I g) +
      harmonicMass X (restartFailure C I g) =
    harmonicMass X I := by
  classical
  unfold harmonicMass restartSuccess restartFailure
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hI : m + 1 ∈ I
  · by_cases hJ : restart C g (m + 1) = none
    · simp [hI, hJ]
    · simp [hI, hJ]
  · simp [hI]

theorem harmonicProb_restart_partition
    (C : ℕ → ℕ) (I : Set ℕ) (g : ℕ → ℕ) (X : ℕ) :
    harmonicProb X (restartSuccess C I g) +
      harmonicProb X (restartFailure C I g) =
    harmonicProb X I := by
  unfold harmonicProb
  rw [← add_div]
  rw [harmonicMass_restart_partition]

theorem restart_failure_ratio_tendsto_zero
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (eta : ℝ)
    (heta : 0 < eta)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop)
    (hInterior : ∀ j, eta ≤ harmonicProb (X j) (I j)) :
    Tendsto
      (fun j =>
        harmonicProb (X j) (restartFailure C (I j) (g j)) /
          harmonicProb (X j) (I j))
      atTop
      (nhds 0) := by
  have hFail :
      Tendsto
        (fun j => harmonicProb (X j) (restartFailure C (I j) (g j)))
        atTop
        (nhds 0) :=
    restart_failure_tendsto_zero tao I g X Y hX hY hFloor hYTop

  have hScaled :
      Tendsto
        (fun j => harmonicProb (X j) (restartFailure C (I j) (g j)) / eta)
        atTop
        (nhds 0) := by
    simpa using hFail.div_const eta

  apply squeeze_zero
  · intro j
    exact
      div_nonneg
        (harmonicProb_nonneg (X j) (restartFailure C (I j) (g j)))
        (le_trans (le_of_lt heta) (hInterior j))
  · intro j
    exact
      div_le_div_of_nonneg_left
        (harmonicProb_nonneg (X j) (restartFailure C (I j) (g j)))
        heta
        (hInterior j)
  · exact hScaled

theorem restart_success_ratio_eq
    (C : ℕ → ℕ)
    (I : Set ℕ)
    (g : ℕ → ℕ)
    (X : ℕ)
    (hIpos : 0 < harmonicProb X I) :
    harmonicProb X (restartSuccess C I g) / harmonicProb X I =
      1 - harmonicProb X (restartFailure C I g) / harmonicProb X I := by
  have hpart := harmonicProb_restart_partition C I g X
  have hIne : harmonicProb X I ≠ 0 := ne_of_gt hIpos
  field_simp [hIne]
  linarith

theorem restart_success_ratio_tendsto_one
    {C : ℕ → ℕ}
    (tao : TaoLogAnchor C)
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (eta : ℝ)
    (heta : 0 < eta)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop)
    (hInterior : ∀ j, eta ≤ harmonicProb (X j) (I j)) :
    Tendsto
      (fun j =>
        harmonicProb (X j) (restartSuccess C (I j) (g j)) /
          harmonicProb (X j) (I j))
      atTop
      (nhds 1) := by
  have hFailRatio :
      Tendsto
        (fun j =>
          harmonicProb (X j) (restartFailure C (I j) (g j)) /
            harmonicProb (X j) (I j))
        atTop
        (nhds 0) :=
    restart_failure_ratio_tendsto_zero
      tao I g X Y eta heta hX hY hFloor hYTop hInterior

  have hTarget :
      Tendsto
        (fun j =>
          1 -
            harmonicProb (X j) (restartFailure C (I j) (g j)) /
              harmonicProb (X j) (I j))
        atTop
        (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hFailRatio :
      Tendsto
        (fun j =>
          (1 : ℝ) -
            harmonicProb (X j) (restartFailure C (I j) (g j)) /
              harmonicProb (X j) (I j))
        atTop
        (nhds ((1 : ℝ) - 0)))

  apply hTarget.congr'
  filter_upwards [] with j
  have hIpos : 0 < harmonicProb (X j) (I j) :=
    lt_of_lt_of_le heta (hInterior j)
  exact (restart_success_ratio_eq C (I j) (g j) (X j) hIpos).symm

/- ============================================================
   11. PUBLIC WRAPPERS USED BY Main.lean
   ============================================================ -/

theorem tao_log_anchor_public :
    ∃ A gamma : ℝ,
      0 < A ∧
      0 < gamma ∧
      ∀ (X Y : ℕ) (I : Set ℕ) (g : ℕ → ℕ),
        2 ≤ X →
        2 ≤ Y →
        (∀ n, n ∈ I → Y ≤ g n) →
        harmonicProb X (uncaptured collatz I g) ≤ taoTail A gamma Y := by
  let tao := TAO_2019_THM31_COLLATZ
  refine ⟨tao.A, tao.gamma, tao.A_pos, tao.gamma_pos, ?_⟩
  intro X Y I g hX hY hFloor
  exact tao_log_anchor tao I g X Y hX hY hFloor

theorem tao_restart_anchor_public :
    ∃ A gamma : ℝ,
      0 < A ∧
      0 < gamma ∧
      ∀ (X Y : ℕ) (I : Set ℕ) (g : ℕ → ℕ),
        2 ≤ X →
        2 ≤ Y →
        (∀ n, n ∈ I → Y ≤ g n) →
        harmonicProb X (restartFailure collatz I g) ≤ taoTail A gamma Y := by
  let tao := TAO_2019_THM31_COLLATZ
  refine ⟨tao.A, tao.gamma, tao.A_pos, tao.gamma_pos, ?_⟩
  intro X Y I g hX hY hFloor
  exact tao_restart_anchor tao I g X Y hX hY hFloor

theorem tao_restart_failure_tendsto_zero_public
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop) :
    Tendsto
      (fun j => harmonicProb (X j) (restartFailure collatz (I j) (g j)))
      atTop
      (nhds 0) := by
  exact
    restart_failure_tendsto_zero
      TAO_2019_THM31_COLLATZ I g X Y hX hY hFloor hYTop

theorem tao_interior_capture_public
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (eta : ℝ)
    (heta : 0 < eta)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop)
    (hInterior : ∀ j, eta ≤ harmonicProb (X j) (I j)) :
    Tendsto
      (fun j =>
        harmonicProb (X j) (restartSuccess collatz (I j) (g j)) /
          harmonicProb (X j) (I j))
      atTop
      (nhds 1) := by
  exact
    restart_success_ratio_tendsto_one
      TAO_2019_THM31_COLLATZ
      I g X Y eta heta hX hY hFloor hYTop hInterior

end

end CollatzTaoLog
