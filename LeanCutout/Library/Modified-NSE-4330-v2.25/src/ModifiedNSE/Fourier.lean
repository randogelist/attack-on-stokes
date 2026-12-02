import SingularClosure.GalerkinAlgebra

/-!
Ordinary Fourier criteria on the unit torus

A cutoff solution has complex vector coefficients indexed by the integer lattice.
The quantifiers in `CofinalPeakBound` express a finite liminf of time suprema
without using a real-valued supremum that defaults to zero on unbounded sets.
The analytic inputs concern the classical solution up to its maximal lifetime.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ENNReal
open Filter

namespace ModifiedNSE

abbrev Mode (d : ℕ) := Fin d → ℤ
abbrev Coeff (d : ℕ) := Mode d → Fin d → ℂ
abbrev Family (d : ℕ) := ℕ → ℝ → Coeff d

def latticeSq {d : ℕ} (k : Mode d) : ℤ :=
  ∑ i : Fin d, (k i) ^ 2

/-- Nonzero lattice modes in the Euclidean ball of radius N. -/
def unitModes (d N : ℕ) : Finset (Mode d) := by
  classical
  let indices : Finset (Fin d → Fin (2 * N + 1)) := Finset.univ
  let cube : Finset (Mode d) :=
    indices.image (fun q i => ((q i).val : ℤ) - (N : ℤ))
  exact cube.filter (fun k => k ≠ 0 ∧ latticeSq k ≤ (N : ℤ) ^ 2)

/-- Squared homogeneous Sobolev weight of order (d-1)/2. -/
def frequencyWeight {d : ℕ} (k : Mode d) : ℝ :=
  (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ (d - 1)

def spectralSquare {d : ℕ} (s : Finset (Mode d)) (v : Coeff d) : ℝ :=
  ∑ k ∈ s, ∑ i : Fin d, frequencyWeight k * Complex.normSq (v k i)

theorem frequencyWeight_nonneg {d : ℕ} (k : Mode d) : 0 ≤ frequencyWeight k := by
  unfold frequencyWeight
  positivity

theorem spectralSquare_nonneg {d : ℕ} (s : Finset (Mode d)) (v : Coeff d) :
    0 ≤ spectralSquare s v :=
  Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ =>
    mul_nonneg (frequencyWeight_nonneg k) (Complex.normSq_nonneg (v k i))))

theorem frequencyWeight_three (k : Mode 3) :
    frequencyWeight k = (2 * Real.pi) ^ 2 * (latticeSq k : ℝ) := by
  have hsq : 0 ≤ latticeSq k :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (k i))
  have hreal : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast hsq
  change (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt hreal]

theorem spectralSquare_three_eq_dissipation (N : ℕ) (v : Coeff 3) :
    spectralSquare (SingularClosure.cutoffModes N) v =
      SingularClosure.coefficientDissipation N v := by
  simp only [spectralSquare, SingularClosure.coefficientDissipation,
    frequencyWeight_three, latticeSq, SingularClosure.galerkinFreqSq]

variable {d : ℕ}

/-- One real upper bound for all cutoffs and all times in the closed window. -/
def PeakBound (modes : ℕ → Finset (Mode d)) (c : Family d) (H : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (N : ℕ) (t : ℝ), 0 ≤ t → t ≤ H →
    spectralSquare (modes N) (c N t) ≤ K

/-- One real upper bound along arbitrarily large cutoffs, uniformly in time. -/
def CofinalPeakBound (modes : ℕ → Finset (Mode d)) (c : Family d) (H : ℝ) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, ∃ N : ℕ, n ≤ N ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ H → spectralSquare (modes N) (c N t) ≤ K

/-- Positive integer horizons exhaust time. The bound may depend on the horizon. -/
def FourierFinite (modes : ℕ → Finset (Mode d)) (c : Family d) : Prop :=
  ∀ n : ℕ, PeakBound modes c ((n : ℝ) + 1)

/-- Analytic inputs for one datum, one cutoff method, and one viscosity.
The convergence and smooth charge bounds are required only on preterminal windows.
The barrier is a statement about the classical trajectory, not its approximations. -/
structure WindowInputs (modes : ℕ → Finset (Mode d)) (c : Family d)
    (charge : ℝ → ℝ) (τ : ℝ≥0∞) : Prop where
  cutoff_bounded : ∀ (N : ℕ) (H : ℝ), 0 ≤ H → ∃ K : ℝ,
    ∀ t : ℝ, 0 ≤ t → t ≤ H → spectralSquare (modes N) (c N t) ≤ K
  smooth_bounded : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ → ∃ K : ℝ,
    ∀ t : ℝ, 0 ≤ t → t ≤ H → charge t ≤ K
  convergence : ∀ H : ℝ, 0 ≤ H → ENNReal.ofReal H < τ →
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ N : ℕ, n ≤ N →
    ∀ t : ℝ, 0 ≤ t → t ≤ H → |spectralSquare (modes N) (c N t) - charge t| ≤ ε
  barrier : τ < ⊤ → ∀ K : ℝ, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < τ ∧ K < charge t

variable {modes : ℕ → Finset (Mode d)} {c : Family d} {charge : ℝ → ℝ} {τ : ℝ≥0∞}

/-- Time supremum in the nonnegative extended reals, with the value infinity
allowed before any analytic bound is available. -/
def windowPeak (s : ℕ → Finset (Mode d)) (v : Family d) (H : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) H, ENNReal.ofReal (spectralSquare (s N) (v N t.val))

/-- Exact order-theoretic interpretation of the liminf in the Fourier criterion. -/
theorem cofinalPeakBound_iff_liminf_lt_top (H : ℝ) :
    CofinalPeakBound modes c H ↔ atTop.liminf (windowPeak modes c H) < ⊤ := by
  constructor
  · rintro ⟨K, hK⟩
    have hf : ∃ᶠ N in atTop, windowPeak modes c H N ≤ ENNReal.ofReal K := by
      apply frequently_atTop.mpr
      intro n
      obtain ⟨N, hn, hN⟩ := hK n
      refine ⟨N, hn, ?_⟩
      exact iSup_le (fun t : Set.Icc (0 : ℝ) H =>
        ENNReal.ofReal_le_ofReal (hN t.val t.property.1 t.property.2))
    exact lt_of_le_of_lt (liminf_le_of_frequently_le' hf) ENNReal.ofReal_lt_top
  · intro hlim
    obtain ⟨B, hB, hfinite⟩ := exists_between hlim
    have hf : ∃ᶠ N in atTop, windowPeak modes c H N < B :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hB
    refine ⟨B.toReal, ?_⟩
    intro n
    obtain ⟨N, hn, hN⟩ := frequently_atTop.mp hf n
    refine ⟨N, hn, ?_⟩
    intro t ht htH
    apply (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp
    exact (le_iSup (fun s : Set.Icc (0 : ℝ) H =>
      ENNReal.ofReal (spectralSquare (modes N) (c N s.val))) ⟨t, ht, htH⟩).trans hN.le

theorem cofinalPeakBound_of_peakBound {H : ℝ} (hp : PeakBound modes c H) :
    CofinalPeakBound modes c H := by
  obtain ⟨K, hK⟩ := hp
  exact ⟨K, fun n => ⟨n, le_rfl, hK n⟩⟩

private theorem peakBound_of_before (h : WindowInputs modes c charge τ) (H : ℝ)
    (hH : 0 ≤ H) (hbefore : ENNReal.ofReal H < τ) : PeakBound modes c H := by
  obtain ⟨B, hB⟩ := h.smooth_bounded H hH hbefore
  obtain ⟨n, hconv⟩ := h.convergence H hH hbefore 1 (by norm_num)
  have hprefix : ∀ p : ℕ, ∃ K : ℝ, ∀ N : ℕ, N < p → ∀ t : ℝ, 0 ≤ t → t ≤ H →
      spectralSquare (modes N) (c N t) ≤ K := by
    intro p
    induction p with
    | zero => exact ⟨0, fun N hN => ((Nat.not_lt_zero N) hN).elim⟩
    | succ p ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨B', hB'⟩ := h.cutoff_bounded p H hH
      refine ⟨max A B', ?_⟩
      intro N hNp t ht htH
      have hle : N ≤ p := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hA N hlt t ht htH).trans (le_max_left _ _)
      · subst N
        exact (hB' t ht htH).trans (le_max_right _ _)
  obtain ⟨A, hA⟩ := hprefix n
  refine ⟨max A (B + 1), ?_⟩
  intro N t ht htH
  by_cases hN : N < n
  · exact (hA N hN t ht htH).trans (le_max_left _ _)
  · have herr := (abs_le.mp (hconv N (le_of_not_gt hN) t ht htH)).2
    have hb := hB t ht htH
    have hsum : spectralSquare (modes N) (c N t) ≤ B + 1 := by linarith
    exact hsum.trans (le_max_right _ _)

private theorem before_of_cofinalPeakBound (h : WindowInputs modes c charge τ) (H : ℝ)
    (hp : CofinalPeakBound modes c H) : ENNReal.ofReal H < τ := by
  obtain ⟨K, hcof⟩ := hp
  by_contra hbad
  have hτH : τ ≤ ENNReal.ofReal H := le_of_not_gt hbad
  have hfinite : τ < ⊤ := lt_of_le_of_lt hτH (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top)
  obtain ⟨t, ht, hbefore, hbig⟩ := h.barrier hfinite (K + 1)
  have htH : t ≤ H := by
    by_contra! bad
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal bad.le)) (hbefore.trans_le hτH)
  obtain ⟨n, hconv⟩ := h.convergence t ht hbefore 1 (by norm_num)
  obtain ⟨N, hn, hsmall⟩ := hcof n
  have herr := (abs_le.mp (hconv N hn t ht le_rfl)).1
  have hle := hsmall t ht htH
  linarith

theorem peakBound_iff_before (h : WindowInputs modes c charge τ) (H : ℝ) (hH : 0 ≤ H) :
    PeakBound modes c H ↔ ENNReal.ofReal H < τ :=
  ⟨fun hp => before_of_cofinalPeakBound h H (cofinalPeakBound_of_peakBound hp),
   peakBound_of_before h H hH⟩

theorem cofinalPeakBound_iff_before (h : WindowInputs modes c charge τ) (H : ℝ) (hH : 0 ≤ H) :
    CofinalPeakBound modes c H ↔ ENNReal.ofReal H < τ :=
  ⟨before_of_cofinalPeakBound h H,
   fun hb => cofinalPeakBound_of_peakBound (peakBound_of_before h H hH hb)⟩

theorem liminf_peak_lt_top_iff_before (h : WindowInputs modes c charge τ)
    (H : ℝ) (hH : 0 ≤ H) :
    atTop.liminf (windowPeak modes c H) < ⊤ ↔ ENNReal.ofReal H < τ :=
  (cofinalPeakBound_iff_liminf_lt_top H).symm.trans (cofinalPeakBound_iff_before h H hH)

theorem fourierFinite_iff_global (h : WindowInputs modes c charge τ) :
    FourierFinite modes c ↔ τ = ⊤ := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt τ.toReal
    have hb := (peakBound_iff_before h ((n : ℝ) + 1) (by positivity)).mp (hall n)
    have hle : τ ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hne).symm
        _ ≤ ENNReal.ofReal ((n : ℝ) + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    exact (not_lt_of_ge hle) hb
  · intro htop n
    apply (peakBound_iff_before h ((n : ℝ) + 1) (by positivity)).mpr
    rw [htop]
    exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top

theorem zero_fourierFinite (s : ℕ → Finset (Mode d)) :
    FourierFinite s (fun _ _ _ _ => 0) := by
  intro n
  refine ⟨0, ?_⟩
  intro N t ht htH
  simp [spectralSquare]

end ModifiedNSE
