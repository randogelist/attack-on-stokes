import Statements
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX39

/-! Compact windows exhaust the part of the open critical strip away from
the critical line. For an actual Dirichlet L-function each positive
certificate is equivalent to the failure of a uniform lower bound on
one compact set. The certificate is an existence test, with no
decidability or computable modulus assumed. -/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

def gap (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem gap_pos (i : ℕ) : 0 < gap i := by
  unfold gap
  positivity

def window (i : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ (i : ℝ) ∧ gap i ≤ z.re ∧ gap i ≤ 1 - z.re ∧ gap i ≤ |z.re - 1/2|}

theorem window_compact (i : ℕ) : IsCompact (window i) := by
  have hr : IsClosed {z : ℂ | ‖z‖ ≤ (i : ℝ)} :=
    isClosed_le continuous_norm continuous_const
  have hl : IsClosed {z : ℂ | gap i ≤ z.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have hu : IsClosed {z : ℂ | gap i ≤ 1 - z.re} :=
    isClosed_le continuous_const (continuous_const.sub Complex.continuous_re)
  have hd : IsClosed {z : ℂ | gap i ≤ |z.re - 1/2|} :=
    isClosed_le continuous_const (Complex.continuous_re.sub continuous_const).abs
  have hc : IsClosed (window i) := by
    exact hr.inter (hl.inter (hu.inter hd))
  apply (isCompact_closedBall (0 : ℂ) (i : ℝ)).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz.1

theorem window_mono : Monotone window := by
  intro i j hij z hz
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hgap : gap j ≤ gap i := by
    unfold gap
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  exact ⟨hz.1.trans hij', hgap.trans hz.2.1, hgap.trans hz.2.2.1,
    hgap.trans hz.2.2.2⟩

theorem window_strip {i : ℕ} {z : ℂ} (hz : z ∈ window i) :
    0 < z.re ∧ z.re < 1 :=
  ⟨(gap_pos i).trans_le hz.2.1, sub_pos.mp ((gap_pos i).trans_le hz.2.2.1)⟩

theorem window_offline {i : ℕ} {z : ℂ} (hz : z ∈ window i) : z.re ≠ 1/2 :=
  sub_ne_zero.mp (abs_pos.mp ((gap_pos i).trans_le hz.2.2.2))

theorem window_cover (z : ℂ) (hs : 0 < z.re ∧ z.re < 1) (hne : z.re ≠ 1/2) :
    ∃ i, z ∈ window i := by
  let δ := min z.re (min (1 - z.re) |z.re - 1/2|)
  have hp : 0 < δ :=
    lt_min hs.1 (lt_min (sub_pos.mpr hs.2) (abs_pos.mpr (sub_ne_zero.mpr hne)))
  obtain ⟨i, hi⟩ := exists_nat_gt (max ‖z‖ (1 / δ))
  have hg : gap i ≤ δ := by
    have hu : 1 / δ < (i : ℝ) + 1 := by
      have h' : 1 / δ < (i : ℝ) := (le_max_right _ _).trans_lt hi
      linarith
    have h := (div_lt_iff₀ hp).mp hu
    apply (div_le_iff₀ (by positivity : 0 < (i : ℝ) + 1)).mpr
    rw [mul_comm]
    exact h.le
  have h1 : gap i ≤ min (1-z.re) |z.re - 1/2| := hg.trans (min_le_right _ _)
  exact ⟨i, (le_max_left _ _).trans hi.le, hg.trans (min_le_left _ _),
    h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩

theorem window_exhaustion (z : ℂ) :
    (∃ i, z ∈ window i) ↔ (0 < z.re ∧ z.re < 1) ∧ z.re ≠ 1/2 := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨window_strip hi, window_offline hi⟩
  · exact fun h => window_cover z h.1 h.2

/-- All predicates on the strip have a cap-one supplier. At stage N a
witness must already lie in the closed ball of radius N. -/
def windowCert (Z : ℂ → Prop) (hz : ∀ z, Z z → 0 < z.re ∧ z.re < 1) :
    DiskCertificates where
  marked := fun _ => False
  stripZero := Z
  cap := fun _ => 1
  cap_pos := fun _ => Nat.zero_lt_one
  realized := fun i l => l = 1 ∧ ∃ z ∈ window i, Z z
  test := fun i l N => l = 1 ∧ ∃ z ∈ window i, Z z ∧ ‖z‖ ≤ (N : ℝ)
  test_sound := by
    rintro i l _ _ n ⟨hl, z, hi, hZ, _⟩
    exact ⟨hl, z, hi, hZ⟩
  test_complete := by
    rintro i l _ _ ⟨hl, z, hi, hZ⟩
    exact ⟨i, hl, z, hi, hZ, hi.1⟩
  contains := by
    rintro i l _ ⟨_, z, hi, hZ⟩
    exact ⟨z, hZ, window_offline hi⟩
  disks := by
    intro z hZ hne
    obtain ⟨i, hi⟩ := window_cover z (hz z hZ) hne
    exact ⟨i, rfl, z, hi, hZ⟩

theorem windowCert_line (Z : ℂ → Prop) (hz : ∀ z, Z z → 0 < z.re ∧ z.re < 1) :
    (windowCert Z hz).location.Line ↔ ∀ z, Z z → z.re = 1/2 := by
  change (∀ z : ℂ, False ∨ Z z → z.re = 1/2) ↔ _
  simp

theorem windowCert_test_of_le (Z : ℂ → Prop) (hz : ∀ z, Z z → 0 < z.re ∧ z.re < 1)
    {i N : ℕ} (hi : i ≤ N) :
    (windowCert Z hz).test i 1 N ↔ ∃ z ∈ window i, Z z := by
  constructor
  · rintro ⟨_, z, hw, hZ, _⟩
    exact ⟨z, hw, hZ⟩
  · rintro ⟨z, hw, hZ⟩
    exact ⟨rfl, z, hw, hZ, hw.1.trans (Nat.cast_le.mpr hi)⟩

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem window_LFunction_continuous (i : ℕ) : ContinuousOn χ.LFunction (window i) := by
  intro z hz
  have hne : z ≠ 1 := by
    intro he
    have hlt := (window_strip hz).2
    rw [he, Complex.one_re] at hlt
    exact (lt_irrefl _ hlt)
  exact (χ.differentiableAt_LFunction z (Or.inl hne)).continuousAt.continuousWithinAt

def windowLowerBound (i : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z ∈ window i, c ≤ ‖χ.LFunction z‖

theorem window_lowerBound_iff (i : ℕ) :
    windowLowerBound χ i ↔ ∀ z ∈ window i, χ.LFunction z ≠ 0 := by
  constructor
  · rintro ⟨c, hc, h⟩ z hz he
    have hle := h z hz
    rw [he, norm_zero] at hle
    exact hc.not_ge hle
  · intro hn
    by_cases hw : (window i).Nonempty
    · obtain ⟨z, hz, hm⟩ := (window_compact i).exists_isMinOn hw
        (window_LFunction_continuous χ i).norm
      exact ⟨‖χ.LFunction z‖, norm_pos_iff.mpr (hn z hz), fun _ hy => hm hy⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hw ⟨z, hz⟩).elim⟩

theorem window_zero_iff_no_bound (i : ℕ) :
    (∃ z ∈ window i, χ.LFunction z = 0) ↔ ¬ windowLowerBound χ i := by
  rw [window_lowerBound_iff]
  constructor
  · rintro ⟨z, hz, he⟩ hn
    exact hn z hz he
  · intro hn
    by_contra he
    exact hn (fun z hz h => he ⟨z, hz, h⟩)

def characterWindowCert : DiskCertificates :=
  windowCert (fun z => (0 < z.re ∧ z.re < 1) ∧ χ.LFunction z = 0) (fun _ h => h.1)

/-- A concrete analytic interpretation of a finite stage, valid as soon
as the stage includes the entire window. -/
theorem characterWindow_test_iff {i N : ℕ} (hi : i ≤ N) :
    (characterWindowCert χ).test i 1 N ↔ ¬ windowLowerBound χ i := by
  unfold characterWindowCert
  rw [windowCert_test_of_le _ _ hi, ← window_zero_iff_no_bound]
  constructor
  · rintro ⟨z, hz, _, he⟩
    exact ⟨z, hz, he⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z, hz, window_strip hz, he⟩

theorem characterWindow_line_iff :
    (characterWindowCert χ).location.Line ↔ ∀ i, windowLowerBound χ i := by
  unfold characterWindowCert
  rw [windowCert_line]
  constructor
  · intro h i
    apply (window_lowerBound_iff χ i).mpr
    intro z hz he
    exact window_offline hz (h z ⟨window_strip hz, he⟩)
  · intro h z hz
    by_contra hne
    obtain ⟨i, hi⟩ := window_cover z hz.1 hne
    exact (window_lowerBound_iff χ i).mp (h i) z hi hz.2

theorem full_iff_window_bounds :
    DirichletLZerosOnLine ↔
      ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m) (i : ℕ), windowLowerBound ψ i := by
  constructor
  · intro h m inst ψ i
    apply (window_lowerBound_iff ψ i).mpr
    intro z hz he
    exact window_offline hz (h m ψ z (window_strip hz).1 (window_strip hz).2 he)
  · intro h m inst ψ z hs ht he
    by_contra hne
    obtain ⟨i, hi⟩ := window_cover z ⟨hs, ht⟩ hne
    exact (window_lowerBound_iff ψ i).mp (h m ψ i) z hi he

theorem primitive_iff_window_bounds :
    PrimitiveDirichletLZerosOnLine ↔
      ∀ (m : ℕ) [NeZero m] (ψ : DirichletCharacter ℂ m), ψ.IsPrimitive →
        ∀ i, windowLowerBound ψ i := by
  constructor
  · intro h m inst ψ hp i
    apply (window_lowerBound_iff ψ i).mpr
    intro z hz he
    exact window_offline hz (h m ψ hp z (window_strip hz).1 (window_strip hz).2 he)
  · intro h m inst ψ hp z hs ht he
    by_contra hne
    obtain ⟨i, hi⟩ := window_cover z ⟨hs, ht⟩ hne
    exact (window_lowerBound_iff ψ i).mp (h m ψ hp i) z hi he

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
