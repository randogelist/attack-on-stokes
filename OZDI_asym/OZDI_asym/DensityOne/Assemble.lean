import OZDI_asym.DensityOne.IntegralRows
import OZDI_asym.DensityOne.FrameMass

/-!
# The single coefficient estimate needed before assembling an offset block

This condition concerns only a finite matrix of ordinary Dirichlet coefficients.
There are no shifts of evaluated polynomials and no exceptional sets in it.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

def Detect (i : ℕ) : Prop :=
  ∀ w : ℕ → ℂ, (∃ j ∈ monoCols (shellDegree i), ‖w j‖ = 1) →
    ∃ n < shellSize i, Real.exp (-shellU (2 ^ i) (shellSize i)) ≤
      ‖∑ j ∈ monoCols (shellDegree i), w j * coefficients (monoBasis j) (n + 1)‖

theorem rows_of_detect (i : ℕ) (hs : 8 ≤ shellSize i)
    (hc : (monoCols (shellDegree i)).card ≤ shellSize i)
    (hm : (∑ j ∈ monoCols (shellDegree i), ∑' l : ℕ, ‖coefficients (monoBasis j) (l+1)‖) ≤
      Real.exp (shellU (2^i) (shellSize i))) (hd : Detect i) :
    RowsAt movingBox (2 ^ i - 1) (2 ^ i)
      (2 ^ i / shellSize i ^ 6) (shellSize i ^ shellSize i) := by
  intro start A hA hsites P hp
  let R : ℕ := 2 ^ i
  let s := shellSize i
  let t := shellDegree i
  let T := R / s^6
  let U := shellU R s
  let B := R + start
  let r (j : ℕ) := site (R-1) j
  let u (j : ℕ) := r j - B
  have hr : 0 < R := pow_pos (by decide : 0 < (2 : ℕ)) i
  have hrj (j : ℕ) : r j = R + j := by unfold r site; omega
  have hj (j : ℕ) (hj : j ∈ A) : j < R ∧ start ≤ j ∧ j ≤ start + T := hsites j hj
  have hlo (j : ℕ) (hj' : j ∈ A) : B ≤ r j := by
    rw [hrj]
    exact Nat.add_le_add_left (hj j hj').2.1 _
  have hhi (j : ℕ) (hj' : j ∈ A) : r j ≤ 2 * R := by
    rw [hrj]
    have := (hj j hj').1
    omega
  have hu : 1 ≤ U := shellU_one hs (shell_log_lower hs)
  have ht : (T : ℝ) ≤ U := shellU_floor hs
  have ha (j : ℕ) (hj' : j ∈ A) :
      movingBox.height (r j) ≤ Real.exp U ∧
        movingBox.base (r j) ∈ Set.Icc (0 : ℝ) (point s) :=
    shell_parameters hs (shell_log_lower hs) hr
      (by rw [hrj]; omega) (hhi j hj')
  have hh (j : ℕ) (hj' : j ∈ A) : complexHeight (liftTest (P j)) ≤ Real.exp U :=
    (hp j hj').2.2.2.2.trans (ha j hj').1
  have hb (j : ℕ) (hj' : j ∈ A) :
      (P j).totalDegree ≤ t ∧ (∀ k ∈ (P j).vars, k.1 ≤ t ∧ k.2 ≤ t) := by
    obtain ⟨hl, _, hdeg, hvar, _⟩ := hp j hj'
    have h2 : 3 ≤ r j := hl
    have hmax : movingBox.degree (r j) ≤ t :=
      degreeAt_le_shellDegree (by omega : 2 ≤ r j)
        (by rw [pow_succ, Nat.mul_comm]; exact hhi j hj')
    refine ⟨hdeg.trans hmax, ?_⟩
    intro k hk
    exact ⟨(hvar k hk).1.trans hmax, (hvar k hk).2.trans hmax⟩
  have hinj : Set.InjOn u (↑A : Set ℕ) := by
    intro j hj' k hk he
    have hl := hlo j hj'
    have hl' := hlo k hk
    unfold u at he
    rw [hrj j, hrj k] at he
    rw [hrj] at hl hl'
    omega
  have huT (j : ℕ) (hj' : j ∈ A) : u j ≤ T := by
    have := (hj j hj').2.2
    have hstart := (hj j hj').2.1
    unfold u B
    rw [hrj]
    omega
  have hne (j : ℕ) (hj' : j ∈ A) : ∃ k ∈ monoCols t, monoRow (P j) k ≠ 0 :=
    monoRow_nonzero (hp j hj').2.1 (hb j hj').1 (hb j hj').2
  obtain ⟨w,z,hw,hrows,hwgt⟩ :=
    integral_weight_rows P hs hu ht hc hA u hinj huT hne hh
  let F : CoefficientFrame :=
    { cols := monoCols t
      basis := monoBasis
      K := s
      separation := Real.exp (-U)
      detect := hd }
  exact ⟨{
    frame := F
    B := B
    R := R
    H := Real.exp U
    M := Real.exp U
    W := Real.exp (U * (s : ℝ)^4)
    a := fun j => monoRow (P j)
    w := w
    z := z
    start := Nat.le_add_right R start
    late := hlo
    height_nonneg := (Real.exp_pos _).le
    mass_nonneg := (Real.exp_pos _).le
    repr_coeff := fun j hj' => monoRow_repr (hb j hj').1 (hb j hj').2
    basis_mass := hm
    entries := fun j hj' k _ => (monoRow_bound (P j) k).trans (hh j hj')
    height := hh
    base := fun j hj' => (ha j hj').2
    unit_entry := hw
    rows := hrows
    weights := hwgt
    gap := shell_gap hs hu (Real.exp_pos _).le le_rfl }⟩

theorem eventual_rows (h : ∀ᶠ i : ℕ in atTop, Detect i) :
    ∀ᶠ i : ℕ in atTop, RowsAt movingBox (2 ^ i - 1) (2 ^ i)
      (2 ^ i / shellSize i ^ 6) (shellSize i ^ shellSize i) := by
  filter_upwards [shellSize_tendsto.eventually_ge_atTop 8, shellDegree_monomials,
    frame_mass, h] with i hs hc hm hd
  exact rows_of_detect i hs ((card_monoCols _).trans hc) hm hd

end Secondgen.Admission.OZDIAsym.DensityOne

end
