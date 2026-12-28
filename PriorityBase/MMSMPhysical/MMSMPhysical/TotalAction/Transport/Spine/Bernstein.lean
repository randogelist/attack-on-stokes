import MMSMPhysical.TotalAction.Realize.Spine.Mask
import Mathlib.Analysis.Real.Pi.Bounds

/-!
BX38, (84)–(85). One real Hilbert space of scalar Fourier magnitudes
per piece suffices. The carrier may be a counting or a Lebesgue L² space.
The spatial inputs are stated before the Cauchy–Schwarz step. They include
the frequency cube or lattice count, inversion, and the mass bound.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05

def kappa (d : ℕ) : ℝ := Real.sqrt ((3 / (2 * Real.pi)) ^ d)

lemma kappa_nonneg (d : ℕ) : 0 ≤ kappa d := Real.sqrt_nonneg _

theorem kappa_le {d : ℕ} (hd : 3 ≤ d) : kappa d ≤ 1 / 3 := by
  have hp := Real.pi_pos
  have hb : 3 / (2 * Real.pi) ≤ 12 / 25 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith only [Real.pi_gt_d2]
  unfold kappa
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  refine (pow_le_pow_left₀ (by positivity) hb d).trans ?_
  have h : ∀ n : ℕ, (12 / 25 : ℝ) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 12 / 25)).trans
        (by norm_num)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add]
  linarith only [h n]

/-- Alternatives for the frequency measure. In the torus branch the
zero mode has already been removed. The empty branch handles s < 2π. -/
def FrequencyCube (d : ℕ) (s vol : ℝ) : Prop :=
  vol ≤ (s / Real.pi) ^ d ∨ vol = 0 ∨
    (1 ≤ s / (2 * Real.pi) ∧
      vol ≤ (2 * (⌊s / (2 * Real.pi)⌋₊ : ℝ) + 1) ^ d)

theorem FrequencyCube.bound {d : ℕ} {s vol : ℝ} (h : FrequencyCube d s vol)
    (hs : 0 ≤ s) : vol ≤ (3 / (2 * Real.pi)) ^ d * s ^ d := by
  have hp := Real.pi_pos
  rw [← mul_pow]
  rcases h with hc | he | ⟨hn, hc⟩
  · refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have h0 : 0 ≤ s / Real.pi := by positivity
    rw [show 3 / (2 * Real.pi) * s = 3 / 2 * (s / Real.pi) by
      field_simp <;> ring]
    linarith only [h0]
  · rw [he]
    positivity
  · refine hc.trans (pow_le_pow_left₀ (by positivity) ?_ d)
    have hf := Nat.floor_le (by positivity : 0 ≤ s / (2 * Real.pi))
    rw [show 3 / (2 * Real.pi) * s = 3 * (s / (2 * Real.pi)) by ring]
    linarith only [hn, hf]

/-- On the frequency set, one is its indicator and a is the Euclidean
length of the vector coefficient. This packages just three scalar identities
and inequalities and allows each piece to use its own carrier. -/
inductive Coefficients (vol mass l1 : ℝ) : Prop where
  | ofL2 {C : Type} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
      (one a : C) (volume : ‖one‖ ^ 2 = vol) (plancherel : ‖a‖ ^ 2 ≤ mass)
      (integral : l1 = ⟪one, a⟫) : Coefficients vol mass l1

theorem Coefficients.cauchy {vol mass l1 : ℝ} (c : Coefficients vol mass l1) :
    l1 ≤ Real.sqrt vol * Real.sqrt mass := by
  cases c with
  | ofL2 one a hv hm hi =>
    rw [hi, ← hv, Real.sqrt_sq (norm_nonneg one)]
    have ha := Real.sqrt_le_sqrt hm
    rw [Real.sqrt_sq (norm_nonneg a)] at ha
    exact (le_abs_self _).trans ((abs_real_inner_le_norm one a).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg one)))

/-- Inversion uses the L¹ mass of the Fourier magnitudes. For the gradient
one takes the Frobenius norm and uses ω ≤ radius on the piece. -/
structure FourierPiece (d : ℕ) where
  radius : ℝ
  vol : ℝ
  mass : ℝ
  l1 : ℝ
  amp : ℝ
  grad : ℝ
  radius_nn : 0 ≤ radius
  geometry : FrequencyCube d radius vol
  coeff : Coefficients vol mass l1
  inversion : amp ≤ l1
  gradient : grad ≤ radius * l1

variable {d : ℕ} {q L Htop : ℝ}

def FourierPiece.weight (f : FourierPiece d) : ℝ :=
  Real.sqrt (f.radius ^ d * f.mass)

theorem FourierPiece.weight_le (f : FourierPiece d) {s m : ℝ}
    (hs : f.radius = s) (hm : f.mass ≤ m) :
    f.weight ≤ Real.sqrt (s ^ d * m) := by
  rw [← hs]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm (pow_nonneg f.radius_nn d))

theorem FourierPiece.l1_le (f : FourierPiece d) : f.l1 ≤ kappa d * f.weight := by
  refine f.coeff.cauchy.trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
    (f.geometry.bound f.radius_nn)) (Real.sqrt_nonneg f.mass)).trans_eq ?_
  unfold kappa FourierPiece.weight
  have hp := Real.pi_pos
  rw [Real.sqrt_mul (by positivity : 0 ≤ (3 / (2 * Real.pi)) ^ d),
    Real.sqrt_mul (pow_nonneg f.radius_nn d), mul_assoc]

theorem FourierPiece.bernstein (f : FourierPiece d) :
    f.amp ≤ kappa d * f.weight ∧ f.grad ≤ f.radius * (kappa d * f.weight) :=
  ⟨f.inversion.trans f.l1_le,
    f.gradient.trans (mul_le_mul_of_nonneg_left f.l1_le f.radius_nn)⟩

theorem FourierPiece.grad_le (f : FourierPiece d) {s : ℝ} (hs : f.radius ≤ s) :
    f.grad ≤ s * (kappa d * f.weight) :=
  f.bernstein.2.trans (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (kappa_nonneg d) (Real.sqrt_nonneg _)))

/-- The j lower annuli may be absent. The initial ball is always separate. -/
structure Spectrum (d : ℕ) (q L Htop : ℝ) where
  j : ℕ
  ball : FourierPiece d
  band : ℕ → FourierPiece d
  ball_le : ball.radius ≤ q / 2
  band_le : ∀ i ∈ Finset.range j, (band i).radius ≤ q / 2
  top_le : (band j).radius ≤ q
  below : ball.weight + ∑ i ∈ Finset.range j, (band i).weight ≤ L
  last : (band j).weight ≤ Htop

/-- Assemble the exact weights of (77) from energy and separate shell
mass bounds. There is no budget assumption on the function Y. -/
def Spectrum.ofDyadic (j : ℕ) {k E : ℝ} (hk : 0 < k) (Y : ℕ → ℝ)
    (ball : FourierPiece d) (band : ℕ → FourierPiece d)
    (br : ball.radius = k) (bm : ball.mass ≤ E)
    (sr : ∀ i ≤ j, (band i).radius = frequency k (i+1))
    (sm : ∀ i ≤ j, (band i).mass ≤ Y i) :
    Spectrum d (frequency k (j+1))
      (Real.sqrt (k ^ d * E) +
        ∑ i ∈ Finset.range j, Real.sqrt (frequency k (i+1) ^ d * Y i))
      (Real.sqrt (frequency k (j+1) ^ d * Y j)) := by
  have half : frequency k (j+1) / 2 = frequency k j := by
    rw [frequency, frequency, pow_succ]
    ring
  have mono : Monotone (frequency k) := by
    intro i n hin
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hin) hk.le
  refine ⟨j, ball, band, ?_, ?_, (sr j le_rfl).le, ?_,
    (band j).weight_le (sr j le_rfl) (sm j le_rfl)⟩
  · rw [br, half]
    simpa [frequency] using mono (Nat.zero_le j)
  · intro i hi
    have hij := Finset.mem_range.mp hi
    rw [sr i hij.le, half]
    exact mono hij
  · refine add_le_add (ball.weight_le br bm) (Finset.sum_le_sum ?_)
    intro i hi
    have hij := (Finset.mem_range.mp hi).le
    exact (band i).weight_le (sr i hij) (sm i hij)

def Spectrum.lowAmp (s : Spectrum d q L Htop) : ℝ :=
  s.ball.amp + ∑ i ∈ Finset.range s.j, (s.band i).amp

def Spectrum.gradV (s : Spectrum d q L Htop) : ℝ :=
  s.ball.grad + (∑ i ∈ Finset.range s.j, (s.band i).grad) + (s.band s.j).grad

theorem Spectrum.low_le (s : Spectrum d q L Htop) : s.lowAmp ≤ kappa d * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s.below (kappa_nonneg d))
  rw [mul_add, Finset.mul_sum]
  exact add_le_add s.ball.bernstein.1 (Finset.sum_le_sum fun i _ => (s.band i).bernstein.1)

theorem Spectrum.grad_le (s : Spectrum d q L Htop) (hq : 0 < q) :
    s.gradV ≤ kappa d * q * (L / 2 + Htop) := by
  have hk := kappa_nonneg d
  have hlo : s.ball.grad + (∑ i ∈ Finset.range s.j, (s.band i).grad) ≤
      q / 2 * (kappa d * L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left s.below hk) (by positivity : 0 ≤ q / 2))
    rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
    exact add_le_add (s.ball.grad_le s.ball_le)
      (Finset.sum_le_sum fun i hi => (s.band i).grad_le (s.band_le i hi))
  have htop := ((s.band s.j).grad_le s.top_le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s.last hk) hq.le)
  exact (add_le_add hlo htop).trans_eq (by ring)

end MMSMPhysical.TotalAction.Realize.R05
end
