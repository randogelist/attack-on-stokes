import MasterPackage.WeilThetaRationalMomentCoefficientV68_uncompiled
import MasterPackage.WeilThetaRationalPolynomialSampleGapV67_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69

open MasterPackage.WeilThetaRationalMomentCoefficientV68
open MasterPackage.WeilThetaRationalPolynomialSampleGapV67
open MasterPackage.WeilThetaGaussianCanonicalScalesV63
open MasterPackage.WeilThetaContourBridgeV51
open MasterPackage.WeilThetaMomentQuadratureV52
open MasterPackage.WeilXiThetaPolynomialV50

/-!
SOURCE ONLY — UNCOMPILED.

A rational moment table has exact rational complex coefficients by V68.
A rational contour endpoint pair has rational coordinates, and its
affine mesh nodes remain rational by V67. The finite theta polynomial
uses only addition, subtraction, multiplication, natural powers and
division by the rational constant 2. Hence its real and imaginary
parts are rational.

This file formalizes closure of complex rational coordinates under
those operations and derives rational coordinates for every finite
xiPolynomial mesh sample. V67 sample-gap certificates can therefore
omit manual real/imaginary readbacks: those are produced definitionally
from the rational table and rational contour geometry.

The only finite arithmetic input still required is the positive
rational lower bound on squared modulus at each mesh node.
-/

/-- A complex number has rational real and imaginary parts. -/
def HasRationalComplexCoordinates (z : ℂ) : Prop :=
  ∃ x y : ℚ, z.re=(x:ℝ) ∧ z.im=(y:ℝ)

namespace HasRationalComplexCoordinates

theorem ofRat (q : ℚ) :
    HasRationalComplexCoordinates (q:ℂ) := by
  refine ⟨q,0,?_,?_⟩
  · simp
  · simp

theorem zero : HasRationalComplexCoordinates (0:ℂ) :=
  ofRat 0

theorem one : HasRationalComplexCoordinates (1:ℂ) :=
  ofRat 1

theorem add {z w : ℂ}
    (hz : HasRationalComplexCoordinates z)
    (hw : HasRationalComplexCoordinates w) :
    HasRationalComplexCoordinates (z+w) := by
  rcases hz with ⟨a,b,ha,hb⟩
  rcases hw with ⟨c,d,hc,hd⟩
  refine ⟨a+c,b+d,?_,?_⟩
  · simp [Complex.add_re,ha,hc]
  · simp [Complex.add_im,hb,hd]

theorem neg {z : ℂ}
    (hz : HasRationalComplexCoordinates z) :
    HasRationalComplexCoordinates (-z) := by
  rcases hz with ⟨a,b,ha,hb⟩
  refine ⟨-a,-b,?_,?_⟩
  · simp [Complex.neg_re,ha]
  · simp [Complex.neg_im,hb]

theorem sub {z w : ℂ}
    (hz : HasRationalComplexCoordinates z)
    (hw : HasRationalComplexCoordinates w) :
    HasRationalComplexCoordinates (z-w) := by
  exact hz.add (hw.neg)

theorem mul {z w : ℂ}
    (hz : HasRationalComplexCoordinates z)
    (hw : HasRationalComplexCoordinates w) :
    HasRationalComplexCoordinates (z*w) := by
  rcases hz with ⟨a,b,ha,hb⟩
  rcases hw with ⟨c,d,hc,hd⟩
  refine ⟨a*c-b*d,a*d+b*c,?_,?_⟩
  · rw [Complex.mul_re,ha,hb,hc,hd]
    push_cast
    ring
  · rw [Complex.mul_im,ha,hb,hc,hd]
    push_cast
    ring

theorem natPow {z : ℂ}
    (hz : HasRationalComplexCoordinates z) (n : ℕ) :
    HasRationalComplexCoordinates (z^n) := by
  induction n with
  | zero => exact one
  | succ n ih =>
      rw [pow_succ]
      exact ih.mul hz

theorem divRat {z : ℂ}
    (hz : HasRationalComplexCoordinates z) (q : ℚ) :
    HasRationalComplexCoordinates (z/(q:ℂ)) := by
  have hq : HasRationalComplexCoordinates ((q⁻¹:ℚ):ℂ) := ofRat _
  simpa [div_eq_mul_inv] using hz.mul hq

theorem sumNat (f : ℕ→ℂ) (K : ℕ)
    (hf : ∀ k, k<K → HasRationalComplexCoordinates (f k)) :
    HasRationalComplexCoordinates (∑ k ∈ Finset.range K, f k) := by
  induction K with
  | zero =>
      simp
      exact zero
  | succ K ih =>
      rw [Finset.sum_range_succ]
      exact (ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))).add
        (hf K (Nat.lt_succ_self K))

/-- Deterministic coordinates are chosen from the existential rational
    representation. -/
noncomputable def realPart {z : ℂ}
    (h : HasRationalComplexCoordinates z) : ℚ :=
  Classical.choose h

noncomputable def imagPart {z : ℂ}
    (h : HasRationalComplexCoordinates z) : ℚ :=
  Classical.choose (Classical.choose_spec h)

theorem realPart_exact {z : ℂ}
    (h : HasRationalComplexCoordinates z) :
    z.re=(h.realPart:ℝ) :=
  (Classical.choose_spec h).1

theorem imagPart_exact {z : ℂ}
    (h : HasRationalComplexCoordinates z) :
    z.im=(h.imagPart:ℝ) :=
  (Classical.choose_spec (Classical.choose_spec h)).2

end HasRationalComplexCoordinates

/-- Rational complex coordinates are closed under the finite theta
    moment polynomial. -/
theorem momentPolynomial_hasRationalCoordinates
    (K : ℕ) (c : ℕ→ℂ) (s : ℂ)
    (hc : ∀ k, k<K, HasRationalComplexCoordinates (c k))
    (hs : HasRationalComplexCoordinates s) :
    HasRationalComplexCoordinates (momentPolynomial K c s) := by
  have hOneMinus : HasRationalComplexCoordinates (1-s) :=
    HasRationalComplexCoordinates.one.sub hs
  have hterm (k : ℕ) (hk : k<K) :
      HasRationalComplexCoordinates (c k*(s^k+(1-s)^k)) :=
    (hc k hk).mul ((hs.natPow k).add (hOneMinus.natPow k))
  unfold momentPolynomial
  exact HasRationalComplexCoordinates.sumNat
    (fun k => c k*(s^k+(1-s)^k)) K hterm

/-- The finite completed theta polynomial preserves rational complex
    coordinates. -/
theorem xiPolynomial_hasRationalCoordinates
    (K : ℕ) (c : ℕ→ℂ) (s : ℂ)
    (hc : ∀ k, k<K, HasRationalComplexCoordinates (c k))
    (hs : HasRationalComplexCoordinates s) :
    HasRationalComplexCoordinates (xiPolynomial K c s) := by
  have hmoment := momentPolynomial_hasRationalCoordinates K c s hc hs
  have hsm1 := hs.sub HasRationalComplexCoordinates.one
  have hfactor := (hs.mul hsm1).divRat 2
  have hmain := hfactor.mul hmoment
  have hhalf : HasRationalComplexCoordinates ((1/2:ℚ):ℂ) :=
    HasRationalComplexCoordinates.ofRat _
  have hresult := hhalf.add hmain
  simpa [xiPolynomial] using hresult

/-- Rational contour endpoints make every affine mesh node rational. -/
theorem rationalSegment_hasRationalCoordinates
    {a b : ℂ}
    (A : RationalContourEndpoint a)
    (B : RationalContourEndpoint b)
    (J j : ℕ) (hJ : 0<J) (hj : j≤J) :
    HasRationalComplexCoordinates
      (CountRectangle.segment a b (unitNode J j)) := by
  obtain ⟨x,y,hx,hy⟩ := rational_contour_node A B J j hJ hj
  exact ⟨x,y,hx,hy⟩

/-- V68's exact rational coefficient theorem supplies the input
    needed by the polynomial-coordinate closure theorem. -/
theorem autoGaussianMomentCoefficient_hasRationalCoordinates
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (k : ℕ) (hk : k<K) :
    HasRationalComplexCoordinates
      ((autoGaussianThetaMomentTable T N K J p Nlog hT hJ).coefficient k) := by
  rcases AUTO_GAUSSIAN_THETA_COEFFICIENT_IS_RATIONAL
      T N K J p Nlog hT hJ k hk with ⟨q,hq⟩
  rw [hq]
  exact HasRationalComplexCoordinates.ofRat q

/-- Each polynomial sample at a rational contour endpoint and rational
    Gaussian moment table has rational real/imaginary coordinates. -/
theorem autoGaussianPolynomialSample_hasRationalCoordinates
    {a b : ℂ}
    (A : RationalContourEndpoint a)
    (B : RationalContourEndpoint b)
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J)
    (j : ℕ) (hj : j≤J) :
    HasRationalComplexCoordinates
      (xiPolynomial K
        (autoGaussianThetaMomentTable T N K J p Nlog hT hJ).coefficient
        (CountRectangle.segment a b (unitNode J j)) ) := by
  apply xiPolynomial_hasRationalCoordinates
  · intro k hk
    exact autoGaussianMomentCoefficient_hasRationalCoordinates
      T N K J p Nlog hT hJ k hk
  · exact rationalSegment_hasRationalCoordinates A B J j hJ hj

/-- Convert the derived exact rational coordinates and one rational
    squared-modulus lower bound into the V67 sample certificate. -/
def rationalPolynomialSampleCertificate
    {z : ℂ} (h : HasRationalComplexCoordinates z)
    (m : ℚ) (hm : 0<m)
    (hmsq : m^2≤(h.realPart)^2+(h.imagPart)^2) :
    RationalPolynomialSampleCertificate z where
  realPart := h.realPart
  imagPart := h.imagPart
  realPart_exact := h.realPart_exact
  imagPart_exact := h.imagPart_exact
  lowerBound := m
  lowerBound_pos := hm
  lowerBound_sq_le := hmsq

/-- A rational sample margin table now need not store real/imaginary
    polynomial readbacks: V69 derives them from V63 and the rational
    contour endpoints. -/
structure AutoRationalPolynomialSampleMargins
    {a b : ℂ}
    (A : RationalContourEndpoint a)
    (B : RationalContourEndpoint b)
    (T : ℚ) (N K J p Nlog : ℕ)
    (hT : 1≤T) (hJ : 0<J) where
  margin : ∀ j, j≤J → ℚ
  margin_pos : ∀ j hj, 0<margin j hj
  margin_sq : ∀ j hj,
    (margin j hj)^2 ≤
      ((autoGaussianPolynomialSample_hasRationalCoordinates A B T N K J p Nlog
        hT hJ j hj).realPart)^2+
      ((autoGaussianPolynomialSample_hasRationalCoordinates A B T N K J p Nlog
        hT hJ j hj).imagPart)^2

namespace AutoRationalPolynomialSampleMargins

variable {a b : ℂ}
variable {A : RationalContourEndpoint a} {B : RationalContourEndpoint b}
variable {T : ℚ} {N K J p Nlog : ℕ} {hT : 1≤T} {hJ : 0<J}
variable (P : AutoRationalPolynomialSampleMargins A B T N K J p Nlog hT hJ)

def toV67Certificate (j : ℕ) (hj : j≤J) :
    RationalPolynomialSampleCertificate
      (xiPolynomial K
        (autoGaussianThetaMomentTable T N K J p Nlog hT hJ).coefficient
        (CountRectangle.segment a b (unitNode J j))) :=
  rationalPolynomialSampleCertificate
    (autoGaussianPolynomialSample_hasRationalCoordinates A B T N K J p Nlog
      hT hJ j hj)
    (P.margin j hj) (P.margin_pos j hj) (P.margin_sq j hj)

end AutoRationalPolynomialSampleMargins

end MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69

#print axioms MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69.momentPolynomial_hasRationalCoordinates
#print axioms MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69.xiPolynomial_hasRationalCoordinates
#print axioms MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69.autoGaussianPolynomialSample_hasRationalCoordinates
#print axioms MasterPackage.WeilThetaGaussianPolynomialRationalCoordinatesV69.AutoRationalPolynomialSampleMargins.toV67Certificate
