import KTheta6N.Spine.MiddleEnvelope
import KTheta6N.Spine.FourthRateFloorBand

/-!
# Endpoint tests for the middle-prime lower envelope

At each scale the integer floors and the two directions of the counting
events are determined by endpoint bounds. The two event cuts are affine
inside the interval. Their order follows from their order at the two ends.
The actual value at the included endpoint is checked separately, including
the case where an event changes direction there.

The certificate type contains finite arithmetic conditions. No list of
certified cells or proof of its existence is asserted in this file.
-/

open KTheta
open scoped BigOperators

namespace KTheta6N
noncomputable section

namespace MiddleCell

/-- Arithmetic evaluation at an included endpoint, using the exact event
formula even if the two cuts coincide. -/
def pointDeficit (x : ℝ) : ℝ :=
  let z := ActualDeficit.baseOffset x
  let a := -5 * ActualDeficit.countDirection x
  let b := ActualDeficit.countDirection (8*x)
  let c := RateEventIntegral.eventCut x
  let d := RateEventIntegral.eventCut (8*x)
  ThirdRateAffine.deficitValue (z+a+b)/2 -
    ThirdRateAffine.firstJump z a * c - ThirdRateAffine.secondJump z b * d -
      ThirdRateAffine.mixedJump z a b * max c d

def pointValue (x : ℝ) : ℝ :=
  12*((⌊8*x⌋ : ℤ) : ℝ) - 60*((⌊x⌋ : ℤ) : ℝ) -
    2*(6*(⌊12*x⌋₊ : ℝ) - (⌊12*x⌋₊ : ℝ)*((⌊12*x⌋₊ : ℝ)+1)/(4*x)) +
    6*(NextProof.Rate.level x : ℝ) - pointDeficit x/x - 24

theorem profile_eq_pointValue (x : ℝ) (hx : 0 < x) :
    NextProof.Rate.profile x = pointValue x := by
  have hd : NextProof.Rate.deficitIntegral x = pointDeficit x :=
    ThirdRateAffine.deficit_integral_linear_in_cuts x
  unfold NextProof.Rate.profile pointValue
  rw [ThirdRateQuotient.quotient_integral_formula x hx, hd]

/-- A floor value and the chosen half of its unit interval. -/
structure Event where
  m : ℤ
  low : Bool

namespace Event

def direction (e : Event) : ℤ := if e.low then -1 else 1
def u (e : Event) : ℝ := if e.low then -(e.m : ℝ) else 1 + (e.m : ℝ)
def v (e : Event) (k : ℝ) : ℝ := if e.low then k else -k
def line (e : Event) (k x : ℝ) : ℝ := e.u + e.v k * x

def Valid (e : Event) (k l r : ℝ) : Prop :=
  (e.m : ℝ) ≤ k*l ∧ k*r ≤ ((e.m+1 : ℤ) : ℝ) ∧
    (if e.low then k*r - (e.m : ℝ) ≤ 1/2 else 1/2 ≤ k*l - (e.m : ℝ))

theorem inside (e : Event) {k l r x : ℝ} (hk : 0 < k)
    (h : e.Valid k l r) (hx : x ∈ Set.Ioo l r) :
    (⌊k*x⌋ : ℤ) = e.m ∧ ActualDeficit.countDirection (k*x) = e.direction ∧
      RateEventIntegral.eventCut (k*x) = e.line k x := by
  obtain ⟨hl, hr, hhalf⟩ := h
  have hf := FourthRateFloorBand.int_floor_on_open l r k e.m hk hl hr x hx
  refine ⟨hf, ?_⟩
  by_cases hb : e.low = true
  · rw [if_pos hb] at hhalf
    have hh : k*x - (e.m : ℝ) ≤ 1/2 := by
      have hh' := mul_lt_mul_of_pos_left hx.2 hk
      linarith only [hhalf, hh']
    have ht := FourthRateSemantics.low_event_of_floor (k*x) e.m hf hh
    simp only [direction, line, u, v, if_pos hb]
    exact ⟨ht.1, ht.2.trans (by ring)⟩
  · rw [if_neg hb] at hhalf
    have hh : 1/2 < k*x - (e.m : ℝ) := by
      have hh' := mul_lt_mul_of_pos_left hx.1 hk
      linarith only [hhalf, hh']
    have ht := FourthRateSemantics.high_event_of_floor (k*x) e.m hf hh
    simp only [direction, line, u, v, if_neg hb]
    exact ⟨ht.1, ht.2.trans (by ring)⟩

end Event

/-- The order of two affine cuts throughout a cell follows by checking both
endpoints, with either direction allowed for the difference of the slopes. -/
theorem affine_order {l r x u v s t : ℝ} (hx : x ∈ Set.Ioo l r)
    (hl : u + v*l ≤ s + t*l) (hr : u + v*r ≤ s + t*r) :
    u + v*x ≤ s + t*x := by
  rcases le_total v t with hv | hv
  · have h := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hx.1.le)
    nlinarith only [hl, h]
  · have h := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hx.2.le)
    nlinarith only [hr, h]

structure Data where
  one : Event
  eight : Event
  f : ℤ
  q : ℕ

namespace Data

def z (s : Data) : ℤ := (s.f-1) - 5*(2*s.one.m+1) + (2*s.eight.m+1)
def a (s : Data) : ℤ := -5*s.one.direction
def b (s : Data) : ℤ := s.eight.direction

/-- Coefficientwise lower bounds on the open interval imply a lower bound
for A+B/x because x is positive. Equality of both coefficients is allowed. -/
def Coefficients (s : Data) (A B d₀ d₁ : ℝ) : Prop :=
  A ≤ 12*(s.eight.m:ℝ) - 60*(s.one.m:ℝ) + 6*((s.f-1:ℤ):ℝ) - 24 -
        12*(s.q:ℝ) - d₁ ∧
  B ≤ (s.q:ℝ)*((s.q:ℝ)+1)/2 - d₀

def First (s : Data) (l r A B : ℝ) : Prop :=
  s.eight.line 8 l ≤ s.one.line 1 l ∧ s.eight.line 8 r ≤ s.one.line 1 r ∧
    s.Coefficients A B
      (ThirdRateAffine.constantFirstMax s.z s.a s.b s.one.u s.eight.u)
      (ThirdRateAffine.slopeFirstMax s.z s.a s.b (s.one.v 1) (s.eight.v 8))

def Second (s : Data) (l r A B : ℝ) : Prop :=
  s.one.line 1 l ≤ s.eight.line 8 l ∧ s.one.line 1 r ≤ s.eight.line 8 r ∧
    s.Coefficients A B
      (ThirdRateAffine.constantSecondMax s.z s.a s.b s.one.u s.eight.u)
      (ThirdRateAffine.slopeSecondMax s.z s.a s.b (s.one.v 1) (s.eight.v 8))

/-- The complete tests for a single interval. Each is evaluated at l or r,
or uses only the integer data and the two proposed coefficients. -/
structure Valid (s : Data) (l r A B : ℝ) : Prop where
  one : s.one.Valid 1 l r
  eight : s.eight.Valid 8 l r
  fLeft : (s.f:ℝ) ≤ 18*l
  fRight : 18*r ≤ ((s.f+1:ℤ):ℝ)
  qLeft : (s.q:ℝ) ≤ 12*l
  qRight : 12*r ≤ (s.q:ℝ)+1
  left : A + B/l ≤ pointValue l
  order : s.First l r A B ∨ s.Second l r A B

theorem below (s : Data) {l r A B : ℝ} (hl : 0 < l)
    (h : s.Valid l r A B) (x : ℝ) (hx : x ∈ Set.Ico l r) :
    A + B/x ≤ NextProof.Rate.profile x := by
  rcases eq_or_lt_of_le hx.1 with hleft | hleft
  · subst x
    rw [profile_eq_pointValue l hl]
    exact h.left
  have hxo : x ∈ Set.Ioo l r := ⟨hleft, hx.2⟩
  have hpos := hl.trans hleft
  have hone := s.one.inside (by norm_num : (0 : ℝ) < 1) h.one hxo
  rw [one_mul] at hone
  obtain ⟨hf₁, hd₁, hc₁⟩ := hone
  obtain ⟨hf₈, hd₈, hc₈⟩ := s.eight.inside (by norm_num : (0 : ℝ) < 8) h.eight hxo
  have hf := FourthRateFloorBand.int_floor_on_open l r 18 s.f
    (by norm_num) h.fLeft h.fRight x hxo
  have hq := FourthRateFloorBand.nat_floor_on_open l r 12 s.q
    hl.le (by norm_num) h.qLeft h.qRight x hxo
  have hz : ActualDeficit.baseOffset x = s.z :=
    (FourthRateSemantics.level_and_offset_of_floors x s.one.m s.eight.m s.f
      hf₁ hf₈ hf).2
  have ha : -5 * ActualDeficit.countDirection x = s.a :=
    congrArg (fun z : ℤ => -5*z) hd₁
  have hb : ActualDeficit.countDirection (8*x) = s.b := hd₈
  rcases h.order with ⟨h₁,h₂,hcoeff⟩ | ⟨h₁,h₂,hcoeff⟩
  · have ho : RateEventIntegral.eventCut (8*x) ≤ RateEventIntegral.eventCut x := by
      rw [hc₁, hc₈]
      exact affine_order hxo h₁ h₂
    rw [FourthRateSemantics.profile_of_first_cut_max x hpos s.one.m s.eight.m s.f
      s.z s.a s.b s.q s.one.u (s.one.v 1) s.eight.u (s.eight.v 8)
      hf₁ hf₈ hf hq hz ha hb hc₁ hc₈ ho]
    exact add_le_add hcoeff.1 (div_le_div_of_nonneg_right hcoeff.2 hpos.le)
  · have ho : RateEventIntegral.eventCut x ≤ RateEventIntegral.eventCut (8*x) := by
      rw [hc₁, hc₈]
      exact affine_order hxo h₁ h₂
    rw [FourthRateSemantics.profile_of_second_cut_max x hpos s.one.m s.eight.m s.f
      s.z s.a s.b s.q s.one.u (s.one.v 1) s.eight.u (s.eight.v 8)
      hf₁ hf₈ hf hq hz ha hb hc₁ hc₈ ho]
    exact add_le_add hcoeff.1 (div_le_div_of_nonneg_right hcoeff.2 hpos.le)

end Data
end MiddleCell

/-- Only indices through N occur in the arithmetic tests. There is no
universal quantifier over interior points in this interface. -/
structure MiddleEndpoints where
  N : ℕ
  cut : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  data : ℕ → MiddleCell.Data
  first : cut 0 = 1/3
  last : cut N = 108
  pos : ∀ i ≤ N, 0 < cut i
  mono : ∀ i j, i ≤ j → j ≤ N → cut i ≤ cut j
  strict : ∀ i < N, cut i < cut (i+1)
  cells : ∀ i < N, (data i).Valid (cut i) (cut (i+1)) (A i) (B i)
  margin : -(1727/1000 : ℝ) ≤ ∑ i ∈ Finset.range N,
    (A i * (1/(cut i)-1/(cut (i+1))) +
      B i * ((1/(cut i)^2-1/(cut (i+1))^2)/2))

def MiddleEndpoints.envelope (h : MiddleEndpoints) : MiddleEnvelope where
  N := h.N
  cut := h.cut
  A := h.A
  B := h.B
  first := h.first
  last := h.last
  pos := h.pos
  mono := h.mono
  strict := h.strict
  below := fun i hi => (h.data i).below (h.pos i hi.le) (h.cells i hi)
  margin := h.margin

theorem middleRate_of_endpoints (h : MiddleEndpoints) :
    RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)) :=
  middleRate_of_envelope h.envelope

end
end KTheta6N
