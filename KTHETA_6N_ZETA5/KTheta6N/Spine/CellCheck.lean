import KTheta6N.Spine.MiddleEndpoints
import KTheta6N.Spine.CellPoint

/-!
# Reflection of the single-cell arithmetic checks

All tests use exact rational and integer arithmetic. The two affine branches
correspond to the two possible orders of the event cuts. The included left
endpoint uses its own value, independently of the branch on the interior.
-/

open KTheta

namespace KTheta6N.MiddleCell
noncomputable section

namespace CellReflection

def u (e : Event) : ℚ := if e.low then -(e.m : ℚ) else 1 + (e.m : ℚ)
def v (e : Event) (k : ℚ) : ℚ := if e.low then k else -k
def line (e : Event) (k x : ℚ) : ℚ := u e + v e k * x

abbrev EventTest (e : Event) (k l r : ℚ) : Prop :=
  (e.m : ℚ) ≤ k*l ∧ k*r ≤ ((e.m+1 : ℤ) : ℚ) ∧
    ((e.low = true ∧ k*r - (e.m : ℚ) ≤ 1/2) ∨
     (e.low ≠ true ∧ 1/2 ≤ k*l - (e.m : ℚ)))

def value (z : ℤ) : ℚ := (NextProof.Rate.progressionDeficit z : ℚ)
def jumpOne (s : Data) : ℚ := value (s.z+s.a) - value s.z
def jumpEight (s : Data) : ℚ := value (s.z+s.b) - value s.z
def mixed (s : Data) : ℚ :=
  value (s.z+s.a+s.b) - value (s.z+s.a) - value (s.z+s.b) + value s.z

def firstConstant (s : Data) : ℚ :=
  value (s.z+s.a+s.b)/2 - (jumpOne s + mixed s) * u s.one - jumpEight s * u s.eight

def firstSlope (s : Data) : ℚ :=
  -(jumpOne s + mixed s) * v s.one 1 - jumpEight s * v s.eight 8

def secondConstant (s : Data) : ℚ :=
  value (s.z+s.a+s.b)/2 - jumpOne s * u s.one - (jumpEight s + mixed s) * u s.eight

def secondSlope (s : Data) : ℚ :=
  -jumpOne s * v s.one 1 - (jumpEight s + mixed s) * v s.eight 8

abbrev CoeffTest (s : Data) (A B d₀ d₁ : ℚ) : Prop :=
  A ≤ 12*(s.eight.m:ℚ) - 60*(s.one.m:ℚ) + 6*((s.f-1:ℤ):ℚ) - 24 -
    12*(s.q:ℚ) - d₁ ∧
  B ≤ (s.q:ℚ)*((s.q:ℚ)+1)/2 - d₀

abbrev FirstTest (s : Data) (l r A B : ℚ) : Prop :=
  line s.eight 8 l ≤ line s.one 1 l ∧ line s.eight 8 r ≤ line s.one 1 r ∧
    CoeffTest s A B (firstConstant s) (firstSlope s)

abbrev SecondTest (s : Data) (l r A B : ℚ) : Prop :=
  line s.one 1 l ≤ line s.eight 8 l ∧ line s.one 1 r ≤ line s.eight 8 r ∧
    CoeffTest s A B (secondConstant s) (secondSlope s)

abbrev Tests (s : Data) (l r A B : ℚ) : Prop :=
  EventTest s.one 1 l r ∧ EventTest s.eight 8 l r ∧
  (s.f : ℚ) ≤ 18*l ∧ 18*r ≤ ((s.f+1 : ℤ) : ℚ) ∧
  (s.q : ℚ) ≤ 12*l ∧ 12*r ≤ (s.q : ℚ)+1 ∧
  A + B/l ≤ pointQ l ∧
  (FirstTest s l r A B ∨ SecondTest s l r A B)

end CellReflection

/-- Boolean acceptance for the complete arithmetic test of a single cell. -/
def validQ (s : Data) (l r A B : ℚ) : Bool :=
  decide (CellReflection.Tests s l r A B)

namespace CellReflection

private theorem to_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by
  exact_mod_cast h

private theorem cast_u (e : Event) : (u e : ℝ) = e.u := by
  by_cases h : e.low = true <;> simp [u, Event.u, h]

private theorem cast_v (e : Event) (k : ℚ) : (v e k : ℝ) = e.v (k : ℝ) := by
  by_cases h : e.low = true <;> simp [v, Event.v, h]

private theorem line_sound {e f : Event} {i j x : ℚ}
    (h : line e i x ≤ line f j x) :
    e.line (i:ℝ) (x:ℝ) ≤ f.line (j:ℝ) (x:ℝ) := by
  simpa only [line, Event.line, Rat.cast_add, Rat.cast_mul, cast_u, cast_v]
    using to_real h

private theorem event_sound {e : Event} {k l r : ℚ} (h : EventTest e k l r) :
    e.Valid (k:ℝ) (l:ℝ) (r:ℝ) := by
  obtain ⟨hl, hr, hhalf⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Rat.cast_intCast, Rat.cast_mul] using to_real hl
  · simpa only [Rat.cast_intCast, Rat.cast_mul] using to_real hr
  · rcases hhalf with ⟨hb, ha⟩ | ⟨hb, ha⟩
    · rw [if_pos hb]
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using to_real ha
    · rw [if_neg hb]
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using to_real ha

private theorem cast_value (z : ℤ) :
    (value z : ℝ) = ThirdRateAffine.deficitValue z := by
  simp only [value, ThirdRateAffine.deficitValue, Rat.cast_intCast]

private theorem cast_jumpOne (s : Data) :
    (jumpOne s : ℝ) = ThirdRateAffine.firstJump s.z s.a := by
  simp only [jumpOne, ThirdRateAffine.firstJump, Rat.cast_sub, cast_value]

private theorem cast_jumpEight (s : Data) :
    (jumpEight s : ℝ) = ThirdRateAffine.secondJump s.z s.b := by
  simp only [jumpEight, ThirdRateAffine.secondJump, Rat.cast_sub, cast_value]

private theorem cast_mixed (s : Data) :
    (mixed s : ℝ) = ThirdRateAffine.mixedJump s.z s.a s.b := by
  simp only [mixed, ThirdRateAffine.mixedJump, Rat.cast_add, Rat.cast_sub, cast_value]

private theorem cast_firstConstant (s : Data) :
    (firstConstant s : ℝ) =
      ThirdRateAffine.constantFirstMax s.z s.a s.b s.one.u s.eight.u := by
  simp only [firstConstant, ThirdRateAffine.constantFirstMax, Rat.cast_sub,
    Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, cast_value,
    cast_jumpOne, cast_jumpEight, cast_mixed, cast_u]

private theorem cast_firstSlope (s : Data) :
    (firstSlope s : ℝ) =
      ThirdRateAffine.slopeFirstMax s.z s.a s.b (s.one.v 1) (s.eight.v 8) := by
  simp only [firstSlope, ThirdRateAffine.slopeFirstMax, Rat.cast_sub,
    Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat,
    cast_jumpOne, cast_jumpEight, cast_mixed, cast_v]

private theorem cast_secondConstant (s : Data) :
    (secondConstant s : ℝ) =
      ThirdRateAffine.constantSecondMax s.z s.a s.b s.one.u s.eight.u := by
  simp only [secondConstant, ThirdRateAffine.constantSecondMax, Rat.cast_sub,
    Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, cast_value,
    cast_jumpOne, cast_jumpEight, cast_mixed, cast_u]

private theorem cast_secondSlope (s : Data) :
    (secondSlope s : ℝ) =
      ThirdRateAffine.slopeSecondMax s.z s.a s.b (s.one.v 1) (s.eight.v 8) := by
  simp only [secondSlope, ThirdRateAffine.slopeSecondMax, Rat.cast_sub,
    Rat.cast_neg, Rat.cast_add, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat,
    cast_jumpOne, cast_jumpEight, cast_mixed, cast_v]

private theorem coeff_sound {s : Data} {A B d₀ d₁ : ℚ}
    (h : CoeffTest s A B d₀ d₁) :
    s.Coefficients (A:ℝ) (B:ℝ) (d₀:ℝ) (d₁:ℝ) := by
  constructor
  · simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_intCast] using to_real h.1
  · simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one] using to_real h.2

private theorem first_sound {s : Data} {l r A B : ℚ} (h : FirstTest s l r A B) :
    s.First (l:ℝ) (r:ℝ) (A:ℝ) (B:ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using line_sound h.1
  · simpa using line_sound h.2.1
  · simpa only [cast_firstConstant, cast_firstSlope] using coeff_sound h.2.2

private theorem second_sound {s : Data} {l r A B : ℚ} (h : SecondTest s l r A B) :
    s.Second (l:ℝ) (r:ℝ) (A:ℝ) (B:ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using line_sound h.1
  · simpa using line_sound h.2.1
  · simpa only [cast_secondConstant, cast_secondSlope] using coeff_sound h.2.2

theorem tests_sound {s : Data} {l r A B : ℚ} (h : Tests s l r A B) :
    s.Valid (l:ℝ) (r:ℝ) (A:ℝ) (B:ℝ) := by
  obtain ⟨h₁, h₈, hfL, hfR, hqL, hqR, hleft, hord⟩ := h
  constructor
  · simpa using event_sound h₁
  · simpa using event_sound h₈
  · simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat] using to_real hfL
  · simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat] using to_real hfR
  · simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat] using to_real hqL
  · simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_mul, Rat.cast_one,
      Rat.cast_ofNat] using to_real hqR
  · rw [point_cast]
    simpa only [Rat.cast_add, Rat.cast_div] using to_real hleft
  · exact hord.imp first_sound second_sound

end CellReflection

/-- Every accepted rational record yields all the real endpoint obligations. -/
theorem validQ_sound {s : Data} {l r A B : ℚ} (h : validQ s l r A B = true) :
    s.Valid (l:ℝ) (r:ℝ) (A:ℝ) (B:ℝ) := by
  apply CellReflection.tests_sound
  simpa only [validQ, decide_eq_true_eq] using h

end
end KTheta6N.MiddleCell
