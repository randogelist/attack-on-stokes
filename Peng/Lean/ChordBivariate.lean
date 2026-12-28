import Chord

/-! A bivariate chord certificate. The two endpoint functions use independent
amplitude subdivisions. The full-strip version permits different cutoff pairs
for every sampled function. -/
noncomputable section
namespace Peng.Chord
open Set

variable {D : ℝ → ℝ → ℝ} {a b l r : ℝ} {Ω : Set ℝ}

/-- The outer chord bound and its pointwise penalty as a function of amplitude. -/
def Penalty (D : ℝ → ℝ → ℝ) (Ω : Set ℝ) (l r : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ω, ∃ M : ℝ, Curvature (fun x => D x y) l r M ∧ M * (r-l)^2 / 8 ≤ p y

/-- A common bounded penalty can certify both endpoints, or separate larger
penalties can be used to share evaluations between adjacent ratio cells. -/
theorem Penalty.positive {p : ℝ → ℝ} (h : Penalty D Ω l r p)
    (hl : ∀ y ∈ Ω, 0 < D l y - p y) (hr : ∀ y ∈ Ω, 0 < D r y - p y)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Ω) : 0 < D x y := by
  obtain ⟨_, hc, hp⟩ := h y hy
  exact positive_of_endpoints hc hp (sub_pos.mp (hl y hy)) (sub_pos.mp (hr y hy)) hx

/-- A ratio cell over a compact amplitude range. Each of the two evaluations
uses a finite cover of amplitude cells with separate curvature estimates. -/
def Rectangle (D : ℝ → ℝ → ℝ) (a b l r : ℝ) : Prop :=
  ∃ p q₁ q₂ : ℝ → ℝ, Penalty D (Icc a b) l r p ∧
    (∀ y ∈ Icc a b, p y ≤ q₁ y) ∧ (∀ y ∈ Icc a b, p y ≤ q₂ y) ∧
    Cover (Samples (fun y => D l y - q₁ y)) a b ∧
    Cover (Samples (fun y => D r y - q₂ y)) a b

theorem Rectangle.uniform {p : ℝ → ℝ} (h : Penalty D (Icc a b) l r p)
    (hl : Cover (Samples (fun y => D l y - p y)) a b)
    (hr : Cover (Samples (fun y => D r y - p y)) a b) : Rectangle D a b l r :=
  ⟨p,p,p,h,fun _ _ => le_rfl,fun _ _ => le_rfl,hl,hr⟩

theorem Rectangle.positive (h : Rectangle D a b l r)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc a b) : 0 < D x y := by
  obtain ⟨_, _, _, hc, h₁, h₂, hl, hr⟩ := h
  apply hc.positive _ _ hx hy
  · intro t ht
    exact sub_pos.mpr ((h₁ t ht).trans_lt (sub_pos.mp (positive_on_cover hl t ht)))
  · intro t ht
    exact sub_pos.mpr ((h₂ t ht).trans_lt (sub_pos.mp (positive_on_cover hr t ht)))

/-- Finite nested interval certificates suffice on a closed rectangle. -/
theorem rectangle_positive (h : Cover (Rectangle D a b) l r)
    {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc a b) : 0 < D x y :=
  h.on_interval (Q := fun t => 0 < D t y)
    (fun _ _ hp _ ht => hp.positive ht hy) x hx

/-- An endpoint certificate on the whole line, with two tail inequalities. -/
def Endpoint (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, (∀ y ≤ a, 0 < f y) ∧ Cover (Samples f) a b ∧ (∀ y ≥ b, 0 < f y)

theorem Endpoint.positive {f : ℝ → ℝ} (h : Endpoint f) (y : ℝ) : 0 < f y := by
  obtain ⟨lo, hi, hl, hm, hr⟩ := h
  rcases le_total y lo with hp|hp
  · exact hl y hp
  rcases le_total hi y with hq|hq
  · exact hr y hq
  exact positive_on_cover hm y ⟨hp,hq⟩

/-- A ratio cell over all amplitudes with independently certified endpoints. -/
def Strip (D : ℝ → ℝ → ℝ) (l r : ℝ) : Prop :=
  ∃ p q₁ q₂ : ℝ → ℝ, Penalty D univ l r p ∧ (∀ y, p y ≤ q₁ y) ∧ (∀ y, p y ≤ q₂ y) ∧
    Endpoint (fun y => D l y - q₁ y) ∧ Endpoint (fun y => D r y - q₂ y)

theorem Strip.uniform {p : ℝ → ℝ} (h : Penalty D univ l r p)
    (hl : Endpoint (fun y => D l y - p y)) (hr : Endpoint (fun y => D r y - p y)) :
    Strip D l r :=
  ⟨p,p,p,h,fun _ => le_rfl,fun _ => le_rfl,hl,hr⟩

theorem Strip.positive (h : Strip D l r) {x : ℝ} (hx : x ∈ Icc l r) (y : ℝ) :
    0 < D x y := by
  obtain ⟨_, _, _, hc, h₁, h₂, hl, hr⟩ := h
  apply hc.positive _ _ hx (mem_univ y)
  · intro t _
    exact sub_pos.mpr ((h₁ t).trans_lt (sub_pos.mp (hl.positive t)))
  · intro t _
    exact sub_pos.mpr ((h₂ t).trans_lt (sub_pos.mp (hr.positive t)))

theorem strip_positive (h : Cover (Strip D) l r) {x : ℝ} (hx : x ∈ Icc l r) (y : ℝ) :
    0 < D x y :=
  h.on_interval (Q := fun t => 0 < D t y)
    (fun _ _ hp _ ht => hp.positive ht y) x hx

/-- Separately supplied outer tail estimate extends a finite strip proof. -/
theorem strip_and_tail (h : Cover (Strip D) l r)
    (htail : ∀ x ≥ r, ∀ y, 0 < D x y) : ∀ x ≥ l, ∀ y, 0 < D x y := by
  intro x hx y
  rcases le_total x r with hr|hr
  · exact strip_positive h ⟨hx,hr⟩ y
  · exact htail x hr y

/-- Correct values by the affine combination of 1 and exp(2y) used by the
ratio interpolation test. -/
def correction (α β y : ℝ) : ℝ := α + β * Real.exp (2*y)

theorem correction_mono {α β α' β' : ℝ} (ha : α ≤ α') (hb : β ≤ β') (y : ℝ) :
    correction α β y ≤ correction α' β' y :=
  add_le_add ha (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)

/-- Bound the two coefficients of the penalty separately. -/
theorem penalty_of_coefficients {A B α β : ℝ}
    (hc : ∀ y ∈ Ω, Curvature (fun x => D x y) l r (A+B*Real.exp (2*y)))
    (ha : A * (r-l)^2 / 8 ≤ α) (hb : B * (r-l)^2 / 8 ≤ β) :
    Penalty D Ω l r (correction α β) := by
  intro y hy
  refine ⟨_,hc y hy,?_⟩
  have hh := correction_mono ha hb y
  unfold correction at *
  linarith only [hh]

end Peng.Chord
