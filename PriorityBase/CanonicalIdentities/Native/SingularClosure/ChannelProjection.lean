namespace SingularClosure.ChannelProjection

universe u v w z

variable {ι : Type u} [DecidableEq ι] {V : Type v} {W : Type w} {Z : Type z}

/-- Keep a component precisely at its assigned label. -/
def select [Zero V] (label target : ι) (x : V) : V :=
  if label = target then x else 0

theorem idempotent [Zero V] (label target : ι) (x : V) :
    select label target (select label target x) = select label target x := by
  by_cases h : label = target <;> simp [select, h]

theorem disjoint [Zero V] (label : ι) {a b : ι} (h : a ≠ b) (x : V) :
    select label a (select label b x) = 0 := by
  by_cases ha : label = a
  · subst label
    simp [select, h]
  · simp [select, ha]

theorem map [Zero V] [Zero W] (f : V → W) (zero : f 0 = 0)
    (label target : ι) (x : V) : select label target (f x) = f (select label target x) := by
  by_cases h : label = target <;> simp [select, h, zero]

theorem map₂ [Zero V] [Zero W] [Zero Z] (f : V → W → Z) (zero : f 0 0 = 0)
    (label target : ι) (x : V) (y : W) :
    select label target (f x y) = f (select label target x) (select label target y) := by
  by_cases h : label = target <;> simp [select, h, zero]

theorem pairing [Zero V] [Zero W] [Zero Z] (f : V → W → Z)
    (left : ∀ y, f 0 y = 0) (right : ∀ x, f x 0 = 0)
    (label target : ι) (x : V) (y : W) :
    f (select label target x) y = f x (select label target y) := by
  by_cases h : label = target <;> simp [select, h, left, right]

/-- Summing the projections over distinct labels recovers the value exactly
when its label occurs. The statement also covers an empty label list. -/
theorem sum_select [Lean.Grind.AddCommMonoid V] (label : ι) (x : V)
    (labels : List ι) (distinct : labels.Nodup) :
    (labels.map (fun target => select label target x)).sum = if label ∈ labels then x else 0 := by
  induction labels with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons, ih tail]
    by_cases h : label = a
    · subst a
      simp [select, fresh, Lean.Grind.AddCommMonoid.add_zero]
    · simp [select, h, Lean.Grind.AddCommMonoid.zero_add]

end SingularClosure.ChannelProjection
