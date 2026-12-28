import SO3Transfer.Spine.Correspondence

/-! The finite variable lives in SO₃ over the finite adele ring of ℚ.
A diagonal point has the same rational entries at infinity and at the finite
places. No enumeration of the double cosets is part of the data. -/
namespace SO3Transfer
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

abbrev FiniteRing := IsDedekindDomain.FiniteAdeleRing ℤ ℚ
abbrev Away := Matrix.specialOrthogonalGroup Axis FiniteRing
abbrev Family := Away → C(Rot, ℂ)

structure DiagonalPoint where
  realPart : RationalRotation
  finitePart : Away
  compatible : ∀ i j, finitePart.val i j = algebraMap ℚ FiniteRing (realPart.q i j)

def diagonalOne : DiagonalPoint where
  realPart := {
    g := 1
    q := fun i j => if i = j then 1 else 0
    rational := by
      intro i j
      change (((1 : Matrix Axis Axis ℝ) i j : ℝ) : ℂ) = _
      by_cases h : i = j <;> simp [Matrix.one_apply, h] }
  finitePart := 1
  compatible := by
    intro i j
    change (1 : Matrix Axis Axis FiniteRing) i j =
      algebraMap ℚ FiniteRing (if i = j then 1 else 0)
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

def Invariant (F : Family) : Prop :=
  ∀ (γ : DiagonalPoint) (x : Away) (R : Rot),
    F (γ.finitePart * x) (γ.realPart.g * R) = F x R

/-- A compact set of representatives for the entire rational quotient. -/
def CompactQuotient : Prop :=
  ∃ C : Set Away, IsCompact C ∧
    ∀ x : Away, ∃ (γ : DiagonalPoint) (y : Away), y ∈ C ∧ x = γ.finitePart * y

/-- Only the values of this family need compact representatives modulo
the diagonal action. This weaker property also holds for every constant. -/
def CompactValues (F : Family) : Prop :=
  ∃ C : Set Away, IsCompact C ∧
    ∀ x : Away, ∃ (γ : DiagonalPoint) (y : Away), y ∈ C ∧ F x = F (γ.finitePart * y)

theorem CompactQuotient.values (h : CompactQuotient) (F : Family) : CompactValues F := by
  obtain ⟨C, hc, hr⟩ := h
  refine ⟨C, hc, ?_⟩
  intro x
  obtain ⟨γ, y, hy, hx⟩ := hr x
  exact ⟨γ, y, hy, congrArg F hx⟩

/-- The arithmetic class-one input can use the integral subgroup for U. -/
theorem compactQuotient_of_class_one (U : Subgroup Away)
    (hc : IsCompact (U : Set Away))
    (h : ∀ x : Away, ∃ γ : DiagonalPoint, γ.finitePart⁻¹ * x ∈ U) :
    CompactQuotient := by
  refine ⟨U, hc, ?_⟩
  intro x
  obtain ⟨γ, hγ⟩ := h x
  exact ⟨γ, γ.finitePart⁻¹ * x, hγ, (mul_inv_cancel_left _ _).symm⟩

/-- A right level subgroup gives local constancy in the finite variable. -/
theorem locallyConstant_of_level (F : Family) (K : Subgroup Away)
    (ho : IsOpen (K : Set Away)) (hk : ∀ x : Away, ∀ k ∈ K, F (x * k) = F x) :
    IsLocallyConstant F := by
  apply (IsLocallyConstant.iff_exists_open F).2
  intro x
  have hc : Continuous (fun y : Away => x⁻¹ * y) := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
    have ht : Continuous (fun y : Away => (y.val : Matrix Axis Axis FiniteRing)) :=
      continuous_subtype_val
    exact (continuous_const (y := (x⁻¹).val)).mul ht
  refine ⟨(fun y : Away => x⁻¹ * y) ⁻¹' (K : Set Away), ho.preimage hc, ?_, ?_⟩
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · intro y hy
    simpa only [mul_inv_cancel_left] using hk x (x⁻¹ * y) hy

/-- The p+1 right translates are allowed to be arbitrary adelic group elements.
This covers genuine Hecke sums once their geometric formulas are supplied. -/
def RightSum (F : Family) (p : ℕ) (l : ℂ) : Prop :=
  ∃ t : Fin (p+1) → Away, ∀ x : Away, ∑ k, F (x * t k) = l • F x

/-- Reduce the infinite finite-adele variable to a single finite range.
Only the values on the compact representative set need be retained. -/
theorem finite_charts (F : Family) (hi : Invariant F)
    (hl : IsLocallyConstant F) (hv : CompactValues F) :
    ∃ S : Set C(Rot, ℂ), S.Finite ∧ S ⊆ Set.range F ∧
      ∀ x : Away, ∃ (j : S) (u : RationalRotation), F x = shift u.g⁻¹ j.val := by
  obtain ⟨B, hc, h⟩ := hv
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hc
  let f : B → C(Rot, ℂ) := fun y => F y.val
  have hf : IsLocallyConstant f :=
    hl.comp_continuous (continuous_subtype_val : Continuous (fun y : B => y.val))
  refine ⟨Set.range f, hf.range_finite, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · intro x
    obtain ⟨γ, y, hy, hx⟩ := h x
    refine ⟨⟨F y, ⟨⟨y, hy⟩, rfl⟩⟩, γ.realPart, ?_⟩
    rw [hx]
    apply ContinuousMap.ext
    intro R
    simpa only [shift_apply, mul_inv_cancel_left] using hi γ y (γ.realPart.g⁻¹ * R)

theorem charts_preserve_sum (F : Family) {S : Set C(Rot, ℂ)}
    (hs : S ⊆ Set.range F)
    (hr : ∀ x : Away, ∃ (j : S) (u : RationalRotation), F x = shift u.g⁻¹ j.val)
    {p : ℕ} {l : ℂ} (ht : RightSum F p l) :
    RotationSum (fun j : S => j.val) p l := by
  obtain ⟨t, h⟩ := ht
  intro i
  obtain ⟨x, hx⟩ := hs i.property
  choose dest u hu using fun k => hr (x * t k)
  refine ⟨dest, u, ?_⟩
  change (∑ k, shift (u k).g⁻¹ (dest k).val) = l • i.val
  rw [← hx, ← h x]
  exact Finset.sum_congr rfl fun k _ => (hu k).symm

theorem finite_central_translates (F : Family) (hi : Invariant F)
    (hl : IsLocallyConstant F) (hv : CompactValues F)
    (hn : ∃ x R, F x R ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ s : SL(2, ℂ), (s = 1 ∨ s = -1) ∧
      RightSum F p (satakeValue p s)}.Finite := by
  classical
  obtain ⟨S, hfin, hs, hr⟩ := finite_charts F hi hl hv
  letI : Fintype S := hfin.fintype
  obtain ⟨x, R, hx⟩ := hn
  obtain ⟨j, u, he⟩ := hr x
  rw [he, shift_apply] at hx
  have nz : ∃ i : S, ∃ y : Rot, i.val y ≠ 0 := ⟨j, u.g⁻¹ * R, hx⟩
  apply (finite_central_sums (fun i : S => i.val) nz).subset
  rintro p ⟨hp, s, hcent, ht⟩
  exact ⟨hp, s, hcent, charts_preserve_sum F hs hr ht⟩

end
end SO3Transfer
