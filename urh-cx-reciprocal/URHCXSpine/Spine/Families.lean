import URHCXSpine.Spine.Tower

/-!
Stages 4–6. The actual field and character lists are inputs.
A finite-order character occurs in an abelian class-field product.
The general tests are required only on the remaining unitary characters.
-/

set_option autoImplicit false
noncomputable section
namespace URHCXSpine

structure Families (T : Tower) where
  FiniteChar : Type
  finiteRow : FiniteChar → Row
  classField : FiniteChar → T.Field
  classBound : ∀ i (z : ℂ), 0 < z.re → z.re < 1 →
    (finiteRow i).zeros z ≤ (T.zeta (classField i)).zeros z
  Artin : Type
  artinOrd : Artin → ℂ → ℤ
  count : Artin → ℕ
  charAt : ∀ a, Fin (count a) → FiniteChar
  weight : ∀ a, Fin (count a) → ℤ
  brauer : ∀ a z, Right z →
    artinOrd a z = ∑ i, weight a i * (finiteRow (charAt a i)).order z
  Hecke : Type
  ground : Hecke → T.Field
  heckeRow : Hecke → Row
  twist : Hecke → Option (FiniteChar × ℝ)
  shift : ∀ j i t, twist j = some (i,t) → ∀ z, Right z →
    (heckeRow j).zeros z = (finiteRow i).zeros (z + (t : ℂ) * Complex.I)
  Higher : Type
  degree : Higher → ℕ
  rank_ge : ∀ k, 2 ≤ degree k
  standard : Higher → Row
  center : Higher → Hecke

variable {T : Tower}

structure Families.Analysis (F : Families T) : Prop where
  hecke : ∀ j, F.twist j = none → PairData (T.zeta (F.ground j)) (F.heckeRow j)
  cusp : ∀ k, PairData (F.heckeRow (F.center k)) (F.standard k)

def CX_3 (F : Families T) : Prop :=
  ∀ j, F.twist j = none → SignedBound (diff (T.zeta (F.ground j)) (F.heckeRow j))

def CX_4 (F : Families T) : Prop :=
  ∀ k, SignedBound (diff (F.heckeRow (F.center k)) (F.standard k))

/-- Keep the field result for the remaining characters. -/
structure StageFour (F : Families T) : Prop where
  fields : ∀ K, (T.zeta K).Clear
  finite : ∀ i, (F.finiteRow i).Clear
  artin : ∀ a, UnitOn (F.artinOrd a)

theorem stage4 (F : Families T) (old : ∀ K, (T.zeta K).Clear) : StageFour F := by
  have fin : ∀ i, (F.finiteRow i).Clear := by
    intro i z hz
    have lo : 0 < z.re := lt_trans (by norm_num : (0 : ℝ) < 1/2) hz.1
    have h := F.classBound i z lo hz.2
    rw [old (F.classField i) z hz] at h
    exact Nat.eq_zero_of_le_zero h
  refine ⟨old, fin, ?_⟩
  intro a z hz
  rw [F.brauer a z hz]
  apply Finset.sum_eq_zero
  intro i _
  rw [(fin (F.charAt a i)).unitOn z hz, mul_zero]

theorem stage5 (F : Families T) (a : F.Analysis) (old : StageFour F) (cx : CX_3 F) :
    ∀ j, (F.heckeRow j).Clear := by
  intro j
  cases h : F.twist j with
  | none => exact transfer (old.fields _) (a.hecke j h) (cx j h)
  | some p =>
    obtain ⟨i, t⟩ := p
    intro z hz
    rw [F.shift j i t h z hz]
    apply old.finite i
    simpa [Right, Complex.add_re, Complex.mul_re] using hz

theorem stage6 (F : Families T) (a : F.Analysis)
    (old : ∀ j, (F.heckeRow j).Clear) (cx : CX_4 F) :
    ∀ k, (F.standard k).Clear :=
  fun k => transfer (old (F.center k)) (a.cusp k) (cx k)

/-- All base cases of the descent. Dirichlet characters are realized as
finite-order degree-one characters over Q. -/
inductive Base (F : Families T)
  | fieldZeta : T.Field → Base F
  | finiteChar : F.FiniteChar → Base F
  | artin : F.Artin → Base F
  | hecke : F.Hecke → Base F
  | cusp : F.Higher → Base F

def baseOrder (F : Families T) : Base F → ℂ → ℤ
  | .fieldZeta K => (T.zeta K).order
  | .finiteChar i => (F.finiteRow i).order
  | .artin a => F.artinOrd a
  | .hecke j => (F.heckeRow j).order
  | .cusp k => (F.standard k).order

theorem base_control (F : Families T) (four : StageFour F)
    (five : ∀ j, (F.heckeRow j).Clear) (six : ∀ k, (F.standard k).Clear) :
    ∀ i, UnitOn (baseOrder F i) := by
  intro i
  cases i with
  | fieldZeta K => exact (four.fields K).unitOn
  | finiteChar i => exact (four.finite i).unitOn
  | artin a => exact four.artin a
  | hecke j => exact (five j).unitOn
  | cusp k => exact (six k).unitOn

/-- A reusable intermediate endpoint independent of the motivic input. -/
theorem through_standards (T : Tower) (F : Families T)
    (ta : T.Analysis) (fa : F.Analysis)
    (cx1 : CX_ARITHMETIC_CI_RUN) (cx2 : CX_2 T.data) (cx3 : CX_3 F) (cx4 : CX_4 F) :
    ∀ i, UnitOn (baseOrder F i) := by
  obtain ⟨cubic, tail⟩ := T.split_CX_2.mp cx2
  have ab := stage1 T cx1
  have first := stage2 T (ta.pair 0) (ta.remainder 0) ab cubic
  have fields := stage3 T ta ab first tail
  have finiteAndArtin := stage4 F fields
  have hecke := stage5 F fa finiteAndArtin cx3
  have standards := stage6 F fa hecke cx4
  exact base_control F finiteAndArtin hecke standards

end URHCXSpine
end
