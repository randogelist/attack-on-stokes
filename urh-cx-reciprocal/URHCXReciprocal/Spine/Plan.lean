import URHCXSpine.main
import URHCXReciprocal.Spine.Packet

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal
open LanglandsAssembly TheEndOfRH

variable {ι : Type*} {T : Tower} {F : Families T} {R : Registry F}

/-- Arithmetic coverage obligations for this particular realization.
Neither an arbitrary choice of rows nor an arbitrary marking of zeros
instantiates the intended full family. The field and character implications
are the finite-group and twisted order arguments in the accompanying note. -/
structure Plan (R : Registry F) (rows : ι → Test) where
  FinMove : Type
  abelianRef : FinMove → ℕ
  finiteTarget : FinMove → F.FiniteChar
  finiteRow : ∀ i, Covers rows (T.A (abelianRef i)).order
    (F.finiteRow (finiteTarget i)).order
  fieldWitness : ∀ K z, Right z → 0 < (T.zeta K).zeros z →
    (∃ a, 0 < (T.A a).zeros z) ∨
    (∃ i, 0 < (F.finiteRow (finiteTarget i)).zeros z)
  InfMove : Type
  unitaryTarget : InfMove → F.Hecke
  unitaryRow : ∀ i, Covers rows (T.zeta (F.ground (unitaryTarget i))).order
    (F.heckeRow (unitaryTarget i)).order
  unitaryWitness : ∀ j, F.twist j = none → ∀ z, Right z →
    0 < (F.heckeRow j).zeros z →
    ∃ i, 0 < (F.heckeRow (unitaryTarget i)).zeros z
  standardStep : ∀ k,
    Covers rows (F.heckeRow (F.center k)).order (F.standard k).order ∨
    (∀ z, Right z → 0 < (F.standard k).zeros z →
      (∃ j, 0 < (F.heckeRow j).zeros z) ∨
      (∃ l, F.degree l < F.degree k ∧ 0 < (F.standard l).zeros z))
  depth : R.Motive → ℕ
  motiveStep : ∀ m,
    (∃ b, Covers rows (baseOrder F b) (R.motive m)) ∨
    (∃ r : DescentNode (Base F) R.Motive R.Auxiliary,
      r.Earlier depth m ∧
      (∀ z, Right z → 0 ≤ R.cofactor r.auxiliary z) ∧
      r.OrderIdentity (baseOrder F) R.motive R.cofactor m)

variable {rows : ι → Test}

theorem fields_of_finite_moves (P : Plan R rows)
    (step : Transfers rows) (ab : ∀ a, (T.A a).Clear) :
    ∀ K, (T.zeta K).Clear := by
  have move : ∀ i, (F.finiteRow (P.finiteTarget i)).Clear := by
    intro i
    exact clear_of_noZero (F := F.finiteRow (P.finiteTarget i))
      (step _ _ (P.finiteRow i) (ab (P.abelianRef i)).unitOn)
  intro K z hz
  by_contra hn
  rcases P.fieldWitness K z hz (Nat.pos_of_ne_zero hn) with ⟨a, ha⟩ | ⟨i, hi⟩
  · rw [ab a z hz] at ha
    exact (lt_irrefl _ ha)
  · rw [move i z hz] at hi
    exact (lt_irrefl _ hi)

theorem hecke_of_moves (P : Plan R rows)
    (step : Transfers rows) (four : StageFour F) :
    ∀ j, (F.heckeRow j).Clear := by
  intro j
  cases h : F.twist j with
  | none =>
    intro z hz
    by_contra hn
    obtain ⟨i, hi⟩ := P.unitaryWitness j h z hz (Nat.pos_of_ne_zero hn)
    have clear : (F.heckeRow (P.unitaryTarget i)).Clear :=
      clear_of_noZero (F := F.heckeRow (P.unitaryTarget i))
        (step _ _ (P.unitaryRow i) (four.fields (F.ground (P.unitaryTarget i))).unitOn)
    rw [clear z hz] at hi
    exact (lt_irrefl _ hi)
  | some p =>
    obtain ⟨i, t⟩ := p
    intro z hz
    rw [F.shift j i t h z hz]
    apply four.finite i
    simpa [Right, Complex.add_re, Complex.mul_re] using hz

theorem standards_by_rank (P : Plan R rows)
    (step : Transfers rows) (five : ∀ j, (F.heckeRow j).Clear) :
    ∀ k, (F.standard k).Clear := by
  have bounded (n : ℕ) : ∀ k, F.degree k < n → (F.standard k).Clear := by
    induction n with
    | zero =>
      intro k h
      exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro k hk
      rcases P.standardStep k with test | smaller
      · exact clear_of_noZero (F := F.standard k) (step _ _ test (five (F.center k)).unitOn)
      intro z hz
      by_contra hn
      rcases smaller z hz (Nat.pos_of_ne_zero hn) with ⟨j, hj⟩ | ⟨l, hl, hpos⟩
      · rw [five j z hz] at hj
        exact (lt_irrefl _ hj)
      · have ll : F.degree l < n := lt_of_lt_of_le hl (Nat.le_of_lt_succ hk)
        rw [ih l ll z hz] at hpos
        exact (lt_irrefl _ hpos)
  exact fun k => bounded (F.degree k + 1) k (Nat.lt_succ_self _)

theorem mixed_descent (P : Plan R rows)
    (step : Transfers rows) (old : ∀ b, UnitOn (baseOrder F b)) :
    ∀ m, NoZero (R.motive m) := by
  have bounded (n : ℕ) : ∀ m, P.depth m < n → NoZero (R.motive m) := by
    induction n with
    | zero =>
      intro m h
      exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro m hm
      rcases P.motiveStep m with ⟨b, test⟩ | ⟨r, earlier, regular, identity⟩
      · exact step _ _ test (old b)
      · exact r.propagate identity regular (fun i => (old (r.leaf i)).noZero)
          (fun j => ih (r.child j)
            (lt_of_lt_of_le (earlier j) (Nat.le_of_lt_succ hm)))
  exact fun m => bounded (P.depth m + 1) m (Nat.lt_succ_self _)

/-- Euler-node constructor for the non-direct branch of the motive plan.
All equalities here concern the full columns, including bad places. -/
theorem motive_identity_from_columns
    (A : DescentEulerRows (Base F) R.Motive R.Auxiliary)
    (readout : A.Readout (baseOrder F) R.motive R.cofactor)
    {m : R.Motive} (node : DescentNode (Base F) R.Motive R.Auxiliary)
    (matchEuler : node.Matches A m) :
    node.OrderIdentity (baseOrder F) R.motive R.cofactor m := by
  intro z hz
  obtain ⟨ord, hbase, htarget, hextra⟩ := readout z hz
  unfold DescentNode.Matches at matchEuler
  simpa only [map_add, map_nsmul, map_sum, nsmul_eq_mul, hbase, htarget, hextra]
    using congrArg ord matchEuler

/-- Each construction receives the previous zero law as an argument.
The general packet proof supplies step once for all comparisons. -/
theorem components_of_transfer (P : Plan R rows)
    (cx1 : CX_ARITHMETIC_CI_RUN) (step : Transfers rows) :
    ∀ x, NoZero (component R x) := by
  have ab := stage1 T cx1
  have fields := fields_of_finite_moves P step ab
  have four := stage4 F fields
  have five := hecke_of_moves P step four
  have six := standards_by_rank P step five
  have base := base_control F four five six
  have motives := mixed_descent P step base
  intro x
  cases x with
  | inl b => exact (base b).noZero
  | inr m => exact motives m

end URHCXSpine.Reciprocal
end
