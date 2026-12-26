import TheEndOfRH.GL2AdjointMismatch.Spine.Fiber
import TheEndOfRH.GL2AdjointMismatch.Spine.Sieve
import TheEndOfRH.GL2AdjointMismatch.Spine.Tail

/-! The coding in (9) is constructed from prime ideals of the field. -/

set_option autoImplicit false
noncomputable section

namespace GL2Mismatch

open GrandRHGL12.Arithmetic Filter
open scoped Classical Topology

universe u

variable {K : Type u} [Field K] [NumberField K]

abbrev Good (S : Finset (PrimePlace K)) := {v : PrimePlace K // v ∉ S}
abbrev Row (S : Finset (PrimePlace K)) := Good S × ℕ

variable (S : Finset (PrimePlace K))

def power (i : Row S) : ℕ := i.2 + 1
def size (i : Row S) : ℕ := q i.1.val ^ power S i

/-- Among prime ideals, having rational prime norm is equivalent to residue degree one. -/
def Discard (i : Row S) : Prop := ¬ (i.2 = 0 ∧ (q i.1.val).Prime)

theorem power_pos (i : Row S) : 1 ≤ power S i := Nat.succ_pos _

theorem size_pos (i : Row S) : 1 ≤ size S i := by
  have hn : q i.1.val ≠ 0 := fun h => i.1.val.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact Nat.pos_of_ne_zero (pow_ne_zero _ hn)

/-- Two coordinates record p−2 and fr−2. A third, bounded coordinate
retains the place in the fiber over p. -/
theorem discard_summable :
    Summable (fun i : Row S => if Discard S i then 1 / (size S i : ℝ) else 0) := by
  obtain ⟨d, p, f, slot, hp, hf, hq, hs⟩ := place_data K
  let k (i : Row S) := f i.1.val * (i.2 + 1)
  have hk (i : Row S) (hi : Discard S i) : 2 ≤ k i := by
    have h₁ : i.2 + 1 ≤ k i := Nat.le_mul_of_pos_left _ (hf i.1.val)
    have h₂ : f i.1.val ≤ k i := Nat.le_mul_of_pos_right _ (Nat.succ_pos i.2)
    by_contra h
    have hzero : i.2 = 0 := by omega
    have hdeg : f i.1.val = 1 := by
      have hpos := hf i.1.val
      omega
    apply hi
    refine ⟨hzero, ?_⟩
    rw [hq i.1.val, hdeg, pow_one]
    exact hp _
  let code (i : {j : Row S // Discard S j}) : (ℕ × ℕ) × Fin d :=
    ((p i.val.1.val - 2, k i.val - 2), slot i.val.1.val)
  have hinj : Function.Injective code := by
    intro i j h
    have ha : p i.val.1.val - 2 = p j.val.1.val - 2 :=
      congrArg (fun z : (ℕ × ℕ) × Fin d => z.1.1) h
    have hb : k i.val - 2 = k j.val - 2 :=
      congrArg (fun z : (ℕ × ℕ) × Fin d => z.1.2) h
    have hc : slot i.val.1.val = slot j.val.1.val := congrArg Prod.snd h
    have hbase : p i.val.1.val = p j.val.1.val := by
      have hi := (hp i.val.1.val).two_le
      have hj := (hp j.val.1.val).two_le
      omega
    have hv : i.val.1.val = j.val.1.val := hs (Prod.ext hbase hc)
    have he : k i.val = k j.val := by
      have hi := hk _ i.property
      have hj := hk _ j.property
      omega
    dsimp only [k] at he
    rw [hv] at he
    have hr := Nat.eq_of_mul_eq_mul_left (hf j.val.1.val) he
    exact Subtype.ext (Prod.ext (Subtype.ext hv) (Nat.succ.inj hr))
  apply summable_bad_of_coding (size S) (Discard S)
  refine ⟨d, ⟨code, hinj⟩, ?_⟩
  intro i
  change q i.val.1.val ^ (i.val.2 + 1) =
    (p i.val.1.val - 2 + 2) ^ (k i.val - 2 + 2)
  rw [Nat.sub_add_cancel (hp i.val.1.val).two_le,
      Nat.sub_add_cancel (hk i.val i.property), hq i.val.1.val]
  exact (pow_mul _ _ _).symm

abbrev windowWeights := win (size S) (power S)
abbrev dirichletWeights := abel (size S) (power S)

theorem window_discard :
    Tendsto (fun X => ∑' i : Row S, if Discard S i then windowWeights S X i else 0)
      atTop (𝓝 0) :=
  win_tail (size S) (power S) (Discard S) (size_pos S) (power_pos S) (discard_summable S)

theorem dirichlet_discard :
    Tendsto (fun s => ∑' i : Row S, if Discard S i then dirichletWeights S s i else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 0) :=
  abel_tail (size S) (power S) (Discard S) (size_pos S) (power_pos S) (discard_summable S)

end GL2Mismatch
end
