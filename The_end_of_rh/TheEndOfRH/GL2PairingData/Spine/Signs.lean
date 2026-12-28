import TheEndOfRH.GL2AdjointMismatchImprovement.Native

/-!
Quadratic signs are evaluated at every prime power. Expanding one coordinate
at a time preserves the Gram matrix on any prescribed pattern, provided all
nonempty twists have mean zero. The empty family is included.
-/
set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement Filter
open scoped Topology Classical

variable {V : Type*} {d : ℕ}

abbrev Pattern (d : ℕ) := Fin d → Bool

def bit (b : Bool) : ℝ := if b then -1 else 1

theorem bit_sign (b : Bool) : bit b = 1 ∨ bit b = -1 := by
  cases b <;> norm_num [bit]

theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> norm_num [bit]

structure Signs (V : Type*) (d : ℕ) where
  atPrime : V → Pattern d

namespace Signs
variable (S : Signs V d)

def atRow (i : V × ℕ) (j : Fin d) : ℝ := bit (S.atPrime i.1 j) ^ (i.2 + 1)

def twist (c : Finset (Fin d)) (i : V × ℕ) : ℝ := ∏ j ∈ c, S.atRow i j

def matchesAt (p : Pattern d) (i : V × ℕ) : Prop := ∀ j, S.atRow i j = bit (p j)

def mask (p : Pattern d) (i : V × ℕ) : ℝ := if S.matchesAt p i then 1 else 0

theorem mask_unit (p : Pattern d) : InUnit (S.mask p) := by
  intro i
  by_cases h : S.matchesAt p i <;> simp [mask, h]

theorem matches_first (p : Pattern d) (v : V) :
    S.matchesAt p (v, 0) ↔ S.atPrime v = p := by
  simp only [matchesAt, atRow, Nat.zero_add, pow_one]
  constructor
  · intro h
    exact funext fun j => bit_injective (h j)
  · intro h j
    rw [h]

private theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with h | h <;> rcases hb with k | k <;> rw [h, k] <;> norm_num

theorem atRow_sign (i : V × ℕ) (j : Fin d) : S.atRow i j = 1 ∨ S.atRow i j = -1 := by
  have h (n : ℕ) : bit (S.atPrime i.1 j) ^ n = 1 ∨ bit (S.atPrime i.1 j) ^ n = -1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact sign_mul ih (bit_sign _)
  exact h (i.2 + 1)

theorem twist_sign (c : Finset (Fin d)) (i : V × ℕ) :
    S.twist c i = 1 ∨ S.twist c i = -1 := by
  unfold twist
  induction c using Finset.induction_on with
  | empty => simp
  | @insert j c hj ih =>
    rw [Finset.prod_insert hj]
    exact sign_mul (S.atRow_sign i j) ih

theorem prod_mask (p : Pattern d) (i : V × ℕ) :
    (∏ j : Fin d, (1 + bit (p j) * S.atRow i j)) = (2 : ℝ)^d * S.mask p i := by
  by_cases h : S.matchesAt p i
  · rw [mask, if_pos h, mul_one]
    calc
      _ = ∏ _j : Fin d, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [h j]
        rcases bit_sign (p j) with he | he <;> rw [he] <;> norm_num
      _ = _ := by simp
  · rw [mask, if_neg h, mul_zero]
    unfold matchesAt at h
    obtain ⟨j, hj⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rcases S.atRow_sign i j with ha | ha
    · rcases bit_sign (p j) with hb | hb
      · exact (hj (ha.trans hb.symm)).elim
      · norm_num [ha, hb]
    · rcases bit_sign (p j) with hb | hb
      · norm_num [ha, hb]
      · exact (hj (ha.trans hb.symm)).elim

def restrictMean (p : Pattern d) (M : ℝ → (V × ℕ → ℝ) →ₗ[ℝ] ℝ) (X : ℝ) :
    (V × ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (2 : ℝ)^d * M X (fun i => S.mask p i * f i)
  map_add' f g := by
    change (2 : ℝ)^d * M X (fun i => S.mask p i * (f + g) i) =
      (2 : ℝ)^d * M X (fun i => S.mask p i * f i) +
      (2 : ℝ)^d * M X (fun i => S.mask p i * g i)
    have e : (fun i => S.mask p i * (f + g) i) =
        (fun i => S.mask p i * f i) + (fun i => S.mask p i * g i) := by
      funext i
      exact mul_add _ _ _
    rw [e, map_add, mul_add]
  map_smul' c f := by
    change (2 : ℝ)^d * M X (fun i => S.mask p i * (c • f) i) =
      c * ((2 : ℝ)^d * M X (fun i => S.mask p i * f i))
    have e : (fun i => S.mask p i * (c • f) i) =
        c • (fun i => S.mask p i * f i) := by
      funext i
      exact mul_left_comm _ _ _
    rw [e, map_smul]
    change (2 : ℝ)^d * (c * M X (fun i => S.mask p i * f i)) =
      c * ((2 : ℝ)^d * M X (fun i => S.mask p i * f i))
    exact mul_left_comm _ _ _

variable {M : ℝ → (V × ℕ → ℝ) →ₗ[ℝ] ℝ}

theorem positive (p : Pattern d) (h : PositiveMean M) : PositiveMean (S.restrictMean p M) := by
  filter_upwards [h] with X hX
  intro f g hfg
  change (2 : ℝ)^d * M X (fun i => S.mask p i * f i) ≤
    (2 : ℝ)^d * M X (fun i => S.mask p i * g i)
  apply mul_le_mul_of_nonneg_left _ (show (0 : ℝ) ≤ 2^d by positivity)
  exact hX _ _ fun i => mul_le_mul_of_nonneg_left (hfg i) (S.mask_unit p i).1

/-- The induction hypothesis is used on both the original row and the row
twisted by the newly inserted coordinate. -/
private theorem moment_prod (p : Pattern d) (c : Finset (Fin d))
    (g : V × ℕ → ℝ) (m : ℝ) (hg : Moment M g m)
    (hz : ∀ t : Finset (Fin d), t ⊆ c → t.Nonempty →
      Moment M (fun a => S.twist t a * g a) 0) :
    Moment M (fun a => (∏ j ∈ c, (1 + bit (p j) * S.atRow a j)) * g a) m := by
  induction c using Finset.induction_on generalizing g m with
  | empty => simpa only [Finset.prod_empty, one_mul] using hg
  | @insert j c hj ih =>
    have hkeep := ih g m hg (by
      intro t ht ht0
      apply hz t _ ht0
      intro k hk
      exact Finset.mem_insert.mpr (Or.inr (ht hk)))
    have hsingle : Moment M (fun a => S.atRow a j * g a) 0 := by
      have hsub : ({j} : Finset (Fin d)) ⊆ insert j c := by simp
      simpa only [twist, Finset.prod_singleton] using
        hz {j} hsub (Finset.singleton_nonempty j)
    have htake := ih (fun a => S.atRow a j * g a) 0 hsingle (by
      intro t ht _
      have hn : j ∉ t := fun h => hj (ht h)
      have hsub : insert j t ⊆ insert j c := by
        intro k hk
        rcases Finset.mem_insert.mp hk with he | he
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert.mpr (Or.inr (ht he))
      apply (hz (insert j t) hsub ⟨j, Finset.mem_insert_self _ _⟩).changeRow
      · intro a
        simp only [twist, Finset.prod_insert hn]
        ring
      · rfl)
    apply (hkeep.add (htake.scale (bit (p j)))).changeRow
    · intro a
      rw [Finset.prod_insert hj]
      ring
    · ring

theorem moment (p : Pattern d) {g : V × ℕ → ℝ} {m : ℝ} (hg : Moment M g m)
    (hz : ∀ c : Finset (Fin d), c.Nonempty → Moment M (fun a => S.twist c a * g a) 0) :
    Moment (S.restrictMean p M) g m := by
  have h := S.moment_prod p Finset.univ g m hg (fun c _ hc => hz c hc)
  have he (X : ℝ) : S.restrictMean p M X g =
      M X (fun a => (∏ j : Fin d, (1 + bit (p j) * S.atRow a j)) * g a) := by
    change (2 : ℝ)^d * M X (fun i => S.mask p i * g i) = _
    calc
      _ = M X ((2 : ℝ)^d • (fun i => S.mask p i * g i)) := by
        rw [map_smul, smul_eq_mul]
      _ = _ := by
        apply congrArg (M X)
        funext i
        rw [Pi.smul_apply, smul_eq_mul, S.prod_mask, mul_assoc]
  unfold Moment
  simp_rw [he]
  exact h

theorem gram (p : Pattern d) {x y : V × ℕ → ℝ} {s : Prop} (G : GramAt M x y s)
    (hz : ∀ c : Finset (Fin d), c.Nonempty → ∀ i j,
      Moment M (fun a => S.twist c a * (row x y i a * row x y j a)) 0) :
    GramAt (S.restrictMean p M) x y s := by
  intro i j
  exact S.moment p (G.entry i j) (fun c hc => hz c hc i j)

end Signs
end GL2PairingData
end
