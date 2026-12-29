import ArithmeticExpNormal.Spine.Binary
import ArithmeticExpNormal.Spine.Series
import ArithmeticExpNormal.Spine.Spectral

/-! Terminating dyadic floor search. The runtime search tests rational
endpoints for equality of floors and has no real-valued oracle. -/
namespace ArithmeticExpNormal.Search
open Filter Topology
set_option autoImplicit false

abbrev Boxes := ℕ → ℚ × ℚ

def floorAt (n : ℕ) (q : ℚ) : ℤ := ⌊(2 : ℚ)^n * q⌋

theorem floorAt_real (n : ℕ) (q : ℚ) :
    floorAt n q = ⌊(2 : ℝ)^n * (q : ℝ)⌋ := by
  unfold floorAt
  rw [← Rat.floor_cast (α := ℝ)]
  congr 1
  push_cast <;> rfl

def Contains (J : Boxes) (x : ℝ) : Prop :=
  ∀ t, ((J t).1 : ℝ) ≤ x ∧ x ≤ ((J t).2 : ℝ)

def Stops (J : Boxes) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, floorAt n (J (n+t)).1 = floorAt n (J (n+t)).2

/-- Proof of termination is erased. Nat.find searches a decidable
integer equality. At prefix length n the first box is J n. -/
def read (J : Boxes) (h : Stops J) (n : ℕ) : ℤ :=
  floorAt n (J (n + Nat.find (h n))).1

theorem read_spec {J : Boxes} {x : ℝ} (hc : Contains J x) (h : Stops J) (n : ℕ) :
    read J h n = ⌊(2 : ℝ)^n * x⌋ := by
  let t := n + Nat.find (h n)
  have he : floorAt n (J t).1 = floorAt n (J t).2 := Nat.find_spec (h n)
  change floorAt n (J t).1 = _
  apply le_antisymm
  · rw [floorAt_real]
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (hc t).1 (by positivity))
  · rw [he, floorAt_real]
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (hc t).2 (by positivity))

theorem stops_irrational {J : Boxes} {x : ℝ} (hx : Irrational x)
    (hl : Tendsto (fun t => ((J t).1 : ℝ)) atTop (𝓝 x))
    (hr : Tendsto (fun t => ((J t).2 : ℝ)) atTop (𝓝 x)) : Stops J := by
  intro n
  let y := (2 : ℝ)^n * x
  have hy : Irrational y := by
    have hu := hx.natCast_mul (m := (2 : ℕ)^n) (by positivity)
    simpa [y] using hu
  have hlower : (⌊y⌋ : ℝ) < y :=
    lt_of_le_of_ne (Int.floor_le _) (hy.ne_int _).symm
  have hupper : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have go : ∀ f : ℕ → ℚ, Tendsto (fun t => (f t : ℝ)) atTop (𝓝 x) →
      ∀ᶠ t in atTop, floorAt n (f t) = ⌊y⌋ := by
    intro f hf
    have hh : Tendsto (fun t => (2 : ℝ)^n * (f t : ℝ)) atTop (𝓝 y) :=
      tendsto_const_nhds.mul hf
    filter_upwards [(tendsto_order.mp hh).1 _ hlower, (tendsto_order.mp hh).2 _ hupper]
      with t ht hu
    rw [floorAt_real]
    exact Int.floor_eq_iff.mpr ⟨ht.le,hu⟩
  obtain ⟨t,ht,h₁,h₂⟩ := ((eventually_ge_atTop n).and
    ((go (fun t => (J t).1) hl).and (go (fun t => (J t).2) hr))).exists
  refine ⟨t-n, ?_⟩
  rw [Nat.add_sub_of_le ht]
  exact h₁.trans h₂.symm

def boxes (test : Option ℚ) (a : ℕ → ℚ) : Boxes := fun t =>
  match test with
  | some q => (q,q)
  | none => (a (t+3) - (1/2 : ℚ)^(t+3), a (t+3) + (1/2 : ℚ)^(t+3))

def Contract (test : Option ℚ) (x : ℝ) : Prop :=
  match test with
  | some q => x = (q : ℝ)
  | none => Irrational x

theorem ready {test : Option ℚ} {a : ℕ → ℚ} {x : ℝ}
    (hc : Contract test x) (ha : ∀ t : ℕ, |(a t : ℝ) - x| ≤ (1/2 : ℝ)^t) :
    Contains (boxes test a) x ∧ Stops (boxes test a) := by
  cases test with
  | some q =>
    change x = (q : ℝ) at hc
    subst x
    exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨0, rfl⟩⟩
  | none =>
    have h₀ : Tendsto (fun t : ℕ => (1/2 : ℝ)^(t+3)) atTop (𝓝 0) := by
      have ht : Tendsto (fun t : ℕ => (1/2 : ℝ)^t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [pow_add, zero_mul] using ht.mul_const ((1/2 : ℝ)^3)
    have hlim : Tendsto (fun t : ℕ => (a (t+3) : ℝ)) atTop (𝓝 x) := by
      have hcst : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (show Tendsto (fun t : ℕ => x - (1/2 : ℝ)^(t+3)) atTop (𝓝 x) from
          by simpa using hcst.sub h₀)
        (show Tendsto (fun t : ℕ => x + (1/2 : ℝ)^(t+3)) atTop (𝓝 x) from
          by simpa using hcst.add h₀) ?_ ?_
      · intro t
        linarith [(abs_le.mp (ha (t+3))).1]
      · intro t
        linarith [(abs_le.mp (ha (t+3))).2]
    constructor
    · intro t
      simp only [boxes]
      push_cast
      obtain ⟨hl,hr⟩ := abs_le.mp (ha (t+3))
      constructor <;> linarith
    · apply stops_irrational (show Irrational x from hc)
      · simpa [boxes] using hlim.sub h₀
      · simpa [boxes] using hlim.add h₀

variable {d : ℕ}

def matrixBoxes (A : Series.ZMat d) (b : ℕ) (i j : Fin d) : Boxes :=
  boxes (Spectral.test A b i j) (Series.approx A b i j)

theorem BX08 (A : Series.ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b)
    (hs : Spectral.Input A b i j (Series.target A b i j)) :
    Contains (matrixBoxes A b i j) (Series.target A b i j) ∧
    Stops (matrixBoxes A b i j) := by
  unfold matrixBoxes
  refine ready ?_ (Series.error A b i j hb)
  have h := Spectral.BX07 A b i j (Series.target A b i j) hb hs
  unfold Contract
  cases ht : Spectral.test A b i j <;> rw [ht] at h <;> exact h

end ArithmeticExpNormal.Search
