import TheEndOfRH.GL2AdjointMismatchImprovement.Native

/-!
BX02–03. The analytic input concerns individual Rankin–Selberg factors.
Their coefficients are fixed by the place data. The real expansion,
cutoff, and series for the sum of two distinct rows are derived here.
-/

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter

variable {V : Type*}

/-- The coefficient numbered n belongs to the integer n+1. -/
def powerIndex (R : Places V) (i : V × ℕ) : ℕ := R.q i.1 ^ (i.2 + 1) - 1

theorem powerIndex_succ (R : Places V) (i : V × ℕ) :
    powerIndex R i + 1 = R.q i.1 ^ (i.2 + 1) := by
  have hp : 0 < R.q i.1 := by have := R.two i.1; omega
  exact Nat.sub_add_cancel (pow_pos hp (i.2 + 1))

theorem mem_cut_iff (R : Places V) (i : V × ℕ) (X : ℝ) (hX : 0 ≤ X) :
    i ∈ R.cut X ↔ powerIndex R i < ⌊X⌋₊ := by
  rw [R.mem]
  change _ ↔ powerIndex R i + 1 ≤ ⌊X⌋₊
  rw [powerIndex_succ, Nat.le_floor_iff hX, Nat.cast_pow]

/-- Every place with the specified prime power contributes separately. -/
def powerFiber (R : Places V) (n : ℕ) : Finset (V × ℕ) :=
  (R.cut ((n : ℝ) + 1)).filter (fun i => powerIndex R i = n)

theorem mem_powerFiber (R : Places V) (i : V × ℕ) (n : ℕ) :
    i ∈ powerFiber R n ↔ powerIndex R i = n := by
  rw [powerFiber, Finset.mem_filter, R.mem]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply le_of_eq
  rw [← Nat.cast_pow, ← powerIndex_succ, h, Nat.cast_add, Nat.cast_one]

def grouped (R : Places V) (f g : V × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ powerFiber R n, R.weight i * (f i * g i)

theorem grouped_zero (R : Places V) (f g : V × ℕ → ℝ) : grouped R f g 0 = 0 := by
  have he : powerFiber R 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h := powerIndex_succ R i
    rw [(mem_powerFiber R i 0).mp hi, pow_succ] at h
    have hq := R.two i.1
    have hp : 1 ≤ R.q i.1 ^ i.2 := pow_pos (show 0 < R.q i.1 by omega) _
    have hl : R.q i.1 ≤ R.q i.1 ^ i.2 * R.q i.1 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (R.q i.1) hp
    omega
  simp [grouped, he]

private theorem sum_powerFiber (R : Places V) (a : V × ℕ → ℂ) (n : ℕ) :
    (∑' i : powerIndex R ⁻¹' ({n} : Set ℕ), a i) = ∑ i ∈ powerFiber R n, a i := by
  have h : powerIndex R ⁻¹' ({n} : Set ℕ) = (powerFiber R n : Set (V × ℕ)) := by
    ext i
    exact (mem_powerFiber R i n).symm
  exact (tsum_congr_set_coe a h).trans (Finset.tsum_subtype' _ a)

/-- Group an absolutely convergent local expansion, including repeated norms. -/
theorem expansion_of_places {R : Places V} {f g : V × ℕ → ℝ} {H : ℂ → ℂ}
    (h : ∀ s : ℂ, 1 < s.re →
      HasSum (fun i : V × ℕ => ((R.weight i * (f i * g i) : ℝ) : ℂ) *
        Complex.exp (-s * (Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1)) : ℂ))) (H s)) :
    Expansion (grouped R f g) H := by
  intro s hs
  refine ((h s hs).tsum_fiberwise (powerIndex R)).congr_fun ?_
  intro n
  rw [sum_powerFiber R (fun i => ((R.weight i * (f i * g i) : ℝ) : ℂ) *
    Complex.exp (-s * (Real.log ((R.q i.1 : ℝ) ^ (i.2 + 1)) : ℂ))) n,
    grouped, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have e : (R.q i.1 : ℝ) ^ (i.2 + 1) = (n : ℝ) + 1 := by
    rw [← Nat.cast_pow, ← powerIndex_succ, (mem_powerFiber R i n).mp hi,
      Nat.cast_add, Nat.cast_one]
  rw [e]

theorem grouped_cutoff (R : Places V) (f g : V × ℕ → ℝ) (X : ℝ) (hX : 0 ≤ X) :
    partialMean (grouped R f g) X = R.mean X (fun i => f i * g i) := by
  have hmap : ∀ i ∈ R.cut X, powerIndex R i ∈ Finset.range ⌊X⌋₊ :=
    fun i hi => Finset.mem_range.mpr ((mem_cut_iff R i X hX).mp hi)
  have hfib (n : ℕ) (hn : n ∈ Finset.range ⌊X⌋₊) :
      powerFiber R n = (R.cut X).filter (fun i => powerIndex R i = n) := by
    ext i
    rw [mem_powerFiber, Finset.mem_filter, mem_cut_iff R i X hX]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    rw [h]
    exact Finset.mem_range.mp hn
  change (∑ n ∈ Finset.range ⌊X⌋₊, grouped R f g n) / X =
    (∑ i ∈ R.cut X, R.weight i * (f i * g i)) / X
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun i => R.weight i * (f i * g i))]
  apply congrArg (fun y : ℝ => y / X)
  apply Finset.sum_congr rfl
  intro n hn
  rw [grouped, hfib n hn]

private theorem real_term (a t u : ℝ) (n : ℕ) :
    ((a : ℂ) * Complex.exp (-(edge t + (u : ℂ)) *
      (Real.log ((n : ℝ) + 1) : ℂ))).re =
      a / ((n : ℝ) + 1) ^ (1 + u) * Real.cos (t * Real.log ((n : ℝ) + 1)) := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hre : (-(edge t + (u : ℂ)) * (Real.log ((n : ℝ) + 1) : ℂ)).re =
      -(Real.log ((n : ℝ) + 1) * (1 + u)) := by simp [edge] <;> ring
  have him : (-(edge t + (u : ℂ)) * (Real.log ((n : ℝ) + 1) : ℂ)).im =
      -(t * Real.log ((n : ℝ) + 1)) := by simp [edge] <;> ring
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_re, hre, him, Real.cos_neg, Real.exp_neg, Real.rpow_def_of_pos hp]
  ring

theorem cosine_of_expansion {c : ℕ → ℝ} {H : ℂ → ℂ} (h : Expansion c H)
    (u : ℝ) (hu : 0 < u) (t : ℝ) :
    HasSum (fun n : ℕ => c n / ((n : ℝ) + 1) ^ (1 + u) *
      Real.cos (t * Real.log ((n : ℝ) + 1))) (H (edge t + (u : ℂ))).re := by
  have hs : 1 < (edge t + (u : ℂ)).re := by simpa [edge] using hu
  simpa only [real_term] using Complex.hasSum_re (h _ hs)

/-- Analytic data for one primitive factor. Cross coefficients can be
signed. Nonzero boundary ordinates may have zeros of arbitrary order. -/
structure Factor (R : Places V) (f g : V × ℕ → ℝ) (m : ℕ) where
  H : ℂ → ℂ
  order : ℝ → ℕ
  expansion : Expansion (grouped R f g) H
  origin : PoleAt H 0 (m : ℝ)
  other : ∀ t : ℝ, t ≠ 0 → PoleAt H t (-(order t : ℝ))

abbrev Record (R : Places V) (f : V × ℕ → ℝ) (m : ℕ) := Factor R f f m

variable {R : Places V} {f g : V × ℕ → ℝ} {m : ℕ}

def toSeries (A : Record R f m) : SeriesFor R.mean f m where
  coeff := grouped R f f
  H := A.H
  order := A.order
  nonneg n := Finset.sum_nonneg fun i _ =>
    mul_nonneg (R.weight_nonneg i) (mul_self_nonneg (f i))
  expansion := A.expansion
  cosine := cosine_of_expansion A.expansion
  origin := A.origin
  other := A.other
  cutoff := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    exact grouped_cutoff R f f X hX

theorem pole_add {F G : ℂ → ℂ} {t a b : ℝ} (h : PoleAt F t a) (k : PoleAt G t b) :
    PoleAt (fun z => F z + G z) t (a + b) := by
  obtain ⟨v, hv, he⟩ := h
  obtain ⟨w, hw, hk⟩ := k
  refine ⟨fun z => v z + w z, hv.add hw, ?_⟩
  filter_upwards [he, hk] with z hf hg
  intro hz
  rw [hf hz, hg hz, Complex.ofReal_add]
  ring

theorem grouped_add (R : Places V) (f g : V × ℕ → ℝ) (n : ℕ) :
    grouped R (f + g) (f + g) n = (grouped R f f n + grouped R g g n) +
      (grouped R f g n + grouped R f g n) := by
  unfold grouped
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

/-- Two self factors and the two copies of a symmetric cross factor.
The order formula is definitional, including at a possible common zero. -/
def pairRecord (A : Record R f 1) (B : Record R g 1) (C : Factor R f g 0) :
    Record R (f + g) 2 where
  H := fun z => (A.H z + B.H z) + (C.H z + C.H z)
  order := fun t => A.order t + B.order t + 2 * C.order t
  expansion := by
    intro s hs
    simp only [grouped_add, Complex.ofReal_add, add_mul]
    exact ((A.expansion s hs).add (B.expansion s hs)).add
      ((C.expansion s hs).add (C.expansion s hs))
  origin := by
    have h := pole_add (pole_add A.origin B.origin) (pole_add C.origin C.origin)
    norm_num at h ⊢
    exact h
  other := by
    intro t ht
    have e : -((A.order t + B.order t + 2 * C.order t : ℕ) : ℝ) =
        (-(A.order t : ℝ) + -(B.order t : ℝ)) +
        (-(C.order t : ℝ) + -(C.order t : ℝ)) := by push_cast; ring
    rw [e]
    exact pole_add (pole_add (A.other t ht) (B.other t ht))
      (pole_add (C.other t ht) (C.other t ht))

end GL2PairingData
end
