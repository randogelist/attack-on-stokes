import TheEndOfRH.GL2ScaledFailuresR12.Spine.Budget

/-!
# Absorbing the two losses in §86

For fixed J the constants from (266)–(268) can be enlarged to a common K.
The hypotheses below concern the original frequency cap. The contribution
of the J missing factors and the number removed by the order cutoff are
bounded separately, before constructing the finite Cauchy budget.
-/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter Moments
open scoped Classical

variable {M X : Type*} [Monoid X]

/-- Local estimates preceding the choice of the order cutoff. The order
image may be bounded using the divisors of the residue group size. The
fiber estimate is for a single order, with no restriction on magnitudes. -/
structure MomentBounds {α : Type*} (s : Finset α) (J : ℕ)
    (P : α → ℕ → ℝ) (ord : α → ℕ) (K U R : ℝ) where
  w : α → ℝ
  A : ℝ
  B : ℝ
  W : ℝ
  F : ℝ
  Apos : 0 < A
  Bnonneg : 0 ≤ B
  Wpos : 0 < W
  Fpos : 0 < F
  wnonneg : ∀ x ∈ s, 0 ≤ w x
  wmax : ∀ x ∈ s, w x ≤ W
  nonneg : ∀ x ∈ s, ∀ j ∈ powers J, 0 ≤ P x j
  second : A ≤ ∑ x ∈ s, w x * prodVal (powers J) P x ^ 2
  fourth : (∑ x ∈ s, w x * prodVal (powers J) P x ^ 4) ≤ F
  omitted : ∀ j ∈ powers J, (∑ x ∈ s, w x * prodVal ((powers J).erase j) P x ^ 2) ≤ B
  missing_bound : B * Real.exp ((1 / 10000000 : ℝ) * Real.log U) ≤ K * A
  weight_bound : W ≤ K * Real.exp (-R)
  fourth_bound : F ≤ A ^ 2 * Real.exp (K * R / Real.log R)
  orders : ((s.image ord).card : ℝ) ≤ Real.exp (K * R / Real.log R)
  fiber : ∀ h ∈ s.image ord, ((s.filter (fun x => ord x = h)).card : ℝ) ≤ K * (h : ℝ)

/-- Fixed-J input at threatening scales. No success count or post-deletion
moment is required. -/
def MomentInput (D : Twists M X) (T : ℝ → ℝ) (J : ℕ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ K C₀ : ℝ, 0 < K ∧ 0 < C₀ ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (fixedR J U) l →
      Nonempty (MomentBounds (narrow D l C₀ (fixedR J U)) J (powerValue D l U)
        (D.orderSq l) K U (fixedR J U))

namespace Absorption

/-- Squaring the threshold costs 6 times 10⁻⁸ in the exponent, leaving
4 times 10⁻⁸ to absorb the fixed constants and the sum over powers. -/
theorem retained_half {J : ℕ} {K U A B : ℝ} (hA : 0 < A)
    (hB : B * Real.exp ((1 / 10000000 : ℝ) * Real.log U) ≤ K * A)
    (hU : 2 * (J : ℝ) * K ≤ powerChart (1 / 25000000) U) :
    A / 2 ≤ A - signal U ^ 2 * (∑ _j ∈ powers J, B) := by
  have hid : signal U ^ 2 * powerChart (1 / 25000000) U =
      Real.exp ((1 / 10000000 : ℝ) * Real.log U) := by
    unfold signal powerChart logChart
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hsum : (∑ _j ∈ powers J, B) = (J : ℝ) * B := by
    simp [powers, Nat.card_Icc, nsmul_eq_mul]
  have hsmall : signal U ^ 2 * ((J : ℝ) * B) ≤ A / 2 := by
    have hp : 0 < powerChart (1 / 25000000) U := Real.exp_pos _
    refine le_of_mul_le_mul_right ?_ hp
    calc
      signal U ^ 2 * ((J : ℝ) * B) * powerChart (1 / 25000000) U =
          (J : ℝ) * (B * (signal U ^ 2 * powerChart (1 / 25000000) U)) := by ring
      _ = (J : ℝ) * (B * Real.exp ((1 / 10000000 : ℝ) * Real.log U)) := by rw [hid]
      _ ≤ (J : ℝ) * (K * A) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = A / 2 * (2 * (J : ℝ) * K) := by ring
      _ ≤ A / 2 * powerChart (1 / 25000000) U :=
        mul_le_mul_of_nonneg_left hU (by positivity)
  rw [hsum]
  linarith only [hsmall]

/-- Count discarded generators by summing fibers only over orders that
actually occur below the cutoff. -/
theorem small_orders {α : Type*} (s : Finset α) (ord : α → ℕ) (keep : α → Prop)
    {K p m : ℝ} (hK : 0 < K) (hp : 0 ≤ p) (hKm : K ≤ m)
    (hs : ((s.image ord).card : ℝ) ≤ m)
    (hf : ∀ h ∈ s.image ord, ((s.filter (fun x => ord x = h)).card : ℝ) ≤ K * (h : ℝ))
    (hk : ∀ x, keep x ↔ p ≤ (ord x : ℝ)) :
    ((s.filter fun x => ¬keep x).card : ℝ) ≤ m * (m * p) := by
  let bad := s.filter (fun x => ¬keep x)
  let I := bad.image ord
  let f (h : ℕ) := s.filter (fun x => ord x = h)
  have hsub : I ⊆ s.image ord := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
  have hI : (I.card : ℝ) ≤ m := by
    refine le_trans ?_ hs
    exact_mod_cast Finset.card_le_card hsub
  have hc : bad ⊆ I.biUnion f := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨ord x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, rfl⟩⟩
  have hcard : bad.card ≤ ∑ h ∈ I, (f h).card := by
    refine (Finset.card_le_card hc).trans ?_
    apply Finset.card_biUnion_le
  have heach : ∀ h ∈ I, ((f h).card : ℝ) ≤ m * p := by
    intro h hh
    refine (hf h (hsub hh)).trans ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    have hn := (Finset.mem_filter.mp hx).2
    have hl : (ord x : ℝ) < p := lt_of_not_ge (fun e => hn ((hk x).mpr e))
    exact (mul_le_mul_of_nonneg_left hl.le hK.le).trans (mul_le_mul_of_nonneg_right hKm hp)
  have hm : 0 ≤ m := hK.le.trans hKm
  calc
    (bad.card : ℝ) ≤ ((∑ h ∈ I, (f h).card : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ∑ h ∈ I, ((f h).card : ℝ) := by simp
    _ ≤ ∑ _h ∈ I, m * p := Finset.sum_le_sum heach
    _ = (I.card : ℝ) * (m * p) := by simp [nsmul_eq_mul]
    _ ≤ m * (m * p) := mul_le_mul_of_nonneg_right hI (mul_nonneg hm hp)

private theorem exp_scale {K R : ℝ} (hK : 0 < K) (hR : 1 < R) :
    K + 1 ≤ Real.exp (K * R / Real.log R) := by
  have hl : Real.log R ≤ R :=
    (Real.log_le_sub_one_of_pos (by linarith : 0 < R)).trans (by linarith)
  have hdiv : K ≤ K * R / Real.log R :=
    (le_div_iff₀ (Real.log_pos hR)).mpr (mul_le_mul_of_nonneg_left hl hK.le)
  linarith only [hdiv, Real.add_one_le_exp (K * R / Real.log R)]

/-- Two exponential factors pay for the possible orders and fibers.
The other two pay for the weight and fourth moment. -/
private theorem exp_saving (K R : ℝ) (hR : 1 < R) :
    let m := Real.exp (K * R / Real.log R)
    let p := lowerSize (4 * K + 8) R
    (m * (m * p)) * (m * Real.exp (-R)) * m ≤ 1 / 8 := by
  dsimp only
  have he := exp_scale (K := 8) (by norm_num) hR
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (8 * R / Real.log R))
  calc
    _ = Real.exp 0 := by
      unfold lowerSize
      simp only [← Real.exp_add]
      congr 1
      ring
    _ = 1 := Real.exp_zero
    _ ≤ 1 / 8 * Real.exp (8 * R / Real.log R) := by linarith only [he]

/-- The two numeric fields at the end of Budget follow from the
unrestricted moment comparisons and the order-fiber bounds. -/
theorem to_budget {α : Type*} {s : Finset α} {J : ℕ} {P : α → ℕ → ℝ}
    {ord : α → ℕ} {K U R : ℝ} (b : MomentBounds s J P ord K U R)
    (keep : α → Prop) (hk : ∀ x, keep x ↔ lowerSize (4 * K + 8) R ≤ (ord x : ℝ))
    (hK : 0 < K) (hR : 1 < R)
    (hU : 2 * (J : ℝ) * K ≤ powerChart (1 / 25000000) U) :
    Nonempty (Budget s (powers J) P (signal U) keep (lowerSize (4 * K + 8) R)) := by
  let m := Real.exp (K * R / Real.log R)
  let p := lowerSize (4 * K + 8) R
  let G : ℝ := ((s.filter fun x => ¬keep x).card : ℝ)
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hm : 0 ≤ m := (Real.exp_pos _).le
  have hkm : K + 1 ≤ m := exp_scale hK hR
  have hKm : K ≤ m := by linarith only [hkm]
  have h1 : 1 ≤ m := by linarith only [hkm, hK]
  have hg : G ≤ m * (m * p) :=
    small_orders s ord keep hK hp hKm b.orders b.fiber hk
  have hp' : p ≤ m * p := by simpa using mul_le_mul_of_nonneg_right h1 hp
  have htotal : p + G ≤ 2 * (m * (m * p)) := by
    have hh := hp'.trans (mul_le_mul_of_nonneg_left hp' hm)
    linarith only [hh, hg]
  have hw : b.W ≤ m * Real.exp (-R) :=
    b.weight_bound.trans (mul_le_mul_of_nonneg_right hKm (Real.exp_pos _).le)
  have hf : b.F ≤ b.A ^ 2 * m := b.fourth_bound
  have hwf : 0 < b.W * b.F := mul_pos b.Wpos b.Fpos
  have hhalf := retained_half b.Apos b.missing_bound hU
  have hrem : 0 ≤ b.A / 2 := (half_pos b.Apos).le
  have hsave : (m * (m * p)) * (m * Real.exp (-R)) * m ≤ 1 / 8 := exp_saving K R hR
  have hcost : (p + G) * (b.W * b.F) ≤ (b.A / 2) ^ 2 := by
    calc
      _ ≤ (2 * (m * (m * p))) * ((m * Real.exp (-R)) * (b.A ^ 2 * m)) :=
        mul_le_mul htotal (mul_le_mul hw hf b.Fpos.le (mul_nonneg hm (Real.exp_pos _).le))
          hwf.le (mul_nonneg (by norm_num) (mul_nonneg hm (mul_nonneg hm hp)))
      _ = 2 * b.A ^ 2 * ((m * (m * p)) * (m * Real.exp (-R)) * m) := by ring
      _ ≤ 2 * b.A ^ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hsave (by positivity)
      _ = (b.A / 2) ^ 2 := by ring
  have hloss := hcost.trans (pow_le_pow_left₀ hrem hhalf 2)
  exact ⟨{
    w := b.w
    A := b.A
    F := b.F
    W := b.W
    B := fun _ => b.B
    wnonneg := b.wnonneg
    wmax := b.wmax
    nonneg := b.nonneg
    second := b.second
    fourth := b.fourth
    omitted := b.omitted
    remainder := hrem.trans hhalf
    pos := hwf
    loss := hloss
  }⟩

end Absorption

theorem joint_of_input {D : Twists M X} {T : ℝ → ℝ} {J : ℕ}
    (hJ : 0 < J) (h : MomentInput D T J) : JointMoments D T J := by
  intro c hc
  obtain ⟨K, C₀, hK, hC₀, hlocal⟩ := h c hc
  refine ⟨4 * K + 8, C₀, by positivity, hC₀, ?_⟩
  have hlarge := powerChart_limit (rate := 1 / 25000000) (by norm_num)
  filter_upwards [hlocal, (fixedR_limit hJ).eventually (eventually_gt_atTop (1 : ℝ)),
    hlarge.eventually (eventually_ge_atTop (2 * (J : ℝ) * K))] with U hU hR hgap
  intro hth l hl
  obtain ⟨b⟩ := hU hth l hl
  exact Absorption.to_budget b (keepsOrder D l (4 * K + 8) (fixedR J U))
    (fun _ => Iff.rfl) hK hR hgap

end R07GL2.Scaled.R12
end
