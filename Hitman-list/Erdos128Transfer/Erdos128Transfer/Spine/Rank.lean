import Erdos128Transfer.Spine.Imports

/-!
BX26.14. A conditional rank argument over a finite vertex set.

The inputs in `sign_kernel` separate the branch expansions, an equilibrium
for the chosen rows, and the global tie break. Constructing these data from
the optimal half problem remains a separate obligation. In particular this
file does not apply the rank assertion to an arbitrary subfamily.
-/

noncomputable section

open scoped BigOperators Classical

namespace Erdos128Transfer.ProfileRank

/-- A property on some initial open interval of the positive ray. -/
def Near (P : ℝ → Prop) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → P t

theorem Near.mono {P R : ℝ → Prop} (hp : Near P)
    (h : ∀ t, 0 < t → P t → R t) : Near R := by
  obtain ⟨δ, hd, he⟩ := hp
  exact ⟨δ, hd, fun t ht htd => h t ht (he t ht htd)⟩

theorem Near.both {P R : ℝ → Prop} (hp : Near P) (hr : Near R) :
    Near (fun t => P t ∧ R t) := by
  obtain ⟨a, ha, hp'⟩ := hp
  obtain ⟨b, hb, hr'⟩ := hr
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro t ht h
  exact ⟨hp' t ht (h.trans (min_le_left _ _)), hr' t ht (h.trans (min_le_right _ _))⟩

theorem near_all {B : Type*} [Fintype B] {P : B → ℝ → Prop}
    (h : ∀ i, Near (P i)) : Near (fun t => ∀ i, P i t) := by
  suffices hs : ∀ s : Finset B, Near (fun t => ∀ i ∈ s, P i t) by
    exact (hs Finset.univ).mono (fun _ _ hp i => hp i (Finset.mem_univ _))
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s _ ih =>
    refine ((h i).both ih).mono ?_
    intro t _ ht j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact ht.1
    · exact ht.2 j hj'

theorem near_linear {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Near (fun t => 0 ≤ a + t * b) := by
  have hd : 0 < |b| + 1 := by positivity
  refine ⟨a / (|b| + 1), div_pos ha hd, ?_⟩
  intro t ht h
  have hu := (le_div_iff₀ hd).mp h
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs b) ht.le]

/-- A positive first nonzero coefficient suffices for a quadratic
    perturbation, including a branch with a strict initial cost gap. -/
theorem near_poly {a b c : ℝ}
    (h : 0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 ≤ c)))) :
    Near (fun t => 0 ≤ a + t * (b + t * c)) := by
  rcases h with ha | ⟨rfl, hb | ⟨rfl, hc⟩⟩
  · have hsmall : Near (fun t => t ≤ 1) := ⟨1, by norm_num, fun _ _ ht => ht⟩
    refine ((near_linear ha (b - |c|)).both hsmall).mono ?_
    intro t ht hh
    have hc' : -|c| ≤ t * c := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs c) ht.le,
        mul_le_mul_of_nonneg_right hh.2 (abs_nonneg c)]
    have hb' : b - |c| ≤ b + t * c := by linarith
    have hstep := mul_le_mul_of_nonneg_left hb' ht.le
    linarith [hh.1]
  · refine (near_linear hb c).mono ?_
    intro t ht hh
    simpa only [zero_add] using mul_nonneg ht.le hh
  · exact ⟨1, by norm_num, fun _ ht _ => by positivity⟩

/-- An interior price gives strict gain in the directional derivative
    whenever the mass derivative of the saturated set is nonzero. -/
theorem gapped_slope {lo τ hi s b : ℝ} (hl : lo < τ) (hh : τ < hi)
    (hs : s ≠ 0) (hlo : (τ - lo) * s ≤ b) (hhi : (τ - hi) * s ≤ b) :
    0 < b := by
  rcases lt_or_gt_of_ne hs with hn | hp
  · exact (mul_pos_of_neg_of_neg (sub_neg.mpr hh) hn).trans_le hhi
  · exact (mul_pos (sub_pos.mpr hl) hp).trans_le hlo

/-- A partial profile needs just one convex combination row. -/
theorem mixture_product {a b u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (h : u * a + (1 - u) * b = 0) : a * b ≤ 0 := by
  by_contra! hpos
  rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases eq_or_lt_of_le hu with h0 | hp
    · rw [← h0] at h
      linarith
    · have h1 := mul_pos hp ha
      have h2 := mul_nonneg (sub_nonneg.mpr hv) hb.le
      linarith
  · rcases eq_or_lt_of_le hu with h0 | hp
    · rw [← h0] at h
      linarith
    · have h1 := mul_neg_of_pos_of_neg hp ha
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hb.le
      linarith

variable {V K B : Type*}

def mass (S : Finset V) (z : V → ℝ) : ℝ := ∑ i ∈ S, z i

def quad (G : SimpleGraph V) (S : Finset V) (z : V → ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then z i * z j else 0) / 2

def SameSide (G : SimpleGraph V) (z : V → ℝ) : Prop :=
  ∀ i j, G.Adj i j → 0 ≤ z i * z j

theorem quad_nonneg {G : SimpleGraph V} {z : V → ℝ}
    (h : SameSide G z) (S : Finset V) : 0 ≤ quad G S z := by
  unfold quad
  refine div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    (by norm_num)
  split
  · exact h i j ‹G.Adj i j›
  · exact le_rfl

/-- Coefficients of an active branch after the chosen rows annihilate z.
    A gap with zero mass change is represented by the fixed case. -/
inductive Active (G : SimpleGraph V) (z : V → ℝ) : ℝ → ℝ → Prop
  | fixed (S : Finset V) (hz : mass S z = 0) : Active G z 0 (quad G S z)
  | pivot (S : Finset V) (p : V) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1)
      (hm : u * mass S z + (1 - u) * mass (S.filter (G.Adj p)) z = 0) :
      Active G z 0 (quad G S z - mass S z * mass (S.filter (G.Adj p)) z)
  | gap (S : Finset V) (lo τ hi b c : ℝ)
      (hl : lo < τ) (hh : τ < hi) (hs : mass S z ≠ 0)
      (hlo : (τ - lo) * mass S z ≤ b) (hhi : (τ - hi) * mass S z ≤ b) :
      Active G z b c

theorem Active.lower {G : SimpleGraph V} {z : V → ℝ} {b c : ℝ}
    (ha : Active G z b c) (hs : SameSide G z) :
    0 < b ∨ (b = 0 ∧ 0 ≤ c) := by
  cases ha with
  | fixed S _ => exact .inr ⟨rfl, quad_nonneg hs S⟩
  | pivot S _ _ hu hv hm =>
    exact .inr ⟨rfl, sub_nonneg.mpr ((mixture_product hu hv hm).trans (quad_nonneg hs S))⟩
  | gap _ _ _ _ _ _ hl hh hn h₁ h₂ =>
    exact .inl (gapped_slope hl hh hn h₁ h₂)

variable [Fintype V]

def NullRows (R : K → V → ℝ) (z : V → ℝ) : Prop :=
  ∀ k, ∑ i, R k i * z i = 0

def ray (w z : V → ℝ) (t : ℝ) : V → ℝ := fun i => w i + t * z i

def energy (w : V → ℝ) : ℝ := ∑ i, (w i) ^ 2

theorem null_sum [Fintype K] {R : K → V → ℝ} {z : V → ℝ}
    (heq : ∃ c : K → ℝ, ∀ i, ∑ k, c k * R k i = 1)
    (hz : NullRows R z) : ∑ i, z i = 0 := by
  obtain ⟨c, hc⟩ := heq
  unfold NullRows at hz
  calc
    ∑ i, z i = ∑ i, (∑ k, c k * R k i) * z i := by simp [hc]
    _ = ∑ k, c k * (∑ i, R k i * z i) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hz]

theorem null_neg {R : K → V → ℝ} {z : V → ℝ}
    (hz : NullRows R z) : NullRows R (-z) := by
  intro k
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hz k, neg_zero]

/-- Finite branch representation along a positive ray. Attainment of
    one of the listed values suffices. Other, inactive branches may
    have completely arbitrary slope and curvature. -/
def Branches (B : Type*) (G : SimpleGraph V) (F : (V → ℝ) → ℝ)
    (w z : V → ℝ) (q : ℝ) : Prop :=
  ∃ f : B → ℝ → ℝ,
    Near (fun t => ∃ j, F (ray w z t) = f j t) ∧
    ∀ j, ∃ a b c : ℝ,
      Near (fun t => f j t = q + (a + t * (b + t * c))) ∧
      (0 < a ∨ (a = 0 ∧ Active G z b c))

theorem branches_lower [Fintype B] {G : SimpleGraph V}
    {F : (V → ℝ) → ℝ} {w z : V → ℝ} {q : ℝ}
    (h : Branches B G F w z q) (hs : SameSide G z) :
    Near (fun t => q ≤ F (ray w z t)) := by
  obtain ⟨f, hf, he⟩ := h
  have hj : ∀ j, Near (fun t => q ≤ f j t) := by
    intro j
    obtain ⟨a, b, c, hpoly, hcoef⟩ := he j
    have hpos : 0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 ≤ c))) := by
      rcases hcoef with h0 | ⟨h0, ha⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h0, ha.lower hs⟩
    refine (hpoly.both (near_poly hpos)).mono ?_
    intro t _ ht
    rw [ht.1]
    exact le_add_of_nonneg_right ht.2
  refine (hf.both (near_all hj)).mono ?_
  intro t _ ht
  obtain ⟨j, hval⟩ := ht.1
  rw [hval]
  exact ht.2 j

/-- Global maximality with the sum-of-squares tie break, restricted to
    the only implication used in the two-ray argument. -/
def TieBreak (F : (V → ℝ) → ℝ) (w : V → ℝ) (q : ℝ) : Prop :=
  ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∑ i, y i) = 1 →
    q ≤ F y → energy y ≤ energy w

theorem ray_energy {F : (V → ℝ) → ℝ} {w z : V → ℝ} {q : ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hz : ∑ i, z i = 0)
    (htie : TieBreak F w q) (hl : Near (fun t => q ≤ F (ray w z t))) :
    Near (fun t => energy (ray w z t) ≤ energy w) := by
  have hpos : ∀ i, Near (fun t => 0 ≤ w i + t * z i) :=
    fun i => near_linear (hw i) (z i)
  refine (hl.both (near_all hpos)).mono ?_
  intro t _ ht
  refine htie (ray w z t) ht.2 ?_ ht.1
  simp only [ray, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hz, mul_zero, add_zero]

theorem two_rays_zero {w z : V → ℝ}
    (hp : Near (fun t => energy (ray w z t) ≤ energy w))
    (hm : Near (fun t => energy (ray w (-z) t) ≤ energy w)) : z = 0 := by
  obtain ⟨t, ht, hh⟩ := hp.both hm
  obtain ⟨h₁, h₂⟩ := hh t ht le_rfl
  have hsum : energy (ray w z t) + energy (ray w (-z) t) =
      2 * energy w + 2 * t ^ 2 * energy z := by
    unfold energy
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ray, Pi.neg_apply]
    ring
  funext i
  change z i = 0
  by_contra hn
  have hzi : (z i) ^ 2 ≤ energy z := by
    exact Finset.single_le_sum (f := fun j => (z j) ^ 2)
      (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
  have he : 0 < energy z := lt_of_lt_of_le (sq_pos_of_ne_zero hn) hzi
  have hprod : 0 < 2 * t ^ 2 * energy z := by positivity
  linarith

theorem sign_kernel [Fintype K] [Fintype B] {G : SimpleGraph V}
    {R : K → V → ℝ} {F : (V → ℝ) → ℝ} {w : V → ℝ} {q : ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (heq : ∃ c : K → ℝ, ∀ i, ∑ k, c k * R k i = 1)
    (htie : TieBreak F w q)
    (hbranch : ∀ z, NullRows R z → (∑ i, z i) = 0 → Branches B G F w z q)
    {z : V → ℝ} (hz : NullRows R z) (hne : z ≠ 0) :
    ∃ i j, G.Adj i j ∧ z i * z j < 0 := by
  by_contra hn
  have hs : SameSide G z := fun i j hij => le_of_not_gt (fun h => hn ⟨i, j, hij, h⟩)
  have hboth : ∀ v, NullRows R v → SameSide G v →
      Near (fun t => energy (ray w v t) ≤ energy w) := by
    intro v hv hside
    have h0 := null_sum heq hv
    exact ray_energy hw hw1 h0 htie (branches_lower (hbranch v hv h0) hside)
  apply hne
  apply two_rays_zero (hboth z hz hs)
  apply hboth (-z) (null_neg hz)
  intro i j hij
  simpa only [Pi.neg_apply, neg_mul_neg] using hs i j hij

/-- Restriction to an independent set has zero kernel. -/
theorem independent_kernel {G : SimpleGraph V} {R : K → V → ℝ}
    (hsign : ∀ z, NullRows R z → z ≠ 0 → ∃ i j, G.Adj i j ∧ z i * z j < 0)
    {S : Finset V} (hi : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j)
    {z : V → ℝ} (hz : NullRows R z) (hs : ∀ i, i ∉ S → z i = 0) :
    z = 0 := by
  by_contra hn
  obtain ⟨i, j, he, hj⟩ := hsign z hz hn
  have him : i ∈ S := by
    by_contra hm
    simp [hs i hm] at hj
  have hjm : j ∈ S := by
    by_contra hm
    simp [hs j hm] at hj
  exact hi i him j hjm he

/-- Extend coefficients of the independent columns by zero. -/
def extend (S : Finset V) (x : ↥S → ℝ) (i : V) : ℝ :=
  if hi : i ∈ S then x ⟨i, hi⟩ else 0

def restricted (R : K → V → ℝ) (S : Finset V) : (↥S → ℝ) →ₗ[ℝ] (K → ℝ) where
  toFun x k := ∑ i, R k i * extend S x i
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S <;> simp [extend, h, mul_add]
  map_smul' c x := by
    funext k
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ S
    · simp only [extend, dif_pos h, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [extend, h]

/-- Row count for any independent set. Giving the row index one slot
    per gapped profile and two for each other profile yields (35). -/
theorem row_count [Fintype K] {G : SimpleGraph V} {R : K → V → ℝ}
    (hsign : ∀ z, NullRows R z → z ≠ 0 → ∃ i j, G.Adj i j ∧ z i * z j < 0)
    {S : Finset V} (hi : ∀ i ∈ S, ∀ j ∈ S, ¬G.Adj i j) :
    S.card ≤ Fintype.card K := by
  have hinj : Function.Injective (restricted R S) := by
    intro x y he
    have hz : NullRows R (extend S (x - y)) := by
      have hxy : restricted R S (x - y) = 0 := by rw [map_sub, he, sub_self]
      intro k
      exact congrFun hxy k
    have hext := independent_kernel hsign hi hz
      (fun i h => by simp [extend, h])
    funext i
    have hz' := congrFun hext i.val
    simpa [extend, i.property, sub_eq_zero] using hz'
  have hdim := (LinearMap.range (restricted R S)).finrank_le
  rw [LinearMap.finrank_range_of_inj hinj] at hdim
  simpa only [Module.finrank_pi, Fintype.card_coe] using hdim

end Erdos128Transfer.ProfileRank
