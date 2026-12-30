import CollatzDeltaOne.Positive.HarmonicLimit
import CollatzDeltaOne.Positive.RidgePrice
import CollatzDeltaOne.Positive.RidgeGap

/-! Weight summation for the external interval construction. -/
noncomputable section
namespace CollatzDeltaOne.Ridge
open Filter Topology Finset HarmonicLimit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Key := (Σ _ : ℕ, (Σ _ : ℕ, ℕ))

/-- Each prefix and visit word is indexed by a natural number. -/
structure Families (n : ℕ) (rate : ℝ) where
  S : Finset ℕ
  U : ℕ → Finset ℕ
  V : ℕ → ℕ → Finset ℕ
  b : ℕ → ℕ → ℝ
  t : ℕ → ℕ → ℕ
  c : ℕ → ℕ → ℕ → ℝ
  x : Key → ℕ
  f : ℝ
  fn : 0 ≤ f
  failure : f^65536 * 2^1602896 ≤ 1
  supply : earnings f ≤ 2^771 * ∑ y ∈ S, 1 / (y:ℝ)
  prefix_mass : ∀ y ∈ S, rate ≤ (2:ℝ)^19797 * ∑ u ∈ U y, b y u
  price_to_t : ∀ y ∈ S, ∀ u ∈ U y,
    b y u * ((3:ℝ)^531/2^34743) * (1/(y:ℝ)) ≤ 1 / (t y u:ℝ)
  visit_mass : ∀ y ∈ S, ∀ u ∈ U y, 3 ≤ (2:ℝ)^120 * ∑ v ∈ V y u, c y u v
  price_to_x : ∀ y ∈ S, ∀ u ∈ U y, ∀ v ∈ V y u,
    c y u v * (1/(t y u:ℝ)) ≤ 1 / (x ⟨y,u,v⟩:ℝ)
  included : ∀ y ∈ S, ∀ u ∈ U y, ∀ v ∈ V y u,
    x ⟨y,u,v⟩ ∈ (Ioo (399999*n) (1000000*n)).filter (fun k => Odd k ∧ hit k)

namespace Families
variable {n : ℕ} {r : ℝ} (a : Families n r)

def keys : Finset Key := a.S.sigma fun y => (a.U y).sigma (a.V y)

theorem visit_sum {y u : ℕ} (hy : y ∈ a.S) (hu : u ∈ a.U y) :
    3 * (1 / (a.t y u:ℝ)) ≤ (2:ℝ)^120 *
      ∑ v ∈ a.V y u, 1 / (a.x ⟨y,u,v⟩:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (a.visit_mass y hy u hu) (by positivity :
    (0:ℝ) ≤ 1 / (a.t y u:ℝ))).trans ?_
  rw [mul_assoc, sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (a.price_to_x y hy u hu)) (by positivity)

theorem prefix_sum {y : ℕ} (hy : y ∈ a.S) :
    r * (((3:ℝ)^531/2^34743) * (1/(y:ℝ))) ≤
      (2:ℝ)^19797 * ∑ u ∈ a.U y, 1 / (a.t y u:ℝ) := by
  have hh := mul_le_mul_of_nonneg_right (a.prefix_mass y hy)
    (by positivity : 0 ≤ ((3:ℝ)^531/2^34743) * (1/(y:ℝ)))
  rw [mul_assoc ((2:ℝ)^19797), sum_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity))
  intro u hu
  rw [← mul_assoc]
  exact a.price_to_t y hy u hu

theorem packed (inj : Set.InjOn a.x ↑a.keys) :
    (∑ y ∈ a.S, ∑ u ∈ a.U y, ∑ v ∈ a.V y u, 1 / (a.x ⟨y,u,v⟩:ℝ)) ≤ oddMass n := by
  have sub : a.keys.image a.x ⊆ (Ioo (399999*n) (1000000*n)).filter
      (fun k => Odd k ∧ hit k) := by
    intro x hx
    obtain ⟨⟨y,u,v⟩,h,rfl⟩ := mem_image.mp hx
    have hh := mem_sigma.mp h
    have hv := mem_sigma.mp hh.2
    exact a.included y hh.1 u hv.1 v hv.2
  have h := sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => 1 / (x:ℝ)) sub
    (fun _ _ _ => by positivity)
  rw [sum_image inj, keys, sum_sigma] at h
  simp only [sum_sigma] at h
  exact h

theorem mass_sum (inj : Set.InjOn a.x ↑a.keys) :
    3 * (r * (((3:ℝ)^531 / 2^34743) * ∑ y ∈ a.S, 1 / (y:ℝ))) ≤
      2^19797 * (2^120 * oddMass n) := by
  have h₁ := sum_le_sum (s := a.S) (fun y hy => a.prefix_sum hy)
  simp only [← mul_sum] at h₁
  have h₂ := sum_le_sum (s := a.S) (fun y hy =>
    sum_le_sum (s := a.U y) (fun u hu => a.visit_sum hy hu))
  simp only [← mul_sum] at h₂
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [mul_left_comm (3:ℝ) (2^19797)]
  exact mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left
    (a.packed inj) (by positivity))) (by positivity)

private theorem combine {A B C D S G R Y z : ℝ} (hp : 0 ≤ r) (hb : 0 < B) (hg : 0 < G)
    (hc : 0 ≤ C) (hr : 0 ≤ R) (h1 : z ≤ r * (A * (R/B))) (h2 : A ≤ C*S)
    (h3 : 3 * (r * (R/(B*G)*S)) ≤ D * Y) :
    3*z ≤ (C*G*D) * Y := by
  calc
    _ ≤ 3 * (r * (C*S*(R/B))) := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (div_nonneg hr hb.le)) hp)) (by norm_num)
    _ = C*G * (3*(r*(R/(B*G)*S))) := by field_simp <;> ring
    _ ≤ C*G * (D*Y) := mul_le_mul_of_nonneg_left h3 (mul_nonneg hc hg.le)
    _ = _ := by ring

theorem estimate_at {z : ℝ} (hp : 0 ≤ r) (hz : z ≤ r * (earnings a.f * ((3:ℝ)^531/2^841)))
    (inj : Set.InjOn a.x ↑a.keys) :
    3*z ≤ (2:ℝ)^54590 * oddMass n := by
  have hm := a.mass_sum inj
  have he (k l p : ℕ) (h : k+l=p) : (2:ℝ)^p = (2:ℝ)^k * 2^l := by
    rw [← pow_add, h]
  rw [he 841 33902 34743 (by decide), ← mul_assoc ((2:ℝ)^19797)] at hm
  have hs := combine (B := (2:ℝ)^841) (G := (2:ℝ)^33902) hp
    (by positivity) (by positivity) (by positivity : 0 ≤ (2:ℝ)^771)
    (by positivity : 0 ≤ (3:ℝ)^531) hz a.supply hm
  rw [← pow_add, ← pow_add, ← pow_add] at hs
  exact hs

end Families

theorem improved_of_families
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : Families n 1, Set.InjOn a.x ↑a.keys) :
    ∃ δ : ℝ, 45 / (2:ℝ)^54590 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  apply improved_of_odd_mass
  filter_upwards [h] with n hn
  obtain ⟨a,inj⟩ := hn
  have hx := a.estimate_at (z := 55/8) (by norm_num)
    (by rw [one_mul]; exact price a.fn a.failure) inj
  rwa [show (3:ℝ)*(55/8) = 165/8 by norm_num] at hx

theorem improved_of_records (hr : NoReturn)
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : Families n 1, ∃ trace : a.keys → History,
      Function.Injective trace ∧ ∀ i : a.keys, (trace i).endpoint = a.x i.val) :
    ∃ δ : ℝ, 45 / (2:ℝ)^54590 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  apply improved_of_families
  filter_upwards [h] with n hn
  obtain ⟨a,r,hi,hx⟩ := hn
  refine ⟨a,?_⟩
  intro i hu j hv he
  have he' : (r ⟨i,hu⟩).endpoint = (r ⟨j,hv⟩).endpoint :=
    (hx ⟨i,hu⟩).trans (he.trans (hx ⟨j,hv⟩).symm)
  exact congrArg Subtype.val (hi (endpoint_injective hr he'))

#print axioms improved_of_records
#print axioms improved_of_families
end CollatzDeltaOne.Ridge
end
