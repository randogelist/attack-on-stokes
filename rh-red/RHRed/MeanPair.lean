import New.Rows.RowVolume
import New.Heights.Heights

/-! Average both local bounds over the same nonempty sample. Keep the two
    global budgets separate until the product formula. -/

namespace RHRed.Twist
open Filter Finset Real

variable {P : Parameters} (D : Data P)

noncomputable def ratio (θ : D.MFoldTwist) : ℂ := D.𝔷 θ / D.𝔷 1

/-- At each embedding choose a finite sample with replacement. Each global
    witness has its own cost. A shared twist sample need not contain a
    single point that meets both mean bounds. -/
def Paired (X Y : ℝ) : Prop :=
  ∃ (H K : ℂ) (α β : ℝ) (e f : ℕ → ℝ), H ≠ 0 ∧ K ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧ (∀ σ : ℂ ≃+* ℂ, ‖σ K‖ ≤ exp β) ∧
    (∀ ι : PrimePadicIso, ∃ (n : ℕ) (_ : 0 < n) (θ : Fin n → D.MFoldTwist)
        (p q : Fin n → ℝ),
      (∀ i, ratio D (θ i) ≠ 0 ∧
        ‖ι.2 (H * ratio D (θ i))‖ ≤ exp (p i) ∧
        ‖ι.2 (K * (ratio D (θ i) ^ 2)⁻¹)‖ ≤ exp (q i)) ∧
      (∑ i, p i) ≤ (∑ _ : Fin n, e ι.1) ∧ (∑ i, q i) ≤ ∑ _ : Fin n, f ι.1) ∧
    (∀ᶠ M in atTop, α + ∑ l ∈ range M with l.Prime, e l ≤ X) ∧
    (∀ᶠ M in atTop, β + ∑ l ∈ range M with l.Prime, f l ≤ Y)

private theorem local_product {F : Type} [NormedField F] (j : ℂ →+* F)
    {H K z : ℂ} {a b : ℝ} (hz : z ≠ 0) (h : ‖j (H * z)‖ ≤ exp a)
    (k : ‖j (K * (z ^ 2)⁻¹)‖ ≤ exp b) :
    ‖j (H ^ 2 * K)‖ ≤ exp (2 * a + b) := by
  have E : H ^ 2 * K = (H * z) ^ 2 * (K * (z ^ 2)⁻¹) := by field_simp [hz] <;> ring
  rw [E, map_mul, map_pow, norm_mul, norm_pow, exp_add, two_mul, exp_add, ← sq]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h 2) k (norm_nonneg _) (sq_nonneg _)

/-- The weighted sum has a good index even when its two summands do not
    have a common good index. -/
private theorem selectCost {n : ℕ} (hn : 0 < n) {p q : Fin n → ℝ} {a b : ℝ}
    (hp : (∑ i, p i) ≤ ∑ _ : Fin n, a) (hq : (∑ i, q i) ≤ ∑ _ : Fin n, b) :
    ∃ i, 2 * p i + q i ≤ 2 * a + b := by
  have h : (∑ i, (2 * p i + q i)) ≤ ∑ _ : Fin n, (2 * a + b) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) hq
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, mem_univ _⟩) h
  exact ⟨i, hi⟩

theorem nonneg {X Y : ℝ} (h : Paired D X Y) : 0 ≤ 2 * X + Y := by
  obtain ⟨H, K, α, β, e, f, hH, hK, A, B, samples, he, hf⟩ := h
  apply HeightLe.nonneg
  refine ⟨H ^ 2 * K, 2 * α + β, fun l => 2 * e l + f l,
    mul_ne_zero (pow_ne_zero 2 hH) hK, ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, map_pow, norm_mul, norm_pow, exp_add, two_mul, exp_add, ← sq]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (A σ) 2) (B σ)
      (norm_nonneg _) (sq_nonneg _)
  · intro ι
    obtain ⟨n, hn, θ, p, q, hθ, hp, hq⟩ := samples ι
    obtain ⟨i, hi⟩ := selectCost hn hp hq
    simpa only [Pi.one_apply, mul_one] using
      (local_product ι.2.toRingHom (hθ i).1 (hθ i).2.1 (hθ i).2.2).trans (exp_le_exp.mpr hi)
  · filter_upwards [he, hf] with M ha hb
    rw [sum_add_distrib, ← mul_sum]
    linarith only [ha, hb]

/-- Recover the mean condition from pointwise height estimates. This
    direction uses a singleton sample at each embedding. -/
theorem singleton {X Y U V : ℝ} (θ : PrimePadicIso → D.MFoldTwist)
    (hne : ∀ ι, ratio D (θ ι) ≠ 0)
    (h : HeightLe X (fun ι => ratio D (θ ι)))
    (k : HeightLe Y (fun ι => (ratio D (θ ι) ^ 2)⁻¹))
    (hX : X ≤ U) (hY : Y ≤ V) : Paired D U V := by
  obtain ⟨H, α, e, hH, A, C, he⟩ := h
  obtain ⟨K, β, f, hK, B, F, hf⟩ := k
  refine ⟨H, K, α, β, e, f, hH, hK, A, B, fun ι => ?_,
    he.mono (fun _ x => x.trans hX), hf.mono (fun _ x => x.trans hY)⟩
  exact ⟨1, Nat.one_pos, fun _ => θ ι, fun _ => e ι.1, fun _ => f ι.1,
    fun _ => ⟨hne ι, C ι, F ι⟩, le_rfl, le_rfl⟩

end RHRed.Twist
