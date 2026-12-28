import HilbertXII.Spine.Character
import HilbertXII.Spine.Series

/-! P02–P05. Keep the arithmetic inputs at the level of individual factors.
In particular no comparison, independence or separation of L-products is assumed. -/

noncomputable section
namespace HilbertXII.RayIdentification

variable {ι H V : Type*} [Group H]

/-- The extra twists depend on the sign vector alone. The elements at the
auxiliary places read its coordinates. V may be empty. -/
structure Tags (ι H V : Type*) [Group H] where
  source : ι → H →* ℂ
  faithful : Function.Injective source
  signs : ι → V → ℂ
  twist : (V → ℂ) → H →* ℂ
  atPlace : V → H
  read_sign : ∀ i v, source i (atPlace v) * twist (signs i) (atPlace v) = signs i v

def Tags.character (T : Tags ι H V) (i : ι) : H →* ℂ :=
  T.source i * T.twist (T.signs i)

theorem Tags.distinct (T : Tags ι H V) : Function.Injective T.character := by
  intro i j he
  have hs : T.signs i = T.signs j := by
    funext v
    exact (T.read_sign i v).symm.trans
      ((DFunLike.congr_fun he (T.atPlace v)).trans (T.read_sign j v))
  apply T.faithful
  apply MonoidHom.ext
  intro u
  have hx : T.source i u * T.twist (T.signs i) u =
      T.source j u * T.twist (T.signs j) u := DFunLike.congr_fun he u
  rw [hs] at hx
  have hn : T.twist (T.signs j) u ≠ 0 := by
    intro hz
    have hu := map_mul (T.twist (T.signs j)) u u⁻¹
    rw [mul_inv_cancel, map_one, hz, zero_mul] at hu
    exact one_ne_zero hu
  exact mul_right_cancel₀ hn hx

/-- Two Frobenius classes for each u. Their diagonal entries agree except
in the distinguished slot. The remaining entries are combined in r. -/
def MarkedPrimes (a : ι → ArithmeticFunction ℂ) (θ : ι → H →* ℂ) : Prop :=
  ∀ u : H, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ ∃ r : ι → ℂ,
    ∀ i, a i p = θ i u + r i ∧ a i q = -(θ i u) + r i

/-- Produce the two prime rows from fixed-coset expansions and class coverage.
Only the classes of u and τu enter the argument. -/
theorem markedPrimes_of_slots {G J : Type*} [Group G] [Fintype J]
    (a : ι → ArithmeticFunction ℂ) (θ : ι → H →* ℂ)
    (emb : H →* G) (τ : G) (base : ι → G → ℂ) (other : ι → G → J → ℂ)
    (cover : ∀ g : G, ∃ p : ℕ, p.Prime ∧
      ∀ i, a i p = base i g + ∑ j : J, other i g j)
    (hid : ∀ i u, base i (emb u) = θ i u)
    (hneg : ∀ i u, base i (τ * emb u) = -base i (emb u))
    (hoff : ∀ i u j, other i (τ * emb u) j = other i (emb u) j) :
    MarkedPrimes a θ := by
  intro u
  obtain ⟨p, hp, hpos⟩ := cover (emb u)
  obtain ⟨q, hq, hmin⟩ := cover (τ * emb u)
  refine ⟨p, q, hp, hq, fun i => ∑ j : J, other i (emb u) j, ?_⟩
  intro i
  constructor
  · rw [hpos, hid]
  · simp only [hmin, hneg, hid, hoff]

variable {L : ι → ℂ → ℂ} {a : ι → ArithmeticFunction ℂ} {θ : ι → H →* ℂ}

private theorem slot_difference (S : Finset ι) (u : H)
    (p q : ℕ) (r : ι → ℂ)
    (h : ∀ i, a i p = θ i u + r i ∧ a i q = -(θ i u) + r i) :
    (∑ i ∈ S, a i p) - (∑ i ∈ S, a i q) = 2 * ∑ i ∈ S, θ i u := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [(h i).1, (h i).2]
  ring

/-- The scalar weights may be any nonzero complex numbers. -/
theorem support_eq_of_prime_rows [Fintype H] (hm : MarkedPrimes a θ)
    (hd : Function.Injective θ) (S T : Finset ι) (v w : ℂ)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ p : ℕ, p.Prime →
      v * (∑ i ∈ S, a i p) = w * (∑ i ∈ T, a i p)) : S = T := by
  apply weighted_support_eq θ hd S T v w hv hw
  intro u
  obtain ⟨p, q, hp, hq, r, hr⟩ := hm u
  have hx := congrArg₂ (fun x y : ℂ => x - y) (h p hp) (h q hq)
  change v * (∑ i ∈ S, a i p) - v * (∑ i ∈ S, a i q) =
      w * (∑ i ∈ T, a i p) - w * (∑ i ∈ T, a i q) at hx
  rw [← mul_sub, ← mul_sub, slot_difference S u p q r hr,
    slot_difference T u p q r hr, mul_left_comm v, mul_left_comm w] at hx
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hx

/-- Equality as entire functions forces the same finite support. -/
theorem powered_support_eq [Fintype H] (hL : ∀ i, Expansion (L i) (a i))
    (hm : MarkedPrimes a θ) (hd : Function.Injective θ)
    (S T : Finset ι) (e d : ℕ) (he : 0 < e) (hd' : 0 < d)
    (h : (fun z => (∏ i ∈ S, L i z) ^ e) =
      (fun z => (∏ i ∈ T, L i z) ^ d)) : S = T := by
  apply support_eq_of_prime_rows hm hd S T (e : ℂ) (d : ℂ)
    (by exact_mod_cast he.ne') (by exact_mod_cast hd'.ne')
  intro p hp
  have h₁ := (Expansion.prod L a hL S).pow e
  have h₂ := (Expansion.prod L a hL T).pow d
  have hx := h₁.coeff_eq h₂ h hp.ne_zero
  have hc : ∀ i, a i 1 = 1 := fun i => (hL i).unit_coeff
  rw [powered_product_prime a hc S e hp, powered_product_prime a hc T d hp] at hx
  exact hx

end HilbertXII.RayIdentification
end
