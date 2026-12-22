import TheEndOfRH.LiteratureRH.Descent.ProviderRH21
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.WeilDual

def mass (G : WeilFamily) (L : G.Object) : ℝ := ‖G.eigenvalue L‖ ^ 2
def scale (G : WeilFamily) (L : G.Object) : ℝ := (G.q L : ℝ) ^ G.degree L

/-- Different objects can use unrelated subsequences and constants. -/
def Upper (G : WeilFamily) : Prop :=
  ∀ L, ∃ C : ℝ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ mass G L ^ n ≤ C * scale G L ^ n

structure Dual (G : WeilFamily) where
  witness : G.Object
  partner : G.Object → G.Object
  same : ∀ L, scale G (partner L) = scale G L
  pair : ∀ L, mass G L * mass G (partner L) = scale G L * scale G L

theorem upper_bound {G : WeilFamily} (p : Upper G) (L : G.Object) :
    mass G L ≤ scale G L := by
  have hq : 0 < G.q L := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (G.q_ge_two L)
  have ht : 0 < scale G L := by unfold scale; positivity
  by_contra! h
  have hr : 1 < mass G L / scale G L := (one_lt_div ht).2 h
  obtain ⟨C, hc⟩ := p L
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C hr
  obtain ⟨n, hn, hn'⟩ := hc N
  have hi := hN.trans_le (pow_le_pow_right₀ hr.le hn)
  rw [div_pow] at hi
  exact (not_lt_of_ge hn') ((lt_div_iff₀ (pow_pos ht n)).mp hi)

theorem purity {G : WeilFamily} (d : Dual G) (p : Upper G) : CX_RH21 G := by
  apply ProviderRH21.descent.mpr
  refine ⟨⟨d.witness⟩, ?_⟩
  intro L
  change mass G L = scale G L
  apply le_antisymm (upper_bound p L)
  have hq : 0 < G.q L := lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) (G.q_ge_two L)
  have ht : 0 < scale G L := by unfold scale; positivity
  have hm : 0 ≤ mass G L := sq_nonneg _
  have hb := upper_bound p (d.partner L)
  rw [d.same L] at hb
  by_contra! hlt
  apply (not_le_of_gt (mul_lt_mul_of_pos_left hlt ht))
  calc
    scale G L * scale G L = mass G L * mass G (d.partner L) := (d.pair L).symm
    _ ≤ mass G L * scale G L := mul_le_mul_of_nonneg_left hb hm
    _ = scale G L * mass G L := mul_comm _ _

#print axioms upper_bound
#print axioms purity
end TheEndOfRH.LiteratureRH.Descent.WeilDual
