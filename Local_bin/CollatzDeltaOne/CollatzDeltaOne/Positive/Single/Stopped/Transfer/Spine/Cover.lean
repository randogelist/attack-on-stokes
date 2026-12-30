import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Rows

/-!
A law with normalized collision probability below two has full
two-fold sumset. Apply the result separately in each exponent block.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem two_draws {m : ℕ} [NeZero m] (p : ZMod m → ℝ)
    (h₁ : ∑ u, p u = 1) (h₂ : (m:ℝ) * (∑ u, p u ^ 2) < 2) (z : ℕ) :
    ∃ u v : ZMod m, p u ≠ 0 ∧ p v ≠ 0 ∧ u.val + v.val ≡ z [MOD m] := by
  let r : ZMod m ≃ ZMod m :=
    ⟨fun u => z-u,fun u => z-u,fun u => sub_sub_cancel _ _,fun u => sub_sub_cancel _ _⟩
  let f (u : ZMod m) := p u + p (r u)
  have he : ∑ u, f u = 2 := by
    unfold f
    rw [sum_add_distrib,Equiv.sum_comp r p,h₁]
    norm_num
  have hh : (∑ u, f u)^2 ≤ (m:ℝ) * (∑ u, f u ^ 2) := by
    simpa [ZMod.card] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod m => (1:ℝ)) f
  by_contra ht
  have hzero (u : ZMod m) : p u * p (r u) = 0 := by
    by_contra hn
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hn
    apply ht
    refine ⟨u,r u,hu,hv,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    change u + ((z : ZMod m) - u) = (z : ZMod m)
    abel
  have hs : ∑ u, f u ^ 2 = (∑ u, p u ^ 2) + (∑ u, p u ^ 2) := by
    calc
      _ = ∑ u, (p u ^ 2 + p (r u) ^ 2) := by
        refine sum_congr rfl fun u _ => ?_
        unfold f
        linarith only [hzero u]
      _ = _ := by
        rw [sum_add_distrib]
        exact congrArg (fun x : ℝ => (∑ u, p u ^ 2) + x) (Equiv.sum_comp r (fun u => p u ^ 2))
  rw [he,hs] at hh
  linarith only [hh,h₂]

/-- A row of disjoint exponent groups encoding two independent outputs.
The first exponent of the row is deliberately left free. -/
def RowLaw (N J b H i : ℕ) : Prop :=
  ∃ (p : ZMod (3^b) → ℝ) (base : ℕ),
    (∑ u, p u) = 1 ∧ ((3^b : ℕ) : ℝ) * (∑ u, p u ^ 2) < 2 ∧
    ∀ u v : ZMod (3^b), p u ≠ 0 → p v ≠ 0 → ∃ f : ℕ → ℕ,
      (∀ k < J-1, bottom N J H i ≤ f k ∧ f k < reserved N J H i) ∧
      (∀ k l : ℕ, k < l → l < J-1 → f l < f k) ∧
      contribution J i f ≡ base + 3^(N*J+i*b)*(u.val+v.val) [MOD 3^(N*J+(i+1)*b)]

theorem row_of_law {N J b H i : ℕ} (h : RowLaw N J b H i) :
    ∃ g, Row N J b H i g := by
  obtain ⟨p,base,hp,hc,hr⟩ := h
  have hex (z : ℕ) : ∃ f : ℕ → ℕ,
      (∀ k < J-1, bottom N J H i ≤ f k ∧ f k < reserved N J H i) ∧
      (∀ k l : ℕ, k < l → l < J-1 → f l < f k) ∧
      contribution J i f ≡ base + 3^(N*J+i*b)*z [MOD 3^(N*J+(i+1)*b)] := by
    obtain ⟨u,v,hu,hv,he⟩ := two_draws p hp hc z
    obtain ⟨f,hf,hg,ha⟩ := hr u v hu hv
    have hh := (he.mul_left' (3^(N*J+i*b))).add_left base
    rw [← pow_add, Nat.add_assoc (N*J), ← Nat.succ_mul i b] at hh
    exact ⟨f,hf,hg,ha.trans hh⟩
  choose g hg using hex
  refine ⟨g,fun u => (hg u).1,fun u => (hg u).2.1,?_⟩
  intro z
  have h₀ := (hg 0).2.2
  rw [Nat.mul_zero, Nat.add_zero] at h₀
  exact ⟨z, (hg z).2.2.trans (h₀.symm.add_right _)⟩

def Laws : Prop := ∀ i < groups, RowLaw groups width digits (2*L) i

theorem cover (h : Laws) : GoodPaths.Schedule.WordCover Q (Q*L) :=
  short_cover (layout (fun i hi => row_of_law (h i hi)))

#print axioms two_draws
#print axioms cover

end CollatzDeltaOne.Positive.Single.Steering
end
