import HilbertXII.Dirichlet.Spine.Examples

/-! BX120. Equation (202), with s=U+V, b=w(u+v), t=√d and x=s*t/2. -/
noncomputable section
namespace HilbertXII.Reductions.Sextic
variable {H : Type*} [Field H] [CharZero H]

def resolvent (x w d : H) : H := 8*x^3 - 6*w*d*x

theorem cubic_sum (U V w b : H) (hw : U*V = w) (hb : U^3 + V^3 = b) :
    (U+V)^3 - 3*w*(U+V) = b := by
  rw [← hw, ← hb]
  ring

theorem identity {x s t w b d : H}
    (hx : x = s*t/2) (hs : s^3 - 3*w*s = b) (ht : t^2 = d) :
    resolvent x w d = (b*d)*t := by
  rw [resolvent, hx, ← ht, ← hs]
  ring

theorem recover {x s t w b d : H}
    (hx : x = s*t/2) (hs : s^3 - 3*w*s = b) (ht : t^2 = d) (hc : b*d ≠ 0) :
    resolvent x w d / (b*d) = t ∧ 2*x/t = s ∧
      (resolvent x w d ^ 2 - (b*d)^2*d) / 64 = 0 := by
  have he := identity hx hs ht
  have ht0 : t ≠ 0 := by
    intro hz
    apply hc
    rw [← ht, hz]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [he, mul_comm (b*d), mul_div_cancel_right₀ _ hc]
  · rw [hx]
    field_simp <;> ring
  · rw [he, mul_pow, ht, sub_self, zero_div]

theorem normal_value {x s t w b d : H}
    (hx : x = s*t/2) (hs : s^3 - 3*w*s = b) (ht : t^2 = d) (hc : b*d ≠ 0) :
    (1+2*x/(resolvent x w d / (b*d)))*(1+resolvent x w d / (b*d))/6 =
      (1+s)*(1+t)/6 := by
  obtain ⟨hr, hq, _⟩ := recover hx hs ht hc
  rw [hr, hq]

variable {K : Type*} [Field K] [Algebra K H]

theorem contains_factors {x s t w b d : H}
    (hx : x = s*t/2) (hs : s^3 - 3*w*s = b) (ht : t^2 = d) (hc : b*d ≠ 0)
    (L : IntermediateField K H) (hw : w ∈ L) (hb : b ∈ L) (hd : d ∈ L) :
    x ∈ L ↔ s ∈ L ∧ t ∈ L := by
  have h2 : (2 : H) ∈ L := by
    rw [show (2 : H) = 1+1 by norm_num]
    exact L.add_mem L.one_mem L.one_mem
  constructor
  · intro hm
    have h6 : (6 : H) ∈ L := by
      rw [show (6 : H) = 2+2+2 by norm_num]
      exact L.add_mem (L.add_mem h2 h2) h2
    have h8 : (8 : H) ∈ L := by
      rw [show (8 : H) = 6+2 by norm_num]
      exact L.add_mem h6 h2
    obtain ⟨hr, hq, _⟩ := recover hx hs ht hc
    have hres : resolvent x w d ∈ L :=
      L.sub_mem (L.mul_mem h8 (_root_.pow_mem hm 3))
        (L.mul_mem (L.mul_mem (L.mul_mem h6 hw) hd) hm)
    have htm : t ∈ L := by rw [← hr]; exact L.div_mem hres (L.mul_mem hb hd)
    exact ⟨by rw [← hq]; exact L.div_mem (L.mul_mem h2 hm) htm, htm⟩
  · rintro ⟨hsm, htm⟩
    rw [hx]
    exact L.div_mem (L.mul_mem hsm htm) h2

/-- The factor data can be supplied in any ambient field. -/
theorem one_seed {x s t w b d : H}
    (hx : x = s*t/2) (hs : s^3 - 3*w*s = b) (ht : t^2 = d) (hc : b*d ≠ 0)
    (hbase : ∀ L : IntermediateField K H, w ∈ L ∧ b ∈ L ∧ d ∈ L) :
    IntermediateField.adjoin K ({x} : Set H) = IntermediateField.adjoin K ({s,t} : Set H) := by
  have he (L : IntermediateField K H) :
      IntermediateField.adjoin K ({x} : Set H) ≤ L ↔
      IntermediateField.adjoin K ({s,t} : Set H) ≤ L := by
    obtain ⟨hw, hb, hd⟩ := hbase L
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.adjoin_le_iff,
      Set.insert_subset_iff, Set.singleton_subset_iff]
    exact contains_factors hx hs ht hc L hw hb hd
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

open Polynomial

/-- Expanded monic form of (203), with b=w(u+v). -/
def polynomial (w b d : K) : K[X] :=
  X^6 + (C (-(3/2)*(w*d))*X^4 + C ((9/16)*(w*d)^2)*X^2 +
    C (-((b*d)^2*d/64)))

theorem polynomial_monic (w b d : K) : (polynomial w b d).Monic := by
  unfold polynomial
  apply monic_X_pow_add
  compute_degree!

theorem polynomial_degree (w b d : K) : (polynomial w b d).natDegree = 6 := by
  unfold polynomial
  compute_degree!

/-- The arithmetic input here is the degree of the two-factor field.
No irreducibility hypothesis is needed. -/
theorem minimal (x s t : H) (w b d : K)
    (hx : x = s*t/2) (hs : s^3 - 3*algebraMap K H w*s = algebraMap K H b)
    (ht : t^2 = algebraMap K H d) (hc : algebraMap K H b * algebraMap K H d ≠ 0)
    (hdeg : Module.finrank K (IntermediateField.adjoin K ({s,t} : Set H)) = 6) :
    polynomial w b d = minpoly K x := by
  have he := one_seed hx hs ht hc (K := K) (fun L =>
    ⟨L.algebraMap_mem w, L.algebraMap_mem b, L.algebraMap_mem d⟩)
  have hz : aeval x (polynomial w b d) = 0 := by
    have hr := (recover hx hs ht hc).2.2
    unfold resolvent at hr
    simp only [polynomial, map_add, map_mul, map_pow, aeval_C, aeval_X, map_div₀,
      map_neg, map_ofNat]
    linear_combination hr
  have hm := polynomial_monic w b d
  have hint : IsIntegral K x := ⟨_, hm, hz⟩
  have hn : (minpoly K x).natDegree = 6 := by
    rw [← IntermediateField.adjoin.finrank hint, he, hdeg]
  apply minpoly.unique_of_degree_le_degree_minpoly K x hm hz
  rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (minpoly.ne_zero hint),
    polynomial_degree, hn]

end HilbertXII.Reductions.Sextic
end
