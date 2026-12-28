import GL2WienerIkehara.Applications

/-! The two adjoint squares are consequences of the three products against 1.
No zero-free-line assumption is used in this step. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Boundary GL2PairingData

variable {V : Type*} {R : Places V} {u w : V × ℕ → ℝ}

theorem square_grouped (R : Places V) (rel : ∀ a, u a * u a = 1 + u a + w a) (n : ℕ) :
    grouped R u u n = grouped R (fun _ => 1) (fun _ => 1) n +
      grouped R (fun _ => 1) u n + grouped R (fun _ => 1) w n := by
  unfold grouped
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rel i]
  ring

/-- The order on the right is a sum, so even the weak signed pole data suffice. -/
def squareFactor (rel : ∀ a, u a * u a = 1 + u a + w a)
    (A : Record R (fun _ => 1) 1) (B : Factor R (fun _ => 1) u 0)
    (C : Factor R (fun _ => 1) w 0) : Record R u 1 where
  H := fun z => A.H z + B.H z + C.H z
  order := fun t => A.order t + B.order t + C.order t
  expansion := by
    intro z hz
    refine (((A.expansion z hz).add (B.expansion z hz)).add (C.expansion z hz)).congr_fun ?_
    intro n
    rw [square_grouped R rel]
    simp only [Complex.ofReal_add]
    ring
  origin := by
    simpa only [Nat.cast_zero, add_zero] using pole_add (pole_add A.origin B.origin) C.origin
  other := by
    intro t ht
    have h := pole_add (pole_add (A.other t ht) (B.other t ht)) (C.other t ht)
    have e : -((A.order t + B.order t + C.order t : ℕ) : ℝ) =
        -(A.order t : ℝ) + -(B.order t : ℝ) + -(C.order t : ℝ) := by
      push_cast
      ring
    rw [e]
    exact h

theorem row_square (t : ℝ) : adj t * adj t = 1 + adj t + fourth t := by
  unfold adj fourth
  ring

end GL2RankinSelbergProducts
end
