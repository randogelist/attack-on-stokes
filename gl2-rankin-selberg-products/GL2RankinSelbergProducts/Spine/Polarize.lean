import GL2WienerIkehara.Applications

/-! Recover a mixed factor from the three square series on the same row space. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Boundary GL2PairingData Filter
open scoped Topology

variable {V : Type*} {R : Places V} {f g : V × ℕ → ℝ}

/-- The two orientations of a mixed product have exactly the same coefficients. -/
def flipFactor {m : ℕ} (C : Factor R f g m) : Factor R g f m where
  H := C.H
  order := C.order
  expansion := by
    have h : grouped R g f = grouped R f g := by
      funext n
      unfold grouped
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (g i) (f i)]
    rw [h]
    exact C.expansion
  origin := C.origin
  other := C.other

private theorem cancel_poles {A B P : ℂ → ℂ} {t a b : ℝ}
    (ha : PoleAt A t a) (hb : PoleAt B t b) (hp : PoleAt P t (a + b)) :
    PoleAt (fun z => (2 : ℂ)⁻¹ * (P z - A z - B z)) t 0 := by
  obtain ⟨u, hu, eu⟩ := ha
  obtain ⟨v, hv, ev⟩ := hb
  obtain ⟨w, hw, ew⟩ := hp
  have hc : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)⁻¹) (edge t) := analyticAt_const
  refine ⟨fun z => (2 : ℂ)⁻¹ * (w z - u z - v z), hc.mul ((hw.sub hu).sub hv), ?_⟩
  filter_upwards [eu, ev, ew] with z hA hB hP
  intro hz
  rw [hP hz, hA hz, hB hz, Complex.ofReal_add, Complex.ofReal_zero]
  simp only [div_eq_mul_inv]
  ring

/-- Polarization on the exact grouped series. The residue at one cancels
because the sum has residue two and each summand has residue one. -/
theorem polarize (A : Record R f 1) (B : Record R g 1) (P : Record R (f + g) 2)
    (ha : ∀ t : ℝ, t ≠ 0 → A.order t = 0)
    (hb : ∀ t : ℝ, t ≠ 0 → B.order t = 0)
    (hp : ∀ t : ℝ, t ≠ 0 → P.order t = 0) :
    Nonempty (Factor R f g 0) := by
  refine ⟨{
    H := fun z => (2 : ℂ)⁻¹ * (P.H z - A.H z - B.H z)
    order := fun _ => 0
    expansion := ?_
    origin := ?_
    other := ?_ }⟩
  · intro s hs
    refine ((((P.expansion s hs).sub (A.expansion s hs)).sub
      (B.expansion s hs)).mul_left ((2 : ℂ)⁻¹)).congr_fun ?_
    intro n
    simp only [grouped_add, Complex.ofReal_add]
    ring
  · rw [Nat.cast_zero]
    apply cancel_poles A.origin B.origin
    rw [show ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
    exact P.origin
  · intro t ht
    have a : PoleAt A.H t 0 := by
      simpa only [ha t ht, Nat.cast_zero, neg_zero] using A.other t ht
    have b : PoleAt B.H t 0 := by
      simpa only [hb t ht, Nat.cast_zero, neg_zero] using B.other t ht
    have p : PoleAt P.H t (0 + 0) := by
      simpa only [hp t ht, Nat.cast_zero, neg_zero, add_zero] using P.other t ht
    simpa only [Nat.cast_zero, neg_zero] using cancel_poles a b p

end GL2RankinSelbergProducts
end
