import Ramanujanse.T3Liouville.WindowApprox.Spine.Advance

/-!
One polynomial transports both the value and the derivative of the
accumulated cost with a terminal polynomial p. All paths use the same test.
-/
noncomputable section
set_option autoImplicit false
open Set
namespace T3Liouville.WA

variable {I : Type}

def Transfers (F : I → Poly I) (q : Poly I) (R t : ℝ) (p a : Poly I) (ε : ℝ) : Prop :=
  ∀ g : Path F q R,
    |g.cost t + p.eval (g.x t) - (g.cost 0 + a.eval (g.x 0))| ≤ ε * g.u ^ 4 ∧
    |(drive F q p).eval (g.x t) - (drive F q a).eval (g.x 0)| ≤ ε * g.u ^ 4

variable {F : I → Poly I} {q p a b : Poly I} {R K h t ε : ℝ}

theorem one_step (hR : 1 ≤ R) (hK : 0 < K)
    (hF : ∀ i, 1 ≤ (F i).order) (hdeg : ∀ i, deg (F i) ≤ 2)
    (hmass : ∀ i, mass R (F i) ≤ K) (hq : 4 ≤ q.order)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : h * K ≤ 1 / 4)
    (hp : 4 ≤ p.order) (hε : 0 < ε) :
    ∃ a : Poly I, 4 ≤ a.order ∧ Transfers F q R h p a ε := by
  let r := drive F q p
  have hr : 4 ≤ r.order := order_drive hF hq hp
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨m, hm, hm'⟩ := small_tail hR hK hdeg hmass h0 hs r hε
  refine ⟨advance F q p h m, order_advance hF hq hp h m, ?_⟩
  intro g
  have hu : 0 ≤ g.u ^ 4 := by positivity
  constructor
  · have hrest := taylor_bound (g.tower p) (g.tower_cont p) (g.tower_deriv p)
      (m+1) (M := mass R (iter F r m) * g.u ^ 4) h0
      (fun s hs' => g.majorant hR0 hF r hr m s hs'.1)
    rw [g.tower_sum p h m] at hrest
    simp only [Path.tower] at hrest
    apply hrest.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (coef_step_le h0 h1 m)
        (mass_nonneg hR0 (iter F r m))).trans hm) hu
  · let f : ℕ → ℝ → ℝ := fun k s => (iter F r k).eval (g.x s)
    have hc : ∀ k, ContinuousOn (f k) (Ici 0) := fun k => g.cont (iter F r k)
    have hd : ∀ k s, 0 < s → HasDerivAt (f k) (f (k+1) s) s :=
      fun k s hs' => g.deriv (iter F r k) s hs'
    have hrest := taylor_bound f hc hd (m+1)
      (M := mass R (iter F r (m+1)) * g.u ^ 4) h0
      (fun s hs' => g.majorant hR0 hF r hr (m+1) s hs'.1)
    rw [advance_drive]
    exact hrest.trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm' hu

private theorem combine {x y z u ε : ℝ}
    (hxy : |x - y| ≤ ε / 2 * u ^ 4) (hyz : |y - z| ≤ ε / 2 * u ^ 4) :
    |x - z| ≤ ε * u ^ 4 := by
  calc
    _ ≤ |x - y| + |y - z| := abs_sub_le x y z
    _ ≤ ε / 2 * u ^ 4 + ε / 2 * u ^ 4 := add_le_add hxy hyz
    _ = _ := by ring

/-- Prepend an interval of length h. The same u works on the shifted path,
so the two errors add without any growth factor. -/
theorem Transfers.prepend (later : Transfers F q R t p b (ε / 2))
    (earlier : Transfers F q R h b a (ε / 2)) (h0 : 0 ≤ h) :
    Transfers F q R (t + h) p a ε := by
  intro g
  have hlate := later (g.shift h h0)
  simp only [Path.shift, zero_add] at hlate
  exact ⟨combine hlate.1 (earlier g).1, combine hlate.2 (earlier g).2⟩

theorem many_steps (hR : 1 ≤ R) (hK : 0 < K)
    (hF : ∀ i, 1 ≤ (F i).order) (hdeg : ∀ i, deg (F i) ≤ 2)
    (hmass : ∀ i, mass R (F i) ≤ K) (hq : 4 ≤ q.order)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hs : h * K ≤ 1 / 4)
    (hp : 4 ≤ p.order) (m : ℕ) (hε : 0 < ε) :
    ∃ a : Poly I, 4 ≤ a.order ∧ Transfers F q R ((m : ℝ) * h) p a ε := by
  induction m generalizing ε with
  | zero =>
    refine ⟨p, hp, ?_⟩
    intro g
    have hu : 0 ≤ ε * g.u ^ 4 := by positivity
    simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
    exact ⟨hu, hu⟩
  | succ m ih =>
    have he := half_pos hε
    obtain ⟨b, hb, hlate⟩ := ih (ε := ε / 2) he
    obtain ⟨a, ha, hearly⟩ := one_step hR hK hF hdeg hmass hq h0 h1 hs hb he
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ⟨a, ha, Transfers.prepend (ε := ε) hlate hearly h0⟩

/-- The order and number of terms may grow with the cutoff and horizon.
The conclusion is uniform over the initial points in a single bounded family. -/
theorem polynomial_window (hR : 1 ≤ R) (hK : 0 < K)
    (hF : ∀ i, 1 ≤ (F i).order) (hdeg : ∀ i, deg (F i) ≤ 2)
    (hmass : ∀ i, mass R (F i) ≤ K) (hq : 4 ≤ q.order)
    (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ p : Poly I, 4 ≤ p.order ∧ ∀ g : Path F q R,
      |p.eval (g.x 0) - (g.cost t - g.cost 0)| ≤ ε * g.u ^ 4 ∧
      |(lie F p).eval (g.x 0) - (q.eval (g.x t) - q.eval (g.x 0))| ≤ ε * g.u ^ 4 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t + 4 * (t * K))
  have hk : 0 ≤ t * K := mul_nonneg ht hK.le
  have hm0 : 0 < (m : ℝ) := by linarith
  let h := t / (m : ℝ)
  have h0 : 0 ≤ h := div_nonneg ht hm0.le
  have h1 : h ≤ 1 := (div_le_iff₀ hm0).mpr (by linarith)
  have hs : h * K ≤ 1 / 4 := by
    unfold h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hm0).mpr (by linarith)
  have hz : 4 ≤ (q.scale 0).order := by rw [Poly.order_scale]; exact hq
  obtain ⟨p, hp, hb⟩ := many_steps hR hK hF hdeg hmass hq h0 h1 hs hz m hε
  have hmh : (m : ℝ) * h = t := mul_div_cancel₀ _ hm0.ne'
  rw [hmh] at hb
  refine ⟨p, hp, ?_⟩
  intro g
  obtain ⟨hv, hd⟩ := hb g
  rw [Poly.eval_scale, zero_mul, add_zero] at hv
  change |(q.eval (g.x t) + (lie F (q.scale 0)).eval (g.x t)) -
      (q.eval (g.x 0) + (lie F p).eval (g.x 0))| ≤ ε * g.u ^ 4 at hd
  rw [eval_lie_scale, zero_mul, add_zero] at hd
  constructor
  · rw [abs_sub_comm, sub_sub]
    exact hv
  · rw [abs_sub_comm, sub_sub]
    exact hd

end T3Liouville.WA
end
