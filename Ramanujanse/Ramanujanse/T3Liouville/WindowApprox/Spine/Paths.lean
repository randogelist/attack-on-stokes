import Ramanujanse.T3Liouville.WindowApprox.Spine.Radius

/-!
Only scalar differentiation along each trajectory is needed.
The same amplitude u controls the whole orbit, even after a time shift.
-/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace T3Liouville.WA

variable {I : Type}

structure Path (F : I → Poly I) (q : Poly I) (R : ℝ) where
  x : ℝ → I → ℝ
  cost : ℝ → ℝ
  u : ℝ
  u0 : 0 ≤ u
  u1 : u ≤ 1
  bound : ∀ t : ℝ, 0 ≤ t → ∀ i, |x t i| ≤ R * u
  cx : ∀ i, ContinuousOn (fun t => x t i) (Ici 0)
  dx : ∀ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun s => x s i) ((F i).eval (x t)) t
  cc : ContinuousOn cost (Ici 0)
  dc : ∀ t : ℝ, 0 < t → HasDerivAt cost (q.eval (x t)) t

variable {F : I → Poly I} {q : Poly I} {R : ℝ}

private theorem translate_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    {h : ℝ} (hh : 0 ≤ h) :
    ContinuousOn (fun t => f (t + h)) (Ici 0) :=
  hf.comp (f := fun t : ℝ => t + h) (continuous_id.add continuous_const).continuousOn
    (fun _ ht => add_nonneg ht hh)

private theorem translate_deriv {f : ℝ → ℝ} {a t h : ℝ}
    (hf : HasDerivAt f a (t + h)) :
    HasDerivAt (fun s => f (s + h)) a t := by
  have hd : HasDerivAt (fun s : ℝ => s + h) 1 t := (hasDerivAt_id' t).add_const h
  simpa only [Function.comp_def, mul_one] using hf.comp t hd

def Path.shift (g : Path F q R) (h : ℝ) (hh : 0 ≤ h) : Path F q R where
  x := fun t => g.x (t + h)
  cost := fun t => g.cost (t + h)
  u := g.u
  u0 := g.u0
  u1 := g.u1
  bound := fun t ht => g.bound (t + h) (add_nonneg ht hh)
  cx := fun i => translate_cont (g.cx i) hh
  dx := fun t ht i => translate_deriv (t := t) (h := h)
    (g.dx (t + h) (add_pos_of_pos_of_nonneg ht hh) i)
  cc := translate_cont g.cc hh
  dc := fun t ht => translate_deriv (t := t) (h := h)
    (g.dc (t + h) (add_pos_of_pos_of_nonneg ht hh))

theorem Path.cont (g : Path F q R) (p : Poly I) :
    ContinuousOn (fun t => p.eval (g.x t)) (Ici 0) := by
  intro t ht
  exact p.eval_tendsto (u := g.x) (x := g.x t) (l := 𝓝[Ici (0 : ℝ)] t)
    (fun i => g.cx i t ht)

theorem Path.deriv (g : Path F q R) (p : Poly I) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => p.eval (g.x s)) ((lie F p).eval (g.x t)) t := by
  rw [eval_lie]
  exact p.chain (u := g.x) (g.dx t ht)

theorem Path.majorant (g : Path F q R) (hR : 0 ≤ R) (hF : ∀ i, 1 ≤ (F i).order)
    (p : Poly I) (hp : 4 ≤ p.order) (k : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    |(iter F p k).eval (g.x s)| ≤ mass R (iter F p k) * g.u ^ 4 :=
  eval_four hR g.u0 g.u1 _ (hp.trans (order_iter hF p k)) _ (g.bound s hs)

end T3Liouville.WA
end
