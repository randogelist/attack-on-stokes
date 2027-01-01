/- Adapted from Level.Descent.Density.Ordinary by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Limit

/-! The ordinary Collatz map, including both operations in an odd shortcut. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Filter Topology CollatzPosDens.Level.FixedTime CollatzLocal.Slide
open scoped Classical

def Visits (G : ℕ → Prop) (x : ℕ) := ∃ t : ℕ, G (collatz^[t] x)
def Below (x : ℕ) := Visits (fun y => 0 < y ∧ y < 2 ^ 640) x
def Settles (x : ℕ) := Visits (fun y => y = 1) x

variable {G F : ℕ → Prop} {p : ℝ} {x : ℕ}

theorem visit_prev (h : Visits G (collatz x)) : Visits G x := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t+1,by rwa [Function.iterate_succ_apply]⟩

theorem visit_next (hn : ¬G x) (h : Visits G x) : Visits G (collatz x) := by
  obtain ⟨_|t,ht⟩ := h
  · exact False.elim (hn ht)
  exact ⟨t,by rwa [Function.iterate_succ_apply] at ht⟩

theorem two_steps (h : x % 2 ≠ 0) : collatz (collatz x) = tmap x := by
  have e : collatz x = 3*x+1 := by rw [collatz,ite_eq_right h]
  rw [e,collatz,ite_eq_left (by omega),tmap,ite_eq_right h]

theorem visit_short (h : Visits G (tmap x)) : Visits G x := by
  by_cases he : x % 2 = 0
  · apply visit_prev
    rwa [show collatz x = tmap x by simp [collatz,tmap,he]]
  · exact visit_prev (visit_prev (by rwa [two_steps he]))

theorem visit_from (t : ℕ) (h : Visits G (advance x t)) : Visits G x := by
  induction t with
  | zero => exact h
  | succ t ih =>
    apply ih
    exact visit_short (x := advance x t) (by
      simpa only [advance,Function.iterate_succ_apply'] using h)

theorem stable_visit (hg : ∀ y : ℕ, 2^640 ≤ y → ¬G y) : Stable (Visits G) := by
  intro x hx
  refine ⟨visit_short,fun h => ?_⟩
  have ht := visit_next (hg x hx) h
  by_cases he : x % 2 = 0
  · rwa [show tmap x = collatz x by simp [tmap,collatz,he]]
  rw [← two_steps he]
  exact visit_next (hg _ (by rw [collatz,ite_eq_right he]; omega)) ht

theorem Stable.neg (hf : Stable F) : Stable (fun x => ¬ F x) :=
  fun x hx => not_congr (hf x hx)

theorem complement_limit (ht : Tendsto (average (fun x => ¬F x)) atTop (𝓝 p)) :
    Tendsto (average F) atTop (𝓝 (1-p)) := by
  have he (i : ℕ) : lamp F i + lamp (fun x => ¬F x) i = 1 := by
    by_cases h : F i <;> simp [lamp,h]
  refine (tendsto_const_nhds.sub ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h : tally F n + tally (fun x => ¬F x) n = (n:ℝ) := by
    rw [tally,tally,← sum_add_distrib]
    simp [he]
  change 1 - average _ n = average F n
  apply mul_right_cancel₀ (by positivity : (n:ℝ) ≠ 0)
  rw [sub_mul,one_mul,average_mul,average_mul]
  linarith

theorem stable_below : Stable Below :=
  stable_visit (G := fun y => 0 < y ∧ y < 2^640) (by intro y hy; omega)

theorem stable_settles : Stable Settles :=
  stable_visit (G := fun y => y = 1) (by
    intro y hy
    exact (lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^640) hy).ne')

theorem avoid_bound : BandCost (fun x => ¬Below x) 9.146345 := by
  intro S h
  apply physical
  intro x hx
  obtain ⟨ho,hl,hu,hf⟩ := h x hx
  refine ⟨ho,hl,hu,fun t => ?_⟩
  by_contra! ht
  have hp : 0 < advance x t := by
    by_contra! hz
    have hh := reach_lo x t
    rw [show advance x t = 0 by omega, mul_zero] at hh
    exact (not_lt_of_ge hh) (lt_of_lt_of_le (by positivity) hl)
  exact hf (visit_from (G := fun y => 0 < y ∧ y < 2^640) t ⟨0,hp,ht⟩)

theorem below_density :
    ∃ p : ℝ, 0.9971 < p ∧ Tendsto (average Below) atTop (𝓝 p) := by
  obtain ⟨q,ht⟩ := stable_density stable_below.neg
  refine ⟨1-q,?_,complement_limit ht⟩
  have hh := density_budget stable_below.neg ht avoid_bound
  by_contra! hc
  nlinarith only [hc,hh,kappa_lower]

end CollatzLocal.Descent
end
