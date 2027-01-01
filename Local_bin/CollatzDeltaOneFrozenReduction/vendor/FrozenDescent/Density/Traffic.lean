/- Adapted from Level.Descent.Density.Traffic by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Span

/-! How much weight can arrive at a specified small exceptional set? -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {z : ℕ} {S V : Finset ℕ}

/-- Group by the elapsed time, with no assumption on the time of the eventual minimum. -/
theorem pin_all (hz : 128 ≤ z)
    (h : ∀ x ∈ S, ∃ t < 2230000, Pinned z t x) :
    harm S ≤ 28142600000 * (rate z / z) := by
  classical
  choose! t ht hv using h
  have hi (x : ℕ) (hx : x ∈ S) : t x ∈ range 2230000 := mem_range.mpr (ht x hx)
  have hle (i : ℕ) (_ : i ∈ range 2230000) :
      harm (S.filter fun x => t x = i) ≤ 12620 * (rate z / z) := by
    apply pin_time (t := i) hz
    intro x hx
    obtain ⟨hm,rfl⟩ := mem_filter.mp hx
    exact hv x hm
  refine (harm_total _ hi hle).trans_eq ?_
  rw [card_range]
  push_cast
  ring

def Cut (x z : ℕ) : Prop :=
  128 ≤ z ∧ Shape z ∧ ∃ t < 2230000, advance x t = z ∧ Pinned z t x

theorem find_cut {x : ℕ} (ho : Odd x) (hp : 2 ^ 218000 ≤ x) (hu : x < 2 ^ 238000)
    (hl : ∀ i, 128 ≤ advance x i) : ∃ z, Cut x z := by
  obtain ⟨t,ht,hz,hg,hx⟩ := find_shape hu hl
  exact ⟨_, hl t, hz, t, ht, rfl, ho, hp, hu, hg, gain_le _ _, hx⟩

theorem lump {Z : Finset ℕ} {c : ℝ} (f : ℕ → ℕ)
    (hz : ∀ z ∈ Z, 128 ≤ z ∧ rate z = c)
    (h : ∀ x ∈ S, f x ∈ Z ∧ Cut x (f x)) :
    harm S ≤ (28142600000 * c) * harm Z := by
  rw [harm_groups f (U := Z) (fun _ hx => (h _ hx).1)]
  conv => rhs; rw [harm, mul_sum]
  refine sum_le_sum fun z hze => ?_
  obtain ⟨hz0,he⟩ := hz z hze
  refine (pin_all hz0 ?_).trans_eq (by rw [he]; ring)
  intro x hx
  obtain ⟨h1,rfl⟩ := mem_filter.mp hx
  obtain ⟨t,ht,_,hv⟩ := (h x h1).2.2.2
  exact ⟨t,ht,hv⟩

theorem lump_high (f : ℕ → ℕ)
    (h : ∀ x ∈ S, 2 ^ 640 ≤ f x ∧ Cut x (f x)) :
    harm S ≤ 9.146345 := by
  have hQ (z : ℕ) (hz : z ∈ S.image f) : 2 ^ 640 ≤ z ∧ Shape z := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨(h x hx).1, (h x hx).2.2.1⟩
  have priceZ := shape_price hQ
  have ra (z : ℕ) (hz : z ∈ S.image f) : 128 ≤ z ∧ rate z = 25 :=
    ⟨(show 128 ≤ 2 ^ 640 by decide +kernel).trans (hQ z hz).1, ite_eq_left (hQ z hz).1⟩
  apply le_trans (lump f ra (fun x hx => ⟨mem_image_of_mem _ hx,(h x hx).2⟩))
  linarith

end CollatzLocal.Descent
end
