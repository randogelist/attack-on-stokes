import CollatzDeltaOne.BitwiseVisits.Spine.Window
import CollatzDeltaOne.BitwiseVisits.Spine.Tails
import CollatzDeltaOne.BitwiseVisits.Spine.Bitwise

/-! Entry points for the original BitwiseVisits route only.
The witness includes both clock tests supplied by the time saving in (13).
No universal success or density assumption is part of early. -/
namespace CollatzDeltaOne.BitwiseVisits.Projection
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 120000

def oddStart (j : ℕ) := 2*j+1

def early (m : ℕ) : Finset ℕ :=
  (range m).filter (fun j =>
    inside m (oddStart j) ∧
    10141204801825835211973625643004 * m ≤ 22817710804108129226940657696768 * oddStart j ∧
    (∃ k : ℕ, k ≤ deadline m ∧ step^[k] (oddStart j) = 1) ∧
    (∃ k : ℕ, k ≤ deadline (4*m/9) ∧ step^[k] (3*j+2) = 1))

def earlyShell (m : ℕ) : ℝ := ∑ j ∈ early m, 1 / (oddStart j : ℝ)

theorem early_le_shell (m : ℕ) : earlyShell m ≤ shell true m := by
  have hi : Function.Injective oddStart := by
    intro i j h
    unfold oddStart at h
    omega
  have he : earlyShell m = ∑ x ∈ (early m).image oddStart, 1 / (x : ℝ) := by
    rw [Finset.sum_image hi.injOn] <;> rfl
  rw [he]
  unfold shell
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hs,_,ht,_⟩ := mem_filter.mp hj
    have hu := hs.2.2
    have hp : 1 ≤ oddStart j := by unfold oddStart; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,hs,ht⟩
  · intro x _ _
    positivity

theorem early_le_window {n : ℕ} (hn : 4 ≤ n) :
    earlyShell (9*n/4) ≤ window n := by
  have hs : early (9*n/4) ⊆ recent n := by
    intro j hj
    obtain ⟨_,hi,hl,_,k,hk,he⟩ := mem_filter.mp hj
    have hu := hi.2.2
    unfold oddStart at hu hl
    have hcut : cut n ≤ j := by unfold cut; omega
    have ht : deadline (4 * (9*n/4) / 9) ≤ deadline n :=
      clock_mono (by omega) (by omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
      k,hk.trans ht,he⟩,hcut⟩
  unfold earlyShell window
  simp only [oddStart, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)

def shellSupply (a : Supply earlyShell) : Supply (shell true) where
  size := a.size
  terminal := a.terminal
  high := a.high
  contribution := a.contribution
  payment := a.payment
  visit := a.visit
  packing := by
    filter_upwards [a.packing] with n hn
    exact hn.trans (early_le_shell n)

theorem window_lower (a : Supply earlyShell) : Lower window mass.val := by
  intro ε hε
  obtain ⟨b,hb⟩ := eventually_atTop.mp (supply_lower a ε hε)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop (4:ℕ)] with n hn hn'
  exact (hb (9*n/4) (by omega)).trans (early_le_window hn')

theorem main (a : Supply earlyShell) :
    (∀ δ : ℝ, HasDensity δ → ShellUpper true δ 4 →
      centerQuote.val < δ ∧ (1:ℝ) / 2^47237 < δ) ∧
    (∀ δ : ℝ, HasDensity δ → ShellUpper false δ 2 →
      ordinaryQuote.val < δ ∧ (1:ℝ) / 2^47238 < δ) ∧
    fastQuote.val < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop ∧
    (1:ℝ) / 2^47239 < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop :=
  ⟨fun _ hd u => (centered hd (shellSupply a) u).2,
   fun _ hd u => (ordinary hd (shellSupply a) u).2,
   without_limits (window_lower a)⟩

end
end CollatzDeltaOne.BitwiseVisits.Projection
