import CollatzNaturalClock.NaturalClosure.Spine.Scale
import CollatzNaturalClock.NaturalClosure.Spine.Loss

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 1000000

open BX106

/-- This revision no longer asks for Survival or Prefix on the main route.
    Any fixed upper intercept and any finite variation constant suffice. -/
theorem ESTIMATES_OF_VARIATION {B D J : ℕ} (h : Variation B D J) : Estimates := by
  have hc : 13 ≤ BX106e.coarse := by unfold BX106e.coarse; decide
  refine ⟨B,BX106e.coarse,D,J+5,by omega,?_,?_,?_⟩
  · intro k hk
    exact (BX106e.survival B k (by omega)).trans (Nat.mul_le_mul_right _ hc)
  · intro k hk
    exact BX106e.coarse_prefix B k (by omega)
  · intro e m d k hm hd hk hkm
    exact h e m d k (by omega) hd (by omega) hkm

theorem MASS_OF_VARIATION {B D J : ℕ} (h : Variation B D J) : LocalMass :=
  BX106.local_mass (control_of_estimates (ESTIMATES_OF_VARIATION h))

theorem CLOCK_OF_VARIATION {B D J : ℕ} (h : Variation B D J) : RealTarget :=
  FROM_LOCAL_MASS (MASS_OF_VARIATION h)

theorem FINITE_OF_VARIATION {B D J : ℕ} (h : Variation B D J) : FiniteTarget :=
  FINITE_CLOCK_IFF.mpr (CLOCK_OF_VARIATION h)

/-- The sharper 13 in NC16 is optional for both amplified and uniform rows. -/
theorem CLOCK_ONE {J : ℕ} (h : Variation 264 1 J) :
    (∃ M : ℕ, ∀ b : ℕ, ∃ e : ℕ, b ≤ e ∧
      ∀ t : ℕ, BX106f.AtOne (e + t * (2 * 3^(2*(J+256)-1))) M) ∧ RealTarget :=
  ⟨BX106f.LongRun.progression_of_variation h, CLOCK_OF_VARIATION h⟩

theorem CLOCK_UNIFORM {J : ℕ} (h : BX106g.AllVariation J) :
    ∃ A M : ℕ, 1 ≤ A ∧ BX106g.UniformRows A M := by
  let K := J + 64*(4*2^256)
  have hk : J ≤ K := Nat.le_add_right _ _
  have hv : BX106g.AllVariation K := by
    intro e m d k hd hK hm
    exact h e m d k hd (hk.trans hK) hm
  have hb : 64*(4*2^256) ≤ K+1 := (Nat.le_add_left _ J).trans (Nat.le_succ K)
  refine ⟨32*(4*2^256) * 4^(BX106g.period K+5),BX106g.onset K,?_,?_⟩
  · exact Nat.succ_le_of_lt (by positivity)
  · exact BX106g.nc22_coarse hb (BX106e.survival 0) (BX106e.coarse_shifted K) hv

namespace NaturalClosure

open CollatzNaturalClock.BX106b CollatzNaturalClock.BX106d

/-- The outstanding part of NC5. Only large lengths are constrained. -/
def Recurrence (f : ℕ → ℝ) : Prop :=
  (∀ r : ℕ, f r ≤ 1) ∧ ∃ S : ℕ, ∀ r : ℕ, S < r → ∃ s : ℕ, s < r ∧
    Real.log (r:ℝ) ≤ Real.log (s:ℝ) + 3 ∧
    f r ≤ 3 * Real.exp (-16*β*Real.log (r:ℝ)) * f s + 2 * Real.exp (-(r:ℝ)/1000)

/-- The outstanding common realization of the ternary windows. R is
    fixed before taking the large-cut threshold. The same f must bound
    the suffix energy in every one of the retained slices. -/
def Realization (f : ℕ → ℝ) (B : ℕ) : Prop :=
  ∀ R : ℕ, ∃ S : ℕ, ∀ e m d k : ℕ, d ≤ m → S ≤ k → k < m →
    Nonempty (Expansion f R e B m d k)

theorem variation_of_fourier {f : ℕ → ℝ} {B : ℕ}
    (hr : Recurrence f) (hw : Realization f B) :
    ∃ J : ℕ, Variation B 1 J := by
  obtain ⟨hu,S,hs⟩ := hr
  obtain ⟨R,_,hd⟩ := descent_of_split hu hs
  obtain ⟨T,he⟩ := hw R
  obtain ⟨J,_,ha⟩ := analysis_of_expansions (B := B) (S := T) hd he
  exact ⟨J,BX106d.variation ha⟩

theorem CLOCK_OF_FOURIER {f : ℕ → ℝ} {B : ℕ}
    (hr : Recurrence f) (hw : Realization f B) :
    LocalMass ∧ FiniteTarget ∧ RealTarget := by
  obtain ⟨_,hv⟩ := variation_of_fourier hr hw
  exact ⟨MASS_OF_VARIATION hv,FINITE_OF_VARIATION hv,CLOCK_OF_VARIATION hv⟩

/-- Choose the anchor using only the initial cut. The choice never
    sees the later row length, displacement or budget. -/
noncomputable def anchor (K : ℕ) (hk : 256 ≤ K) : ℕ :=
  Classical.choose (BX106f.seed_exists hk)

theorem anchor_seed (K : ℕ) (hk : 256 ≤ K) : BX106f.Seed K (anchor K hk) :=
  Classical.choose_spec (BX106f.seed_exists hk)

/-- One sufficient premise for just the selected anchor. -/
theorem CLOCK_OF_LOSS {K : ℕ} (hk : 256 ≤ K)
    (h : BX106f.LossBudget K (anchor K hk)) : RealTarget :=
  BX106f.frozen_of_budget (anchor_seed K hk) h

end NaturalClosure
end CollatzNaturalClock
