import MMSMPhysical.TotalAction.Compact.Spine.Pieces

/-!
BX47. Assemble the signed physical interactions and the bottom estimate
for the same frozen family of masks. No time, energy envelope or
eligibility data enter the spatial assumptions.
-/
noncomputable section
open Set
open scoped RealInnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Spatial (d : ℕ) (k : ℝ) (Q : ℕ → H →L[ℝ] H)
    (B : H →ₗ[ℝ] H →ₗ[ℝ] H) (lap : H → H) where
  grad : H → ℝ
  bounds : SpatialBounds d k Q B grad
  nonneg : ∀ f, 0 ≤ grad f
  cancel : ∀ f g, ⟪g, B f g⟫ = 0
  commute : ∀ i f, Q i (lap f) = lap (Q i f)
  diffuse : ∀ f, ⟪f, lap f⟫ = -(grad f ^ 2)
  below : ∀ i f, Q i f = 0 → grad f ≤ frequency k i * ‖f‖
  above : ∀ i f, Q i f = f → frequency k i * ‖f‖ ≤ grad f

variable {d : ℕ} {k ν T : ℝ} {e A R : ℝ → ℝ}
variable {Q : ℕ → H →L[ℝ] H} {B : H →ₗ[ℝ] H →ₗ[ℝ] H} {lap : H → H}

def Spatial.ofBounds {g : H → ℝ} (p : SpatialBounds d k Q B g)
    (nn : ∀ f, 0 ≤ g f) (can : ∀ f h, ⟪h, B f h⟫ = 0)
    (com : ∀ i f, Q i (lap f) = lap (Q i f))
    (diff : ∀ f, ⟪f, lap f⟫ = -(g f ^ 2))
    (lo : ∀ i f, Q i f = 0 → g f ≤ frequency k i * ‖f‖)
    (hi : ∀ i f, Q i f = f → frequency k i * ‖f‖ ≤ g f) :
    Spatial d k Q B lap :=
  ⟨g, p, nn, can, com, diff, lo, hi⟩

theorem Spatial.diffusion (s : Spatial d k Q B lap)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫) (i : ℕ) (u : H) :
    ⟪Q i u, lap u⟫ = -(s.grad (Q i u) ^ 2) := by
  rw [← ho i u (lap u), s.commute, s.diffuse]

theorem Spatial.coercive (s : Spatial d k Q B lap) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫) (i : ℕ) (u : H) :
    frequency k i ^ 2 * ‖Q i u‖ ^ 2 ≤ s.grad (Q i u) ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (frequency_pos hk i).le (norm_nonneg _))
    (s.above i _ (mask_fixed _ (ho i) u)) 2

theorem Spatial.low_pair (s : Spatial d k Q B lap)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫) (j : ℕ) (u : H) :
    ⟪Q (j+1) u, B (u - Q j u) (u - Q j u)⟫ = 0 := by
  have hs := s.bounds.support j _ (mask_residual _ (ho j) u)
  rw [← ho (j+1) u (B (u - Q j u) (u - Q j u)), hs, inner_zero_right]

/-- The measured adjacent band and the strict high part in (117).
All three requested products with v hold for an arbitrary first input. -/
def Spatial.interaction (s : Spatial d k Q B lap)
    (hd : 3 ≤ d) (hv : 0 < ν) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (u F : H) (j : ℕ) {E : ℝ} (he : ‖u‖ ^ 2 ≤ E)
    (hf : F = ν • lap u - B u u) :
    Interaction ν (frequency k (j+1))
      (lowerPart d k E (fun i => ‖Q i u‖ ^ 2) j)
      (Real.sqrt (frequency k (j+1) ^ d * ‖Q j u‖ ^ 2))
      u F (Q j u) (Q (j+1) u) where
  d := d
  dimension := hd
  viscosity := hv.le
  spectrum := s.bounds.spectrum hk ho hn u he j
  B := B
  v := u - Q (j+1) u
  low := u - Q j u
  z := Q j u - Q (j+1) u
  lap := lap u
  grad := 0
  D := s.grad (Q (j+1) u) ^ 2
  cut := (sub_add_cancel _ _).symm
  lowCut := (sub_add_sub_cancel _ _ _).symm
  previous := (sub_add_cancel _ _).symm
  orthogonal := by
    have h := mask_perp _ (ho (j+1)) (Q j u)
    rwa [hn] at h
  equation := by rw [sub_zero, hf]
  transport := s.cancel _ _
  support := s.low_pair ho j u
  pressure := by rw [inner_zero_right]
  diffusion := s.diffusion ho (j+1) u
  coercive := s.coercive hk ho (j+1) u
  bandGrad := s.grad (Q j u - Q (j+1) u)
  bandGrad_nn := s.nonneg _
  bandGrad_le := s.below (j+1) _ (band_kernel ho hn j u)
  productV := by
    intro f _
    have h := s.bounds.second_sum ho hn u f (j+1)
    rw [Finset.sum_range_succ, ← add_assoc] at h
    exact h
  productLow := s.bounds.first_sum ho hn u (Q j u - Q (j+1) u) j

/-- The bottom piece needs no extra support or dyadic assumptions. -/
def Spatial.bottom (s : Spatial d k Q B lap) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (u : H) {E : ℝ} (he : ‖u‖ ^ 2 ≤ E) :
    Bottom d k E u (Q 0 u) (lap u) (B u u) where
  ball := (s.bounds.packet 0 _ (mask_residual _ (ho 0) u)).piece (frequency_pos hk 0).le
  radius := by
    change frequency k 0 = k
    simp [frequency]
  mass := by
    change ‖u - Q 0 u‖ ^ 2 ≤ E
    rw [mask_mass _ (ho 0)]
    exact (sub_le_self _ (sq_nonneg _)).trans he
  D := s.grad (Q 0 u) ^ 2
  diffusion := s.diffusion ho 0 u
  coercive := by simpa [frequency] using s.coercive hk ho 0 u
  low := B u (u - Q 0 u)
  high := B u (Q 0 u)
  split := by rw [← map_add, sub_add_cancel]
  cancel := s.cancel _ _
  product := s.bounds.second 0 u _ (mask_residual _ (ho 0) u)

/-- The window, the spatial masks and the terminal moments use precisely
the same u. The terminal energy never replaces e 0 in the interactions. -/
def Spatial.cutoff (s : Spatial d k Q B lap) (x : Tested H ν T e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (hl : ∀ r, x.lap r = lap (x.u r))
    (hb : ∀ r, x.transport r = B (x.u r) (x.u r))
    (mc : Moments d k (‖x.u T‖ ^ 2) (R T) (fun i => ‖Q i (x.u T)‖ ^ 2)) :
    Cutoff x d k where
  P := Q
  orth := ho
  nested := hn
  atLevel := fun j r hr =>
    s.interaction hd hv hk ho hn (x.u r) (x.F r) j
      (x.energy hv r (Ioo_subset_Icc_self hr)) (by rw [x.equation r hr, hl r, hb r])
  sameDim := fun _ _ _ => rfl
  moments := mc

theorem Spatial.hasBottom (s : Spatial d k Q B lap) (x : Tested H ν T e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) (hk : 0 < k)
    (ho : ∀ i a b, ⟪Q i a, Q i b⟫ = ⟪Q i a, b⟫)
    (hn : ∀ i a, Q (i+1) (Q i a) = Q (i+1) a)
    (hl : ∀ r, x.lap r = lap (x.u r))
    (hb : ∀ r, x.transport r = B (x.u r) (x.u r))
    (mc : Moments d k (‖x.u T‖ ^ 2) (R T) (fun i => ‖Q i (x.u T)‖ ^ 2)) :
    (s.cutoff x hd hv hk ho hn hl hb mc).HasBottom := by
  intro r hr
  change Nonempty (Bottom d k (e 0) (x.u r) (Q 0 (x.u r)) (x.lap r) (x.transport r))
  rw [hl r, hb r]
  exact ⟨s.bottom hk ho _ (x.energy hv r (Ioo_subset_Icc_self hr))⟩

end MMSMPhysical.TotalAction.Realize.R05.Compact
end
