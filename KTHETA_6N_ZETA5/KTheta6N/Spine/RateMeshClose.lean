import KTheta6N.Spine.ActualMesh

/-!
# The actual middle-deficit left-mesh error

The exact two-event interpolation is combined with three monotone mesh
estimates, including the interaction of simultaneous jumps. These lemmas
concern the complete left mesh inside the half interval. They do not prove
the last partial cell, the discrete class-count identification, the rate
limit, or the semantic link to the rational certificate. External native
Lean compilation and axiom auditing remain necessary.
-/

open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace KTheta.RateMeshClose
noncomputable section

/-- The exact four-corner interpolation function. -/
def eventModel (x u : ℝ) : ℝ :=
  let z := ActualDeficit.baseOffset x
  let a := -5 * ActualDeficit.countDirection x
  let b := ActualDeficit.countDirection (8*x)
  let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
  F z + (F (z+a)-F z)*ActualDeficit.realCountEvent x u +
    (F (z+b)-F z)*ActualDeficit.realCountEvent (8*x) u +
    (F (z+a+b)-F (z+a)-F (z+b)+F z)*
      (ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent (8*x) u)

/-- A constant plus two binary events and their interaction has a left-mesh
error bounded by the sum of the absolute three coefficients. -/
theorem event_combination_mesh_error (x y A B C D : ℝ) (p m : ℕ) (hp : 0 < p) :
    |(p:ℝ) * (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
      A + B*ActualDeficit.realCountEvent x u + C*ActualDeficit.realCountEvent y u +
        D*(ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent y u)) -
      ∑ j ∈ Finset.range m,
        (A + B*ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ)) +
          C*ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ)) +
          D*(ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ)) *
            ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ))))| ≤ |B|+|C|+|D| := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hx : IntervalIntegrable (ActualDeficit.realCountEvent x) volume 0 ((m:ℝ)/(p:ℝ)) :=
    (ActualDeficit.real_count_event_monotone x).intervalIntegrable
  have hy : IntervalIntegrable (ActualDeficit.realCountEvent y) volume 0 ((m:ℝ)/(p:ℝ)) :=
    (ActualDeficit.real_count_event_monotone y).intervalIntegrable
  have hxy : IntervalIntegrable (fun u => ActualDeficit.realCountEvent x u *
      ActualDeficit.realCountEvent y u) volume 0 ((m:ℝ)/(p:ℝ)) :=
    (ActualDeficit.real_count_event_product_monotone x y).intervalIntegrable
  let ex : ℝ := (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), ActualDeficit.realCountEvent x u) -
    ∑ j ∈ Finset.range m, ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ))
  let ey : ℝ := (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), ActualDeficit.realCountEvent y u) -
    ∑ j ∈ Finset.range m, ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ))
  let ez : ℝ := (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
      ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent y u) -
    ∑ j ∈ Finset.range m, ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ)) *
      ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ))
  have hex : |ex| ≤ 1 := ActualDeficit.event_mesh_error x p m hp
  have hey : |ey| ≤ 1 := ActualDeficit.event_mesh_error y p m hp
  have hez : |ez| ≤ 1 := ActualDeficit.event_product_mesh_error x y p m hp
  have heq : (p:ℝ) * (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
      A + B*ActualDeficit.realCountEvent x u + C*ActualDeficit.realCountEvent y u +
        D*(ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent y u)) -
      ∑ j ∈ Finset.range m,
        (A + B*ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ)) +
          C*ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ)) +
          D*(ActualDeficit.realCountEvent x ((j:ℝ)/(p:ℝ)) *
            ActualDeficit.realCountEvent y ((j:ℝ)/(p:ℝ)))) = B*ex+C*ey+D*ez := by
    dsimp [ex, ey, ez]
    rw [intervalIntegral.integral_add
        ((intervalIntegrable_const.add (hx.const_mul B)).add (hy.const_mul C)) (hxy.const_mul D),
      intervalIntegral.integral_add (intervalIntegrable_const.add (hx.const_mul B)) (hy.const_mul C),
      intervalIntegral.integral_add intervalIntegrable_const (hx.const_mul B),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hpR.ne'] <;> ring
  rw [heq]
  calc
    |B*ex+C*ey+D*ez| ≤ |B*ex|+|C*ey|+|D*ez| := by
      apply abs_le.mpr
      constructor
      · have hb := le_abs_self (-(B*ex))
        have hc := le_abs_self (-(C*ey))
        have hd := le_abs_self (-(D*ez))
        simp only [abs_neg] at hb hc hd
        linarith
      · linarith [le_abs_self (B*ex), le_abs_self (C*ey), le_abs_self (D*ez)]
    _ ≤ |B|+|C|+|D| := by
      rw [abs_mul, abs_mul, abs_mul]
      nlinarith [abs_nonneg B, abs_nonneg C, abs_nonneg D,
        abs_nonneg ex, abs_nonneg ey, abs_nonneg ez]

/-- The actual ordinary deficit has the four-corner model throughout the
half-open interval; no genericity of thresholds is assumed. -/
theorem eventModel_eq (x u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1/2) :
    (NextProof.Rate.ordinaryDeficit x u : ℝ) = eventModel x u := by
  have h := ActualDeficit.ordinary_deficit_event_interpolation x u hu0 hu
  dsimp only [eventModel] at ⊢
  dsimp only at h
  simpa only [mul_assoc] using h

/-- The exact full-left-mesh error bound for the actual ordinary deficit.
The strict endpoint hypothesis includes the full mesh for every odd prime
with m = p / 2. The bound is stated in terms of the actual four corners. -/
theorem ordinary_left_mesh_error (x : ℝ) (p m : ℕ) (hp : 0 < p)
    (hhalf : 2*m < p) :
    let z := ActualDeficit.baseOffset x
    let a := -5 * ActualDeficit.countDirection x
    let b := ActualDeficit.countDirection (8*x)
    let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
        (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m,
        (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)| ≤
      |F (z+a)-F z| + |F (z+b)-F z| +
        |F (z+a+b)-F (z+a)-F (z+b)+F z| := by
  dsimp only
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hmR : (0:ℝ) ≤ (m:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg m) hpR.le
  have hhalfR : (m:ℝ)/(p:ℝ) < 1/2 := by
    have hcast : (2:ℝ)*(m:ℝ) < (p:ℝ) := by exact_mod_cast hhalf
    apply (div_lt_iff₀ hpR).2
    linarith
  have hi : (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
      (NextProof.Rate.ordinaryDeficit x u : ℝ)) =
      ∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), eventModel x u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hmR] at hu
    exact eventModel_eq x u hu.1 (lt_of_le_of_lt hu.2 hhalfR)
  have hs : (∑ j ∈ Finset.range m,
      (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)) =
      ∑ j ∈ Finset.range m, eventModel x ((j:ℝ)/(p:ℝ)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjR : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast (Nat.le_of_lt hjm)
    have hj0 : 0 ≤ (j:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg j) hpR.le
    have hjhalf : (j:ℝ)/(p:ℝ) < 1/2 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right hjR hpR.le) hhalfR
    exact eventModel_eq x _ hj0 hjhalf
  rw [hi, hs]
  have h := event_combination_mesh_error x (8*x)
    ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℤ) : ℝ)
    (((NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x + -5*ActualDeficit.countDirection x) : ℤ) : ℝ) -
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℤ) : ℝ))
    (((NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x + ActualDeficit.countDirection (8*x)) : ℤ) : ℝ) -
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℤ) : ℝ))
    (((NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x + -5*ActualDeficit.countDirection x + ActualDeficit.countDirection (8*x)) : ℤ) : ℝ) -
      ((NextProof.Rate.progressionDeficit
        (ActualDeficit.baseOffset x + -5*ActualDeficit.countDirection x) : ℤ) : ℝ) -
      ((NextProof.Rate.progressionDeficit
        (ActualDeficit.baseOffset x + ActualDeficit.countDirection (8*x)) : ℤ) : ℝ) +
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℤ) : ℝ)) p m hp
  simpa only [eventModel] using h

/-- Both artificial event values remain in the uniform progression range,
even when a corner cannot actually occur because thresholds coincide. -/
theorem corner_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 108)
    (e f : ℤ) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    0 ≤ NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x - 5*ActualDeficit.countDirection x*e +
        ActualDeficit.countDirection (8*x)*f) ∧
    NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x - 5*ActualDeficit.countDirection x*e +
        ActualDeficit.countDirection (8*x)*f) ≤ 4000000 := by
  have hfloor : (0:ℤ) ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    simpa using hx0
  have h8r : ((⌊8*x⌋ : ℤ) : ℝ) < 864 :=
    lt_of_le_of_lt (Int.floor_le _) (by linarith)
  have h8 : (⌊8*x⌋ : ℤ) ≤ 863 := by
    have ht : (⌊8*x⌋ : ℤ) < 864 := by exact_mod_cast h8r
    omega
  have hdir (y : ℝ) : -1 ≤ ActualDeficit.countDirection y ∧
      ActualDeficit.countDirection y ≤ 1 := by
    unfold ActualDeficit.countDirection
    split_ifs <;> norm_num
  have hc : 0 ≤ 2*(⌊x⌋ : ℤ)+1+ActualDeficit.countDirection x*e := by
    have hh := hdir x
    rcases he with rfl | rfl <;> simp only [mul_zero, mul_one, add_zero] <;> omega
  have hc8 : 2*(⌊8*x⌋ : ℤ)+1+ActualDeficit.countDirection (8*x)*f ≤ 1728 := by
    have hh := hdir (8*x)
    rcases hf with rfl | rfl <;> simp only [mul_zero, mul_one, add_zero] <;> omega
  have hlevel := RateDeficitMesh.level_le x hx
  let d : ℤ := ActualDeficit.baseOffset x - 5*ActualDeficit.countDirection x*e +
    ActualDeficit.countDirection (8*x)*f
  have hd : d ≤ 3671 := by
    dsimp [d, ActualDeficit.baseOffset]
    nlinarith
  exact ⟨RateDeficitMesh.progression_nonneg d,
    Phase5.Rates.ordinary_deficit_uniform d hd⟩

/-- Uniform error on the complete left mesh in the actual prime band.
The constant is deliberately generous, and covers coincident cuts. -/
theorem ordinary_left_mesh_uniform (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 108)
    (p m : ℕ) (hp : 0 < p) (hhalf : 2*m < p) :
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
        (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m,
        (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)| ≤ 16000000 := by
  let z := ActualDeficit.baseOffset x
  let a := -5 * ActualDeficit.countDirection x
  let b := ActualDeficit.countDirection (8*x)
  let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
  have h00 : 0 ≤ F z ∧ F z ≤ 4000000 := by
    have h := corner_bounds x hx0 hx 0 0 (Or.inl rfl) (Or.inl rfl)
    simp only [mul_zero, add_zero, sub_zero] at h
    dsimp [F, z]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h10 : 0 ≤ F (z+a) ∧ F (z+a) ≤ 4000000 := by
    have h := corner_bounds x hx0 hx 1 0 (Or.inr rfl) (Or.inl rfl)
    simp only [mul_one, mul_zero, add_zero] at h
    dsimp [F, z, a]
    simp only [sub_eq_add_neg, neg_mul] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h01 : 0 ≤ F (z+b) ∧ F (z+b) ≤ 4000000 := by
    have h := corner_bounds x hx0 hx 0 1 (Or.inl rfl) (Or.inr rfl)
    simp only [mul_zero, sub_zero, mul_one] at h
    dsimp [F, z, b]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h11 : 0 ≤ F (z+a+b) ∧ F (z+a+b) ≤ 4000000 := by
    have h := corner_bounds x hx0 hx 1 1 (Or.inr rfl) (Or.inr rfl)
    simp only [mul_one] at h
    dsimp [F, z, a, b]
    simp only [sub_eq_add_neg, neg_mul] at h ⊢
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hA : |F (z+a)-F z| ≤ 4000000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hB : |F (z+b)-F z| ≤ 4000000 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hC : |F (z+a+b)-F (z+a)-F (z+b)+F z| ≤ 8000000 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hm := ordinary_left_mesh_error x p m hp hhalf
  dsimp only at hm
  change |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
        (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m,
        (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)| ≤
      |F (z+a)-F z| + |F (z+b)-F z| +
        |F (z+a+b)-F (z+a)-F (z+b)+F z| at hm
  linarith

/-- The model is a corner value for every input, including u = 1/2. -/
theorem eventModel_corner (x u : ℝ) :
    eventModel x u = (NextProof.Rate.progressionDeficit
      (ActualDeficit.baseOffset x - 5*ActualDeficit.countDirection x*
        ActualDeficit.countEvent x u + ActualDeficit.countDirection (8*x)*
          ActualDeficit.countEvent (8*x) u) : ℝ) := by
  have h := ActualDeficit.binary_interpolation
    (fun d : ℤ => (NextProof.Rate.progressionDeficit d : ℝ))
    (ActualDeficit.baseOffset x) (-5*ActualDeficit.countDirection x)
    (ActualDeficit.countDirection (8*x))
    (ActualDeficit.countEvent x u) (ActualDeficit.countEvent (8*x) u)
    (ActualDeficit.count_event_binary x u) (ActualDeficit.count_event_binary (8*x) u)
  simpa only [eventModel, ActualDeficit.real_count_event_eq_cast,
    sub_eq_add_neg, mul_assoc, neg_mul] using h.symm

/-- The uniform corner bound also bounds the model at every endpoint. -/
theorem eventModel_bounds (x u : ℝ) (hx0 : 0 ≤ x) (hx : x < 108) :
    0 ≤ eventModel x u ∧ eventModel x u ≤ 4000000 := by
  rw [eventModel_corner]
  have h := corner_bounds x hx0 hx (ActualDeficit.countEvent x u)
    (ActualDeficit.countEvent (8*x) u)
    (ActualDeficit.count_event_binary x u) (ActualDeficit.count_event_binary (8*x) u)
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

/-- The model is integrable on any compact real interval. -/
theorem eventModel_intervalIntegrable (x u v : ℝ) :
    IntervalIntegrable (eventModel x) volume u v := by
  have hx : IntervalIntegrable (ActualDeficit.realCountEvent x) volume u v :=
    (ActualDeficit.real_count_event_monotone x).intervalIntegrable
  have hy : IntervalIntegrable (ActualDeficit.realCountEvent (8*x)) volume u v :=
    (ActualDeficit.real_count_event_monotone (8*x)).intervalIntegrable
  have hxy : IntervalIntegrable (fun t => ActualDeficit.realCountEvent x t *
      ActualDeficit.realCountEvent (8*x) t) volume u v :=
    (ActualDeficit.real_count_event_product_monotone x (8*x)).intervalIntegrable
  change IntervalIntegrable (fun t =>
    let z := ActualDeficit.baseOffset x
    let a := -5 * ActualDeficit.countDirection x
    let b := ActualDeficit.countDirection (8*x)
    let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
    F z + (F (z+a)-F z)*ActualDeficit.realCountEvent x t +
      (F (z+b)-F z)*ActualDeficit.realCountEvent (8*x) t +
      (F (z+a+b)-F (z+a)-F (z+b)+F z)*
        (ActualDeficit.realCountEvent x t * ActualDeficit.realCountEvent (8*x) t)) volume u v
  try dsimp only
  exact ((intervalIntegrable_const.add (hx.const_mul _)).add (hy.const_mul _)).add
    (hxy.const_mul _)

/-- The full half-interval integral agrees with the model, without requiring
that the two functions agree at the right endpoint. -/
theorem deficit_half_integral_eq_model (x : ℝ) :
    (∫ u in (0:ℝ)..(1/2:ℝ), (NextProof.Rate.ordinaryDeficit x u : ℝ)) =
      ∫ u in (0:ℝ)..(1/2:ℝ), eventModel x u := by
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro u hu
  exact eventModel_eq x u hu.1.le hu.2

/-- Closing the last half-cell increases the certified left-mesh error by at
most two million when 2m < p ≤ 2m+1. -/
theorem ordinary_full_half_left_mesh_uniform (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 108)
    (p m : ℕ) (hp : 0 < p) (hhalf : 2*m < p) (hnext : p ≤ 2*m+1) :
    |(p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
        (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m,
        (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)| ≤ 18000000 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hm0 : (0:ℝ) ≤ (m:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg m) hpR.le
  have hmhalf : (m:ℝ)/(p:ℝ) < 1/2 := by
    have hcast : (2:ℝ)*(m:ℝ) < (p:ℝ) := by exact_mod_cast hhalf
    apply (div_lt_iff₀ hpR).2
    linarith
  have hnextR : (p:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast hnext
  have hsmall : (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)),
      (NextProof.Rate.ordinaryDeficit x u : ℝ)) =
      ∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), eventModel x u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hm0] at hu
    exact eventModel_eq x u hu.1 (lt_of_le_of_lt hu.2 hmhalf)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (eventModel_intervalIntegrable x 0 ((m:ℝ)/(p:ℝ)))
    (eventModel_intervalIntegrable x ((m:ℝ)/(p:ℝ)) (1/2))
  have hnonneg : 0 ≤ ∫ u in ((m:ℝ)/(p:ℝ))..(1/2:ℝ), eventModel x u := by
    apply intervalIntegral.integral_nonneg hmhalf.le
    intro u hu
    exact (eventModel_bounds x u hx0 hx).1
  have hupper : (∫ u in ((m:ℝ)/(p:ℝ))..(1/2:ℝ), eventModel x u) ≤
      (1/2-(m:ℝ)/(p:ℝ))*4000000 := by
    have h := intervalIntegral.integral_mono_on hmhalf.le
      (eventModel_intervalIntegrable x ((m:ℝ)/(p:ℝ)) (1/2))
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (4000000:ℝ)) volume
        ((m:ℝ)/(p:ℝ)) (1/2))
      (fun u hu => (eventModel_bounds x u hx0 hx).2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have htail0 : 0 ≤ (p:ℝ)*(∫ u in ((m:ℝ)/(p:ℝ))..(1/2:ℝ), eventModel x u) :=
    mul_nonneg hpR.le hnonneg
  have htail : (p:ℝ)*(∫ u in ((m:ℝ)/(p:ℝ))..(1/2:ℝ), eventModel x u) ≤ 2000000 := by
    have hmul := mul_le_mul_of_nonneg_left hupper hpR.le
    have hprod : (p:ℝ)*(1/2-(m:ℝ)/(p:ℝ)) = (p:ℝ)/2-(m:ℝ) := by
      field_simp [hpR.ne'] <;> ring
    calc
      _ ≤ (p:ℝ)*((1/2-(m:ℝ)/(p:ℝ))*4000000) := hmul
      _ = ((p:ℝ)/2-(m:ℝ))*4000000 := by rw [← mul_assoc, hprod]
      _ ≤ 2000000 := by linarith
  have hleft := ordinary_left_mesh_uniform x hx0 hx p m hp hhalf
  have hleft' := abs_le.mp hleft
  rw [deficit_half_integral_eq_model]
  have heq : (∫ u in (0:ℝ)..(1/2:ℝ), eventModel x u) =
      (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), eventModel x u) +
      ∫ u in ((m:ℝ)/(p:ℝ))..(1/2:ℝ), eventModel x u := hadj.symm
  rw [heq]
  rw [hsmall] at hleft'
  apply abs_le.mpr
  constructor <;> nlinarith [hleft'.1, hleft'.2]

/-- Right-mesh version used for positive residue representatives. The
endpoint exchange costs at most four million, after the half-cell bound. -/
theorem ordinary_full_half_right_mesh_uniform (x : ℝ) (hx0 : 0 ≤ x) (hx : x < 108)
    (p m : ℕ) (hp : 0 < p) (hhalf : 2*m < p) (hnext : p ≤ 2*m+1) :
    |(p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
        (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m,
        (NextProof.Rate.ordinaryDeficit x (((j+1:ℕ):ℝ)/(p:ℝ)) : ℝ)| ≤ 22000000 := by
  let f : ℕ → ℝ := fun j => (NextProof.Rate.ordinaryDeficit x ((j:ℝ)/(p:ℝ)) : ℝ)
  have hshift : (∑ j ∈ Finset.range m, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range m, f j) + f m := by
    have h := Finset.sum_range_succ' f m
    rw [Finset.sum_range_succ] at h
    simpa only [Nat.succ_eq_add_one, add_comm] using h.symm
  have h0 : 0 ≤ f 0 ∧ f 0 ≤ 4000000 := by
    have h := RateDeficitMesh.ordinary_deficit_bounds x 0 hx0 hx
    dsimp [f]
    simp only [Nat.cast_zero, zero_div]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hm : 0 ≤ f m ∧ f m ≤ 4000000 := by
    have h := RateDeficitMesh.ordinary_deficit_bounds x ((m:ℝ)/(p:ℝ)) hx0 hx
    dsimp [f]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have hl := abs_le.mp (ordinary_full_half_left_mesh_uniform x hx0 hx p m hp hhalf hnext)
  change -(18000000:ℝ) ≤ (p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
      (NextProof.Rate.ordinaryDeficit x u : ℝ)) - ∑ j ∈ Finset.range m, f j ∧
    (p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
      (NextProof.Rate.ordinaryDeficit x u : ℝ)) - ∑ j ∈ Finset.range m, f j ≤ 18000000 at hl
  change |(p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
      (NextProof.Rate.ordinaryDeficit x u : ℝ)) -
      ∑ j ∈ Finset.range m, f (j+1)| ≤ 22000000
  apply abs_le.mpr
  constructor <;> linarith [hl.1, hl.2, h0.1, h0.2, hm.1, hm.2]

/-- The right-mesh estimate at the actual scale n/p for every positive odd
modulus in the middle band. No primality assumption is needed here. -/
theorem ordinary_prime_scale_mesh_uniform (n p : ℕ) (hp : 0 < p)
    (hpodd : p % 2 = 1) (hband : n < 108*p) :
    |(p:ℝ)*(∫ u in (0:ℝ)..(1/2:ℝ),
        (NextProof.Rate.ordinaryDeficit ((n:ℝ)/(p:ℝ)) u : ℝ)) -
      ∑ j ∈ Finset.range (p/2),
        (NextProof.Rate.ordinaryDeficit ((n:ℝ)/(p:ℝ)) (((j+1:ℕ):ℝ)/(p:ℝ)) : ℝ)| ≤
          22000000 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hx0 : 0 ≤ (n:ℝ)/(p:ℝ) := div_nonneg (Nat.cast_nonneg n) hpR.le
  have hx : (n:ℝ)/(p:ℝ) < 108 := by
    have hbandR : (n:ℝ) < 108*(p:ℝ) := by exact_mod_cast hband
    exact (div_lt_iff₀ hpR).2 hbandR
  have hhalf : 2*(p/2) < p := by omega
  have hnext : p ≤ 2*(p/2)+1 := by omega
  exact ordinary_full_half_right_mesh_uniform _ hx0 hx p (p/2) hp hhalf hnext

end
end KTheta.RateMeshClose
