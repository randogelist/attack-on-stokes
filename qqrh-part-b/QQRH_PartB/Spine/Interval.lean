import QQRH_PartB.Spine.Enclosure

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter Topology

def Ends (a : ℕ → Bounds) (x : ℝ) : Prop :=
  Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 x)

variable {a b : Bounds} {x y : ℝ} {f g : ℕ → Option Bounds}

theorem pointTracks (q : ℚ) : Tracks (fun _ => some (point q)) (q : ℝ) := by
  constructor
  · intro l _ c hc
    cases hc
    exact ⟨le_rfl, le_rfl⟩
  · exact ⟨fun _ => point q, Eventually.of_forall fun _ => rfl,
      tendsto_const_nhds, tendsto_const_nhds⟩

theorem Tracks.lift (hx : Tracks f x)
    (F : ℕ → Bounds → Option Bounds)
    (hs : ∀ l, 0 < l → ∀ u v, Encloses u x → F l u = some v → Encloses v y)
    (hc : ∀ u, Ends u x → ∃ v : ℕ → Bounds,
      (∀ᶠ l in atTop, F l (u l) = some (v l)) ∧ Ends v y) :
    Tracks (fun l => (f l).bind (F l)) y := by
  constructor
  · intro l hl z hz
    cases he : f l with
    | none => simp [he] at hz
    | some u => exact hs l hl u z (hx.sound l hl u he) (by simpa [he] using hz)
  · obtain ⟨u, hu, ht⟩ := hx.converges
    obtain ⟨v, hv, he⟩ := hc u ht
    refine ⟨v, ?_, he⟩
    filter_upwards [hu, hv] with l h₁ h₂
    simpa [h₁] using h₂

theorem Tracks.combine (hx : Tracks f x) (hy : Tracks g y) {z : ℝ}
    (F : Bounds → Bounds → Bounds)
    (hs : ∀ u v, Encloses u x → Encloses v y → Encloses (F u v) z)
    (hc : ∀ u v, Ends u x → Ends v y → Ends (fun l => F (u l) (v l)) z) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (F u v)) z := by
  constructor
  · intro l hl w hw
    cases hu : f l with
    | none => simp [hu] at hw
    | some u =>
      cases hv : g l with
      | none => simp [hu, hv] at hw
      | some v =>
        have e : F u v = w := by simpa [hu, hv] using hw
        rw [← e]
        exact hs _ _ (hx.sound l hl u hu) (hy.sound l hl v hv)
  · obtain ⟨u, hu, htu⟩ := hx.converges
    obtain ⟨v, hv, htv⟩ := hy.converges
    refine ⟨fun l => F (u l) (v l), ?_, hc u v htu htv⟩
    filter_upwards [hu, hv] with l h₁ h₂
    simp [h₁, h₂]

theorem Tracks.sub (hx : Tracks f x) (hy : Tracks g y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (Enclosure.sub u v)) (x - y) := by
  refine hx.combine hy Enclosure.sub ?_ ?_
  · intro u v hu hv
    simp only [Encloses, Enclosure.sub, add, neg, Rat.cast_add, Rat.cast_neg]
    exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  · intro u v hu hv
    simp only [Ends, Enclosure.sub, add, neg, Rat.cast_add, Rat.cast_neg, sub_eq_add_neg]
    exact ⟨hu.1.add hv.2.neg, hu.2.add hv.1.neg⟩

theorem Tracks.neg (hx : Tracks f x) :
    Tracks (fun l => (f l).bind (fun u => some (Enclosure.neg u))) (-x) := by
  refine hx.lift (fun _ u => some (Enclosure.neg u)) ?_ ?_
  · intro l _ u v hu hv
    cases hv
    simp only [Encloses, Enclosure.neg, Rat.cast_neg]
    exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  · intro u hu
    refine ⟨fun l => Enclosure.neg (u l), Eventually.of_forall fun _ => rfl, ?_⟩
    simp only [Ends, Enclosure.neg, Rat.cast_neg]
    exact ⟨hu.2.neg, hu.1.neg⟩

private theorem factor_bounds {l u r : ℝ} (hl : l ≤ r) (hu : r ≤ u) (t : ℝ) :
    min (l * t) (u * t) ≤ r * t ∧ r * t ≤ max (l * t) (u * t) := by
  rcases le_total 0 t with ht | ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl ht),
      (mul_le_mul_of_nonneg_right hu ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu ht),
      (mul_le_mul_of_nonpos_right hl ht).trans (le_max_left _ _)⟩

theorem Encloses.mul (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (Enclosure.mul a b) (x * y) := by
  have hw := factor_bounds ha.1 ha.2 y
  have hl := factor_bounds hb.1 hb.2 (a.lo : ℝ)
  have hu := factor_bounds hb.1 hb.2 (a.hi : ℝ)
  rw [mul_comm (b.lo : ℝ) (a.lo : ℝ), mul_comm (b.hi : ℝ) (a.lo : ℝ),
    mul_comm y (a.lo : ℝ)] at hl
  rw [mul_comm (b.lo : ℝ) (a.hi : ℝ), mul_comm (b.hi : ℝ) (a.hi : ℝ),
    mul_comm y (a.hi : ℝ)] at hu
  simp only [Encloses, Enclosure.mul, Rat.cast_mul, Rat.cast_min, Rat.cast_max]
  exact ⟨(min_le_min hl.1 hu.1).trans hw.1, hw.2.trans (max_le_max hl.2 hu.2)⟩

theorem Ends.mul {u v : ℕ → Bounds} (ha : Ends u x) (hb : Ends v y) :
    Ends (fun l => Enclosure.mul (u l) (v l)) (x * y) := by
  have w := ha.1.mul hb.1
  have r := ha.1.mul hb.2
  have s := ha.2.mul hb.1
  have t := ha.2.mul hb.2
  simp only [Ends, Enclosure.mul, Rat.cast_mul, Rat.cast_min, Rat.cast_max]
  constructor
  · simpa using (w.min r).min (s.min t)
  · simpa using (w.max r).max (s.max t)

theorem Tracks.mul (hx : Tracks f x) (hy : Tracks g y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      some (Enclosure.mul u v)) (x * y) :=
  hx.combine hy Enclosure.mul (fun _ _ ha hb => ha.mul hb) (fun _ _ ha hb => ha.mul hb)

theorem divide_sound (ha : Encloses a x) (hb : Encloses b y)
    {c : Bounds} (hc : divide a b = some c) : Encloses c (x / y) := by
  unfold divide at hc
  split at hc
  next h =>
    cases hc
    have h' : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast h
    have hi : Encloses ⟨1 / b.hi, 1 / b.lo⟩ (1 / y) := by
      simp only [Encloses, Rat.cast_div, Rat.cast_one]
      exact ⟨one_div_le_one_div_of_le (h'.trans_le hb.1) hb.2,
        one_div_le_one_div_of_le h' hb.1⟩
    simpa only [div_eq_mul_inv, one_mul] using ha.mul hi
  next => contradiction

theorem divide_limit {u v : ℕ → Bounds} (hu : Ends u x) (hv : Ends v y) (hy : 0 < y) :
    ∃ w : ℕ → Bounds, (∀ᶠ l in atTop, divide (u l) (v l) = some (w l)) ∧ Ends w (x / y) := by
  let r : ℕ → Bounds := fun l => ⟨1 / (v l).hi, 1 / (v l).lo⟩
  have hr : Ends r (1 / y) := by
    simp only [Ends, r, Rat.cast_div, Rat.cast_one]
    exact ⟨tendsto_const_nhds.div hv.2 hy.ne', tendsto_const_nhds.div hv.1 hy.ne'⟩
  refine ⟨fun l => mul (u l) (r l), ?_, ?_⟩
  · filter_upwards [hv.1.eventually (lt_mem_nhds hy)] with l hl
    have hq : 0 < (v l).lo := by exact_mod_cast (show 0 < ((v l).lo : ℝ) from hl)
    simp [divide, hq, r]
  · simpa only [div_eq_mul_inv, one_mul] using hu.mul hr

theorem Tracks.div (hx : Tracks f x) (hy : Tracks g y) (hy' : 0 < y) :
    Tracks (fun l => do
      let u ← f l
      let v ← g l
      divide u v) (x / y) := by
  constructor
  · intro l hl w hw
    cases hu : f l with
    | none => simp [hu] at hw
    | some u =>
      cases hv : g l with
      | none => simp [hu, hv] at hw
      | some v =>
        exact divide_sound (hx.sound _ hl _ hu) (hy.sound _ hl _ hv)
          (by simpa [hu, hv] using hw)
  · obtain ⟨u, hu, htu⟩ := hx.converges
    obtain ⟨v, hv, htv⟩ := hy.converges
    obtain ⟨w, hw, htw⟩ := divide_limit (u := u) (v := v) (x := x) (y := y) htu htv hy'
    refine ⟨w, ?_, htw⟩
    filter_upwards [hu, hv, hw] with l h₁ h₂ h₃
    simpa [h₁, h₂] using h₃

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
