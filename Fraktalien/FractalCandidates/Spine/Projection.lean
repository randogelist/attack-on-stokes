import FractalCandidates.Spine.Fibers

/-! BX07 and BX08. Exact interval shadows and eventual overlap. -/
noncomputable section
open Filter Set Topology
namespace FractalCandidates

def pd (u : ℝ) : Fin 6 → ℝ :=
  ![1, (u-1)/2, -(1+u)/2, -1, (1-u)/2, (1+u)/2]

def normalized (u : ℝ) (n : ℕ) := Set.range (series (pd u) n)
def threshold (n : ℕ) := 2 * S (n+1) / w n
def slope (θ : ℝ) := Real.sqrt 3 * Real.tan θ

theorem normalized_step (hs : ScaleSpec) (u : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ normalized u n ↔ ∃ i, x - w n * pd u i ∈ normalized u (n+1) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨a 0, shift a, ?_⟩
    rw [series_step hs (pd u) n a]
    ring
  · rintro ⟨i,a,ha⟩
    let b : ℕ → Fin 6 := fun j => Nat.casesOn (motive := fun _ => Fin 6) j i a
    refine ⟨b, ?_⟩
    rw [series_step hs]
    change w n * pd u i + series (pd u) (n+1) a = x
    linarith

theorem threshold_mono (hs : ScaleSpec) : Monotone threshold := by
  intro i j hij
  have hh : w j / S (j+1) ≤ w i / S (i+1) := hs.decreasing.antitone hij
  rw [div_le_div_iff₀ (hs.pos _) (hs.pos _)] at hh
  unfold threshold
  rw [div_le_div_iff₀ (hs.wpos _) (hs.wpos _)]
  linarith

theorem threshold_limit (hs : ScaleSpec) :
    Tendsto threshold atTop (𝓝 (2/3 : ℝ)) := by
  have he (n : ℕ) : threshold n = 2 / (w n / S (n+1)) := by
    unfold threshold
    rw [div_div_eq_mul_div]
  rw [funext he]
  exact (tendsto_const_nhds (x := (2 : ℝ))).div hs.ratio_limit (by norm_num)

theorem normalized_bound (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) (n : ℕ) :
    normalized u n ⊆ Icc (-S n) (S n) := by
  have hd (i : Fin 6) : pd u i ∈ Icc (-1) 1 := by
    fin_cases i <;> norm_num [pd, mem_Icc] <;> constructor <;> linarith [hu.1, hu.2]
  rintro _ ⟨a,rfl⟩
  simpa only [mul_neg, mul_one] using series_bounds hs hd n a

theorem filled (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) (n : ℕ)
    (hg : max u (1-u) ≤ threshold n) : normalized u n = Icc (-S n) (S n) := by
  apply Set.Subset.antisymm (normalized_bound hs hu n)
  intro x hx
  refine realize hs (d := pd u) (N := n) (fun j => Icc (-S j) (S j)) 1
    (fun j _ y hy => by rw [mul_one]; exact abs_le.mpr hy) ?_ hx
  intro j hj y hy
  have hb := hg.trans (threshold_mono hs hj)
  have h1 := (le_div_iff₀ (hs.wpos j)).mp ((le_max_left u (1-u)).trans hb)
  have h2 := (le_div_iff₀ (hs.wpos j)).mp ((le_max_right u (1-u)).trans hb)
  have h3 := hs.pos (j+1)
  have hw : w j = S j - S (j+1) := rfl
  refine chain_cover (P := fun i => w j * pd u i) (i := 3) (j := 0)
    (l := -S (j+1)) (r := S (j+1)) ?_ ?_ [2,1,4,5] ?_
  · change w j * (-1) + -S (j+1) ≤ y
    linarith only [hw, hy.1]
  · change y ≤ w j * 1 + S (j+1)
    linarith only [hw, hy.2]
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.IsChain.singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pd, Matrix.cons_val] <;> linarith only [h1,h2,h3]

/-- The gap about zero and the gap about w₀/2 detect the two spacings. -/
theorem fill_iff (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1) :
    normalized u 0 = Icc (-S 0) (S 0) ↔ 1 - threshold 0 ≤ u ∧ u ≤ threshold 0 := by
  constructor
  · intro he
    have hp := hs.pos 0
    have hw := hs.wpos 0
    have hw' : w 0 = S 0 - S 1 := rfl
    have hu0 := mul_nonneg hu.1 hw.le
    have hu1 := mul_le_mul_of_nonneg_right hu.2 hw.le
    have inside (x : ℝ) (hx : x ∈ Icc (-S 0) (S 0)) :
        ∃ i, x - w 0 * pd u i ∈ Icc (-S 1) (S 1) := by
      rw [← he, normalized_step hs] at hx
      obtain ⟨i,hi⟩ := hx
      exact ⟨i, normalized_bound hs hu 1 hi⟩
    constructor
    · have h : 1 - u ≤ threshold 0 := by
        apply (le_div_iff₀ hw).mpr
        obtain ⟨i,hi⟩ := inside 0 (by constructor <;> linarith)
        rw [mem_Icc] at hi
        fin_cases i <;> norm_num [pd] at hi <;> linarith [hi.1,hi.2]
      linarith
    · apply (le_div_iff₀ hw).mpr
      obtain ⟨i,hi⟩ := inside (w 0 / 2) (by constructor <;> linarith [hs.pos 1])
      rw [mem_Icc] at hi
      fin_cases i <;> norm_num [pd] at hi <;> linarith [hi.1,hi.2]
  · rintro ⟨hl,hr⟩
    exact filled hs hu 0 (max_le hr (by linarith))

theorem sector {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    0 < Real.cos θ ∧ slope θ ∈ Icc 0 1 := by
  have hp := Real.pi_pos
  have hθ' : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨Real.cos_pos_of_mem_Ioo hθ', ?_, ?_⟩
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.tan_nonneg_of_nonneg_of_le_pi_div_two
      hθ.1 hθ'.2.le)
  · have hh := Real.strictMonoOn_tan.monotoneOn hθ'
      (show Real.pi/6 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
        ⟨by linarith, by linarith⟩) hθ.2
    rw [Real.tan_pi_div_six] at hh
    unfold slope
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (by field_simp)

theorem projection_scale (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = (fun x => Real.cos θ * x) '' normalized (slope θ) 0 := by
  have hc := (sector hθ).1
  have hv (i : Fin 6) : proj θ (dir i) = Real.cos θ * pd (slope θ) i := by
    fin_cases i <;> norm_num [dir, proj, pd, root3_sq, slope, Real.tan_eq_sin_div_cos] <;>
      norm_num [root3] <;> field_simp <;> ring
  have he (a : ℕ → Fin 6) : proj θ (plane a) =
      Real.cos θ * series (pd (slope θ)) 0 a := by
    rw [proj_code hs, series, ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [hv, Nat.add_zero]
    ring
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,⟨a,rfl⟩,(he a).symm⟩
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,⟨a,rfl⟩,he a⟩

theorem scale_interval {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    (fun x => c * x) '' Icc a b = Icc (a*c) (b*c) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change c * y ∈ Icc (a*c) (b*c)
    rw [mul_comm c y]
    exact ⟨mul_le_mul_of_nonneg_right hy.1 hc.le, mul_le_mul_of_nonneg_right hy.2 hc.le⟩
  · intro hx
    exact ⟨x / c, ⟨(le_div_iff₀ hc).mpr hx.1, (div_le_iff₀ hc).mpr hx.2⟩,
      by field_simp⟩

theorem full_shadow (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      1 - threshold 0 ≤ slope θ ∧ slope θ ≤ threshold 0 := by
  obtain ⟨hc,hu⟩ := sector hθ
  rw [projection_scale hs hθ, ← scale_interval hc, ← fill_iff hs hu]
  constructor
  · intro he
    apply Set.Subset.antisymm (normalized_bound hs hu 0)
    intro x hx
    have hh := Set.mem_image_of_mem (fun y => Real.cos θ * y) hx
    rw [← he] at hh
    obtain ⟨y,hy,hyx⟩ := hh
    exact (mul_left_cancel₀ hc.ne' hyx : y = x) ▸ hy
  · intro h
    rw [h]

def angle (u : ℝ) : ℝ := Real.arctan (u / Real.sqrt 3)

theorem angle_le {a b : ℝ} : angle a ≤ angle b ↔ a ≤ b := by
  unfold angle
  rw [Real.arctan_le_arctan_iff, div_le_div_iff_of_pos_right (by positivity)]

theorem angle_slope {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) : angle (slope θ) = θ := by
  have hp := Real.pi_pos
  have he : Real.sqrt 3 * Real.tan θ / Real.sqrt 3 = Real.tan θ := by field_simp
  rw [angle, slope, he]
  exact Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])

theorem angle_criterion (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6)) :
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      θ ∈ Icc (angle (1 - threshold 0)) (angle (threshold 0)) := by
  rw [full_shadow hs hθ, mem_Icc, ← angle_le (a := 1 - threshold 0) (b := slope θ),
    ← angle_le (a := slope θ) (b := threshold 0), angle_slope hθ]

/-- At most 6^N closed intervals, one per length-N prefix. -/
def PrefixCover (T : Set ℝ) (N : ℕ) : Prop :=
  ∃ a b : (Fin N → Fin 6) → ℝ, ∀ x, x ∈ T ↔ ∃ p, x ∈ Icc (a p) (b p)

theorem normalized_cover (hs : ScaleSpec) {u : ℝ} (hu : u ∈ Icc 0 1)
    (N n : ℕ) (hg : max u (1-u) ≤ threshold (n+N)) :
    PrefixCover (normalized u n) N := by
  induction N generalizing n with
  | zero =>
    rw [filled hs hu n hg]
    exact ⟨fun _ => -S n, fun _ => S n, fun x =>
      ⟨fun hx => ⟨Fin.elim0, hx⟩, fun ⟨_,hx⟩ => hx⟩⟩
  | succ N ih =>
    obtain ⟨a,b,he⟩ := ih (n+1) (by rwa [show n+1+N = n+(N+1) by omega])
    let tail (p : Fin (N+1) → Fin 6) : Fin N → Fin 6 := fun i => p i.succ
    refine ⟨fun p => a (tail p) + w n * pd u (p 0),
      fun p => b (tail p) + w n * pd u (p 0), ?_⟩
    intro x
    rw [normalized_step hs]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨p,hp⟩ := (he _).mp hi
      let z : Fin (N+1) → Fin 6 := Fin.cons i p
      have htail : tail z = p := by funext j; simp [tail,z]
      refine ⟨z, ?_⟩
      change x ∈ Icc (a (tail z) + w n * pd u (z 0)) (b (tail z) + w n * pd u (z 0))
      rw [htail, show z 0 = i by simp [z]]
      exact ⟨le_sub_iff_add_le.mp hp.1, sub_le_iff_le_add.mp hp.2⟩
    · rintro ⟨p,hp⟩
      exact ⟨p 0, (he _).mpr ⟨tail p, le_sub_iff_add_le.mpr hp.1,
        sub_le_iff_le_add.mpr hp.2⟩⟩

theorem finite_shadows (hs : ScaleSpec) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi/6))
    (hu : slope θ ∈ Ioo (1/3) (2/3)) : ∃ N, PrefixCover (proj θ '' R) N := by
  have hl : max (slope θ) (1-slope θ) < 2/3 := max_lt hu.2 (by linarith [hu.1])
  obtain ⟨N,hN⟩ := ((threshold_limit hs).eventually (lt_mem_nhds hl)).exists
  obtain ⟨hc,hslope⟩ := sector hθ
  obtain ⟨a,b,he⟩ := normalized_cover hs hslope N 0 (by rw [zero_add]; exact hN.le)
  rw [projection_scale hs hθ]
  refine ⟨N, fun p => a p * Real.cos θ, fun p => b p * Real.cos θ, ?_⟩
  intro x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp⟩ := (he y).mp hy
    refine ⟨p, ?_⟩
    rw [← scale_interval hc]
    exact ⟨y,hp,rfl⟩
  · rintro ⟨p,hp⟩
    rw [← scale_interval hc] at hp
    obtain ⟨y,hy,hyx⟩ := hp
    exact ⟨y,(he y).mpr ⟨p,hy⟩,hyx⟩

end FractalCandidates

end
