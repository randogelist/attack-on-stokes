import FractalCandidates.Spine.Plane

/-!
BX08. Orthogonal projection at π/6 and all its nonempty fibers.
The alphabet at a fixed projected digit consists of exactly two of
the original six vertices. Which two occur can change at every level.
-/

noncomputable section

open Set
namespace FractalCandidates

def proj (θ : ℝ) (z : ℂ) : ℝ :=
  Real.cos θ * z.re + Real.sin θ * z.im

/-- Orthogonal projection commutes with the expansion. -/
theorem proj_code (hs : ScaleSpec) (θ : ℝ) (a : ℕ → Fin 6) :
    proj θ (plane a) = ∑' i, w i * proj θ (dir (a i)) := by
  let F : ℂ →L[ℝ] ℝ := Real.cos θ • Complex.reCLM + Real.sin θ • Complex.imCLM
  change F (∑' i, w i • dir (a i)) = ∑' i, w i * F (dir (a i))
  rw [F.map_tsum (summable_code hs dirAlphabet a)]
  exact tsum_congr fun i => by rw [map_smul, smul_eq_mul]

def shadow : Set ℝ := proj (Real.pi / 6) '' R

def fiber (y : ℝ) : Set ℂ := {z ∈ R | proj (Real.pi / 6) z = y}

def shadowDigit (i : Fin 3) : ℝ := Real.sqrt 3 / 2 * ((i.val : ℝ) - 1)

/-- The three projected digits, in ascending order, are -√3/2, 0, √3/2. -/
def shadowIndex : Fin 6 → Fin 3 := ![2, 1, 0, 0, 1, 2]

/-- Each row lists exactly the two vertices above a projected digit. -/
def vertexAt : Fin 3 → Fin 2 → Fin 6 := ![![2,3], ![1,4], ![0,5]]

private theorem shadowIndex_vertexAt (i : Fin 3) (b : Fin 2) :
    shadowIndex (vertexAt i b) = i := by
  fin_cases i <;> fin_cases b <;> rfl

private theorem vertexAt_inj (i : Fin 3) : Function.Injective (vertexAt i) := by
  intro b c h
  have h' : ∀ i : Fin 3, ∀ b c : Fin 2, vertexAt i b = vertexAt i c → b = c := by decide
  exact h' i b c h

private theorem vertexAt_exists (j : Fin 6) :
    ∃ b, vertexAt (shadowIndex j) b = j := by
  fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

theorem proj_vertex (j : Fin 6) :
    proj (Real.pi / 6) (dir j) = shadowDigit (shadowIndex j) := by
  fin_cases j <;>
    norm_num [proj, Real.cos_pi_div_six, Real.sin_pi_div_six, dir, shadowDigit,
      shadowIndex, root3_sq] <;> norm_num [root3] <;> ring

theorem shadowAlphabet :
    Alphabet (fun _ => shadowDigit) (Real.sqrt 3 / 2) (2 * (Real.sqrt 3 / 2))
      (Real.sqrt 3 / 2) := by
  have hp : 0 < Real.sqrt 3 / 2 := by positivity
  refine ⟨by decide, hp, by positivity, by linarith, ?_, ?_, ?_⟩
  · intro _ i
    rw [shadowDigit, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (by fin_cases i <;> norm_num)
  · intro _ i j h
    rw [Real.dist_eq, shadowDigit, shadowDigit, ← mul_sub, abs_mul, abs_of_pos hp]
    apply le_mul_of_one_le_right hp.le
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num
  · intro _ i j
    rw [Real.dist_eq, shadowDigit, shadowDigit, ← mul_sub, abs_mul, abs_of_pos hp,
      mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by fin_cases i <;> fin_cases j <;> norm_num) hp.le

theorem shadow_code (hs : ScaleSpec) (a : ℕ → Fin 6) :
    proj (Real.pi / 6) (plane a) =
      code (fun _ => shadowDigit) (fun n => shadowIndex (a n)) := by
  rw [proj_code hs]
  unfold code
  exact tsum_congr fun i => by rw [proj_vertex, smul_eq_mul]

theorem shadow_image (hs : ScaleSpec) :
    shadow = range (code (fun _ => shadowDigit)) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (shadow_code hs a).symm⟩
  · rintro ⟨a,rfl⟩
    let x := fun n => vertexAt (a n) 0
    refine ⟨plane x, ⟨x,rfl⟩, ?_⟩
    rw [shadow_code hs]
    simp only [x, shadowIndex_vertexAt]

theorem shadow_code_eq_digits (hs : ScaleSpec) (a : ℕ → Fin 3) :
    code (fun _ => shadowDigit) a = Real.sqrt 3 / 2 * (digits 2 0 a - S 0) := by
  have h : HasSum (fun i => w i * ((a i).val : ℝ)) (digits 2 0 a) :=
    (series_summable hs (num 2) 0 a).hasSum
  have h' := (h.sub hs.total).mul_left (Real.sqrt 3 / 2)
  rw [← h'.tsum_eq]
  unfold code
  refine tsum_congr fun i => ?_
  change w i • shadowDigit (a i) = Real.sqrt 3 / 2 * (w i * ((a i).val : ℝ) - w i)
  rw [shadowDigit, smul_eq_mul]
  ring

theorem shadow_translation (hs : ScaleSpec) :
    shadow = {y | ∃ t ∈ sumset 2, y = Real.sqrt 3 / 2 * (t - S 0)} := by
  rw [shadow_image hs, sumset_eq hs 2]
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨digits 2 0 a, ⟨a,rfl⟩, shadow_code_eq_digits hs a⟩
  · rintro ⟨_, ⟨a,rfl⟩, rfl⟩
    exact ⟨a, shadow_code_eq_digits hs a⟩

def fiberDigit (a : ℕ → Fin 3) (n : ℕ) (b : Fin 2) : ℂ := dir (vertexAt (a n) b)

theorem fiberAlphabet (a : ℕ → Fin 3) : Alphabet (fiberDigit a) 1 2 1 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact fun n b => dirAlphabet.bounded n (vertexAt (a n) b)
  · intro n b c h
    exact dirAlphabet.separated n _ _ ((vertexAt_inj (a n)).ne h)
  · exact fun n b c => dirAlphabet.diam n (vertexAt (a n) b) (vertexAt (a n) c)

/-- A fiber is the full image of a sequence of two-symbol alphabets. -/
theorem fiber_image (hs : ScaleSpec) (a : ℕ → Fin 3) :
    fiber (code (fun _ => shadowDigit) a) = range (code (fiberDigit a)) := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩, he⟩
    rw [shadow_code hs] at he
    have hx := code_injective hs shadowAlphabet he
    have hp (n : ℕ) : ∃ b, vertexAt (a n) b = x n := by
      rw [← hx]
      exact vertexAt_exists _
    choose b hb using hp
    refine ⟨b, ?_⟩
    unfold plane code fiberDigit
    exact tsum_congr fun n => by rw [hb]
  · rintro ⟨b,rfl⟩
    let x := fun n => vertexAt (a n) (b n)
    change plane x ∈ R ∧ proj (Real.pi / 6) (plane x) = _
    refine ⟨⟨x,rfl⟩, ?_⟩
    rw [shadow_code hs]
    simp only [x, shadowIndex_vertexAt]

theorem binary_log_ratio : Real.log 2 / Real.log 4 = 1 / 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    have h' := Real.log_pow 2 2
    norm_num at h'
    exact h'
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h, div_eq_iff (by positivity : 2 * Real.log 2 ≠ 0)]
  ring

theorem fiber_dimension (hs : ScaleSpec) (y : ℝ) (hy : y ∈ shadow) :
    dimH (fiber y) = ENNReal.ofReal (1 / 2) := by
  rw [shadow_image hs] at hy
  obtain ⟨a,rfl⟩ := hy
  rw [fiber_image hs]
  simpa only [Nat.cast_ofNat, binary_log_ratio] using (bx02_of_scale hs (fiberAlphabet a)).dimension

structure FiberSpec : Prop where
  translation : shadow = {y | ∃ t ∈ sumset 2, y = Real.sqrt 3 / 2 * (t - S 0)}
  coding : CodeSpec (fun _ => shadowDigit)
  image : shadow = range (code (fun _ => shadowDigit))
  dimension : dimH shadow = ENNReal.ofReal (Real.log 3 / Real.log 4)
  fibers : ∀ y ∈ shadow, dimH (fiber y) = ENNReal.ofReal (1 / 2)

theorem bx08_fibers (hs : ScaleSpec) : FiberSpec := by
  refine ⟨shadow_translation hs, bx02_of_scale hs shadowAlphabet,
    shadow_image hs, ?_, fiber_dimension hs⟩
  rw [shadow_image hs]
  simpa only [Nat.cast_ofNat] using (bx02_of_scale hs shadowAlphabet).dimension

end FractalCandidates

end
