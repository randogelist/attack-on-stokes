import RiemannWetzel.main

/-!
BX02 and BX05. Jets of a symmetric scalar amplitude and of its vector-valued
momentum residual. Here h, l, q stand for h, νAh, B(h,h) respectively.
The countability proofs use actual real derivatives, including the time
derivative in the momentum term.
-/
noncomputable section
namespace GGHResidualCH
open RiemannWetzel Set
set_option autoImplicit false

/-- The analytic transfer uses precisely these three properties. -/
structure Seed (f : Fn) : Prop where
  entire : Differentiable ℂ f
  nonzero : f ≠ 0
  symmetry : RealEven f

theorem seed_of_admissible {f : Fn} (hf : Admissible f) : Seed f :=
  ⟨hf.entire, hf.nonzero, hf.symmetry⟩

def amp (c : ℝ) (f : Fn) (t : ℝ) : ℝ :=
  c * (t * (1 - t)) * (f (t : ℂ)).re

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def force (h l q : Z) (c : ℝ) (f : Fn) (t : ℝ) : Z :=
  deriv (amp c f) t • h + amp c f t • l + (amp c f t)^2 • q

theorem amp_symm (c : ℝ) {f : Fn} (hf : Seed f) (t : ℝ) :
    amp c f (1 - t) = amp c f t := by
  simp only [amp, Complex.ofReal_sub, Complex.ofReal_one, hf.symmetry.1 (t : ℂ)]
  ring

private def restriction (f : Fn) (t : ℝ) : ℝ := (f (t : ℂ)).re

private theorem restriction_analytic {f : Fn} (hf : Differentiable ℂ f) (t : ℝ) :
    AnalyticAt ℝ (restriction f) t := by
  have ha : AnalyticAt ℝ f (t : ℂ) := (hf.analyticAt (t : ℂ)).restrictScalars
  have hb : AnalyticAt ℝ (f ∘ Complex.ofRealCLM) t :=
    ha.comp (Complex.ofRealCLM.analyticAt t)
  exact (Complex.reCLM.analyticAt _).comp hb

theorem amp_analytic (c : ℝ) {f : Fn} (hf : Seed f) :
    AnalyticOnNhd ℝ (amp c f) univ := by
  intro t _
  have hw : AnalyticAt ℝ (fun x : ℝ => c * (x * (1 - x))) t := by fun_prop
  exact hw.mul (restriction_analytic hf.entire t)

theorem force_analytic (h l q : Z) (c : ℝ) {f : Fn} (hf : Seed f) :
    AnalyticOnNhd ℝ (force h l q c f) univ := by
  intro t _
  have ha := amp_analytic c hf t (mem_univ t)
  have hh : AnalyticAt ℝ (fun x => deriv (amp c f) x • h) t :=
    ha.deriv.smul (analyticAt_const (v := h))
  have hl : AnalyticAt ℝ (fun x => amp c f x • l) t :=
    ha.smul (analyticAt_const (v := l))
  have hq : AnalyticAt ℝ (fun x => (amp c f x)^2 • q) t := by
    simp only [pow_two]
    exact (ha.mul ha).smul (analyticAt_const (v := q))
  exact (hh.add hl).add hq

/-- All derivatives of the real restriction come from the complex jets. -/
private theorem restriction_jet {f : Fn} (hf : Differentiable ℂ f) (k : ℕ) :
    iteratedDeriv k (restriction f) = restriction (iteratedDeriv k f) := by
  induction k with
  | zero => rw [iteratedDeriv_zero, iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    have hd := ContDiff.differentiable_iteratedDeriv' k hf.contDiff
    have h₁ : HasDerivAt (fun x : ℝ => iteratedDeriv k f (x : ℂ))
        (deriv (iteratedDeriv k f) (t : ℂ)) t := (hd (t : ℂ)).hasDerivAt.comp_ofReal
    have h₂ : HasDerivAt (restriction (iteratedDeriv k f))
        (restriction (deriv (iteratedDeriv k f)) t) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₁
    exact h₂.deriv

private theorem amp_jet_congr (c : ℝ) {f g : Fn} (hf : Seed f)
    (hg : Seed g) (t : ℝ) (k : ℕ)
    (he : ∀ i ≤ k, iteratedDeriv i f (t : ℂ) = iteratedDeriv i g (t : ℂ)) :
    iteratedDeriv k (amp c f) t = iteratedDeriv k (amp c g) t := by
  let w : ℝ → ℝ := fun x => c * (x * (1 - x))
  have hw : AnalyticAt ℝ w t := by unfold w; fun_prop
  change iteratedDeriv k (w * restriction f) t = iteratedDeriv k (w * restriction g) t
  rw [iteratedDeriv_mul (n := k) hw.contDiffAt (restriction_analytic hf.entire t).contDiffAt,
      iteratedDeriv_mul (n := k) hw.contDiffAt (restriction_analytic hg.entire t).contDiffAt]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [restriction_jet hf.entire, restriction_jet hg.entire]
  simp only [restriction, he (k - i) (Nat.sub_le _ _)]

/-- The order m residual derivative uses the amplitude through order m+1. -/
theorem force_jet (h l q : Z) (c : ℝ) {f : Fn} (hf : Seed f) (t : ℝ) (m : ℕ) :
    iteratedDeriv m (force h l q c f) t =
      iteratedDeriv (m+1) (amp c f) t • h + iteratedDeriv m (amp c f) t • l +
        (∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * iteratedDeriv j (amp c f) t *
          iteratedDeriv (m-j) (amp c f) t) • q := by
  let a := amp c f
  have ha : AnalyticAt ℝ a t := amp_analytic c hf t (mem_univ t)
  have h₁ : ContDiffAt ℝ m (fun x => deriv a x • h) t := ha.deriv.contDiffAt.smul_const h
  have h₂ : ContDiffAt ℝ m (fun x => a x • l) t := ha.contDiffAt.smul_const l
  have h₃ : ContDiffAt ℝ m (fun x => (a * a) x • q) t := (ha.mul ha).contDiffAt.smul_const q
  have h₁₂ : ContDiffAt ℝ m ((fun x => deriv a x • h) + (fun x => a x • l)) t :=
    h₁.add h₂
  have he : force h l q c f =
      (fun x => deriv a x • h) + (fun x => a x • l) + (fun x => (a * a) x • q) := by
    funext x
    simp only [force, a, Pi.add_apply, Pi.mul_apply, pow_two]
  rw [he, iteratedDeriv_add (n := m) h₁₂ h₃, iteratedDeriv_add (n := m) h₁ h₂,
      iteratedDeriv_smul_const (n := m) ha.deriv.contDiffAt h,
      iteratedDeriv_smul_const (n := m) ha.contDiffAt l,
      iteratedDeriv_smul_const (n := m) (ha.mul ha).contDiffAt q,
      iteratedDeriv_mul (n := m) ha.contDiffAt ha.contDiffAt, ← iteratedDeriv_succ']

theorem force_jet_congr (h l q : Z) (c : ℝ) {f g : Fn} (hf : Seed f)
    (hg : Seed g) (t : ℝ) (m : ℕ)
    (he : ∀ i ≤ m+1, iteratedDeriv i f (t : ℂ) = iteratedDeriv i g (t : ℂ)) :
    iteratedDeriv m (force h l q c f) t = iteratedDeriv m (force h l q c g) t := by
  have hev (i : ℕ) (hi : i ≤ m+1) :
      iteratedDeriv i (amp c f) t = iteratedDeriv i (amp c g) t :=
    amp_jet_congr c hf hg t i (fun j hj => he j (hj.trans hi))
  rw [force_jet h l q c hf, force_jet h l q c hg,
      hev (m+1) le_rfl, hev m (Nat.le_succ m)]
  have heq : (∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * iteratedDeriv j (amp c f) t *
        iteratedDeriv (m-j) (amp c f) t) =
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * iteratedDeriv j (amp c g) t *
        iteratedDeriv (m-j) (amp c g) t := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hev j (Finset.mem_range.mp hj).le, hev (m-j) ((Nat.sub_le m j).trans (Nat.le_succ m))]
  rw [heq]

private theorem countable_factor {A B C : Type} {S : Set A} {u : A → B} {v : A → C}
    (hu : (u '' S).Countable)
    (he : ∀ x ∈ S, ∀ y ∈ S, u x = u y → v x = v y) : (v '' S).Countable := by
  classical
  have hw (b : u '' S) : ∃ x ∈ S, u x = b.val := b.property
  choose sel hmem hval using hw
  letI := hu.to_subtype
  apply (countable_range (fun b : u '' S => v (sel b))).mono
  rintro _ ⟨x, hx, rfl⟩
  let b : u '' S := ⟨u x, ⟨x, hx, rfl⟩⟩
  exact ⟨b, he _ (hmem b) x hx (hval b)⟩

/-- The exceptional set need only be countable at the time being read. -/
private theorem scalar_jet_countable {S : Set Fn} (z : ℂ)
    (hg : {f | f ∈ S ∧ ¬ GoodAt f z}.Countable) (d : ℕ) :
    ((fun f : Fn => fun i : Fin (d+1) => iteratedDeriv i.val f z) '' S).Countable := by
  classical
  let V : Fn → Fin (d+1) → ℂ := fun f i => iteratedDeriv i.val f z
  let decode : (Fin (d+1) → ℚ × ℚ) → Fin (d+1) → ℂ :=
    fun p i => ((p i).1 : ℂ) + ((p i).2 : ℂ) * Complex.I
  change (V '' S).Countable
  apply ((countable_range decode).union (hg.image V)).mono
  rintro _ ⟨f, hf, rfl⟩
  by_cases h : GoodAt f z
  · have hq (i : Fin (d+1)) : ∃ p : ℚ × ℚ, V f i = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
      obtain ⟨a, b, hab⟩ := h i.val
      exact ⟨(a,b), hab⟩
    choose p hp using hq
    exact Or.inl ⟨p, funext fun i => (hp i).symm⟩
  · exact Or.inr ⟨f, ⟨hf, h⟩, rfl⟩

theorem finite_jets_countable (h l q : Z) (c : ℝ) {S : Set Fn}
    (hs : ∀ f ∈ S, Seed f) (t : ℝ)
    (hg : {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable) (m : ℕ) :
    ((fun f : Fn => fun i : Fin (m+1) => iteratedDeriv i.val (force h l q c f) t) '' S).Countable := by
  refine countable_factor (scalar_jet_countable (t : ℂ) hg (m+1)) ?_
  intro f hf g he heq
  funext i
  apply force_jet_congr h l q c (hs f hf) (hs g he) t i.val
  intro j hj
  have hj' : j < m + 1 + 1 :=
    Nat.lt_succ_of_le (hj.trans (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))
  exact congrFun heq ⟨j, hj'⟩

theorem jets_countable (h l q : Z) (c : ℝ) {S : Set Fn}
    (hs : ∀ f ∈ S, Seed f) (t : ℝ)
    (hg : {f | f ∈ S ∧ ¬ GoodAt f (t : ℂ)}.Countable) (m : ℕ) :
    ((fun f : Fn => iteratedDeriv m (force h l q c f) t) '' S).Countable := by
  refine countable_factor (scalar_jet_countable (t : ℂ) hg (m+1)) ?_
  intro f hf g he heq
  apply force_jet_congr h l q c (hs f hf) (hs g he) t m
  intro j hj
  exact congrFun heq ⟨j, Nat.lt_succ_of_le hj⟩

end GGHResidualCH
end
