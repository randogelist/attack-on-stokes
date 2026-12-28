import HilbertXII.Dirichlet.Spine.Ordinary
import HilbertXII.Dirichlet.Spine.Normalizer
import HilbertXII.Dirichlet.Spine.Average
import HilbertXII.Dirichlet.Spine.Binomial

/-! Equations (171) to (176). Separate the public coefficient rule from
the auxiliary Galois group and from the two prime-distribution inputs. -/
noncomputable section
namespace HilbertXII.Dirichlet
open Filter
open scoped Classical Topology

structure Seed where
  n : ℕ
  a : ℂ
  D : ℕ → ℂ

namespace PrimeIndex
variable (A : PrimeIndex) {C G : Type*} [CommGroup C] [Group G] [Fintype G]

def weights (cls : ℕ → C) (a : Seed) (g : C) (p : ℕ) : ℂ :=
  if cls p = g then a.D p * binomialRatio a.n (A.Q p) (A.Q p % a.n) a.a else 0

def term (w : ℕ → ℂ) (s : ℂ) (p : ℕ) : ℂ := w p / ((A.Q p : ℂ) ^ s)

def primeSum (w : ℕ → ℂ) (s : ℂ) : ℂ := ∑' p, A.term w s p

/-- Only use on the open half-plane. -/
def rightSeries (h : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ :=
  (h : ℂ) * normalizer s * (A.primeSum w s - A.primeSum w (2*s - 1))

def Fast (w : ℕ → ℂ) : Prop :=
  ∃ R ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ p in atTop, ‖w p‖ ≤ R * ρ ^ A.Q p

theorem norm_exhaust : Tendsto A.Q atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro N
  filter_upwards [eventually_gt_atTop ((A.places N).sup id)] with p hp
  by_contra! h
  exact hp.not_ge (Finset.le_sup (f := id) ((A.spec N p).mpr h.le))

/-- The arithmetic interface. Unlike the public input, this references an
auxiliary extension. The mean is derived from local data by embedded_local_mean. -/
structure Comparison (cls : ℕ → C) (a : Seed) (π : G →* C) (σ : ℕ → G)
    (u : G → ℂ) (y : ℂ) : Prop where
  root : ∃ ζ, DominantRoot a.n a.a y ζ
  bounded : ∃ R : ℝ, ∀ p, ‖a.D p‖ ≤ R
  project : ∀ᶠ p in atTop, cls p = π (σ p)
  local_mean : ∀ᶠ p in atTop, a.D p * y ^ (A.Q p % a.n) = central u (σ p)

theorem fast_replacement {cls : ℕ → C} {a : Seed} {π : G →* C} {σ : ℕ → G}
    {u : G → ℂ} {y : ℂ} (ha : A.Comparison cls a π σ u y) (g : C) :
    A.Fast (fun p => A.weights cls a g p - selectedClass π g u (σ p)) := by
  obtain ⟨ζ, hr⟩ := ha.root
  obtain ⟨ρ, hρ, h1, hrate⟩ := hr.rate
  obtain ⟨R, hR⟩ := ha.bounded
  have hR0 := (norm_nonneg _).trans (hR 0)
  refine ⟨R, ρ, hρ, h1, ?_⟩
  filter_upwards [A.norm_exhaust.eventually hrate, ha.project, ha.local_mean] with p hp hc hm
  unfold weights selectedClass
  rw [hc]
  by_cases hg : π (σ p) = g
  · rw [if_pos hg, if_pos hg, ← hm, ← mul_sub, norm_mul]
    exact mul_le_mul (hR p) (hp _ (Nat.mod_lt _ hr.pos)) (norm_nonneg _) hR0
  · rw [if_neg hg, if_neg hg, sub_zero, norm_zero]
    exact mul_nonneg hR0 (pow_nonneg hρ.le _)

/-- The remaining analytic inputs are independent of the ray field and
of the desired generator. The logarithm is written as −log(s−1). -/
structure PrimeLaw (σ : ℕ → G) : Prop where
  class_abs : ∀ f : G → ℂ, ClassInvariant f → ∀ s : ℂ, 1 < s.re →
    Summable (A.term (f ∘ σ) s)
  log_expansion : ∀ f : G → ℂ, ClassInvariant f →
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧ ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
      A.primeSum (f ∘ σ) s = R s - avg f * Complex.log (s - 1)
  moving_mean : ∀ f : G → ℂ, ClassInvariant f →
    Tendsto (A.moving (f ∘ σ)) atTop (𝓝 (avg f * logTwo))
  fast_abs : ∀ w, A.Fast w → ∀ s, Summable (A.term w s)
  fast_reg : ∀ w, A.Fast w → AnalyticAt ℂ (A.primeSum w) 1

/-- Two distinct evaluations of one prescribed function. -/
structure Boundary (h : ℕ) (b w : ℕ → ℂ) (z : ℂ) : Prop where
  absolute : ∀ s : ℂ, 1 < s.re → Summable (A.term w s)
  ordinary : Tendsto (fun X => (h : ℂ) * A.ordinary b w X) atTop (𝓝 z)
  extendsAt : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 = z ∧
    ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → F s = A.rightSeries h w s

private theorem log_shift (s : ℂ) (hs : 1 < s.re) :
    Complex.log (2 * s - 1 - 1) = logTwo + Complex.log (s - 1) := by
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [he, Complex.one_re] at hs
    exact (lt_irrefl _ hs))
  rw [show 2 * s - 1 - 1 = ((2 : ℝ) : ℂ) * (s - 1) by push_cast; ring]
  exact Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hn

private theorem continue_pair {w : ℕ → ℂ} {R : ℂ → ℂ} {m : ℂ} (h : ℕ)
    (hr : AnalyticAt ℂ R 1) (he : ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
      A.primeSum w s = R s - m * Complex.log (s - 1)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 = h * m ∧
      ∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re → F s = A.rightSeries h w s := by
  let d : ℂ → ℂ := fun s => 2 * s - 1
  have hd : AnalyticAt ℂ d 1 := by
    have hc : AnalyticAt ℂ (fun _ : ℂ => (2 : ℂ)) 1 := analyticAt_const
    exact (hc.mul analyticAt_id).sub analyticAt_const
  have hd1 : d 1 = 1 := by unfold d; norm_num
  have ht : Tendsto d (𝓝 1) (𝓝 1) := by simpa only [hd1] using hd.continuousAt.tendsto
  refine ⟨fun s => (h : ℂ) * normalizer s * (R s - R (d s) + m * logTwo), ?_, ?_, ?_⟩
  · have hrd : AnalyticAt ℂ (R ∘ d) 1 := AnalyticAt.comp (by rw [hd1]; exact hr) hd
    have hh : AnalyticAt ℂ (fun _ : ℂ => (h : ℂ)) 1 := analyticAt_const
    have hm : AnalyticAt ℂ (fun _ : ℂ => m * logTwo) 1 := analyticAt_const
    exact (hh.mul normalizer_analytic).mul ((hr.sub hrd).add hm)
  · change (h : ℂ) * normalizer 1 * (R 1 - R (d 1) + m * logTwo) = (h : ℂ) * m
    rw [hd1, sub_self, zero_add, normalizer_one, mul_assoc (h : ℂ),
      mul_comm m logTwo, inv_mul_cancel_left₀ logTwo_ne]
  · filter_upwards [he, ht.eventually he] with s h1 h2 hs
    have hds : 1 < (d s).re := by
      unfold d
      rw [two_mul, Complex.sub_re, Complex.add_re, Complex.one_re]
      linarith
    change _ = (h : ℂ) * normalizer s * (A.primeSum w s - A.primeSum w (d s))
    rw [h1 hs, h2 hds]
    unfold d
    rw [log_shift s hs]
    ring

theorem boundary_of_fast {σ : ℕ → G} (law : A.PrimeLaw σ)
    (h : ℕ) {b w : ℕ → ℂ} (hb : HasSum b logTwo⁻¹)
    (f : G → ℂ) (hf : ClassInvariant f) (herr : A.Fast (fun p => w p - f (σ p))) :
    A.Boundary h b w ((h : ℂ) * avg f) := by
  let e : ℕ → ℂ := fun p => w p - f (σ p)
  have he (s : ℂ) : Summable (A.term e s) := law.fast_abs e herr s
  have hadd (s : ℂ) : A.term w s = A.term (f ∘ σ) s + A.term e s := by
    funext p
    simp only [term, Pi.add_apply, Function.comp_apply, e, sub_div]
    abel
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [hadd]
    exact (law.class_abs f hf s hs).add (he s)
  · have hsum : Summable (fun p => (w p - (f ∘ σ) p) / (A.Q p : ℂ)) := by
      have hterm : A.term e 1 = fun p => (w p - (f ∘ σ) p) / (A.Q p : ℂ) := by
        funext p
        simp only [term, Complex.cpow_one, Function.comp_apply, e]
      rw [← hterm]
      exact he 1
    have ht := (A.ordinary_limit hb (law.moving_mean f hf) hsum).const_mul (h : ℂ)
    rwa [mul_comm (avg f) logTwo, inv_mul_cancel_left₀ logTwo_ne] at ht
  · obtain ⟨R, hr, hR⟩ := law.log_expansion f hf
    apply A.continue_pair (R := R + A.primeSum e) h (hr.add (law.fast_reg e herr))
    filter_upwards [hR] with s hRs hs
    have hs' : A.primeSum w s = A.primeSum (f ∘ σ) s + A.primeSum e s := by
      unfold primeSum
      rw [hadd]
      exact ((law.class_abs f hf s hs).hasSum.add (he s).hasSum).tsum_eq
    rw [hs', hRs hs, Pi.add_apply]
    ring

theorem seed_boundary [Fintype C] {cls : ℕ → C} {a : Seed} {π : G →* C}
    {σ : ℕ → G} {u : G → ℂ} {y : ℂ} {b : ℕ → ℂ}
    (law : A.PrimeLaw σ) (hb : HasSum b logTwo⁻¹)
    (ha : A.Comparison cls a π σ u y) (g : C) :
    A.Boundary (Fintype.card C) b (A.weights cls a g) (fiberAvg π g u) := by
  rw [← selected_average]
  exact A.boundary_of_fast law _ hb _ (selected_invariant π g u) (A.fast_replacement ha g)

/-- Nonzero ordinary value rules out absolute summability of the individual
prime contributions at one. This statement precedes grouping by equal index. -/
theorem not_summable_prime {h : ℕ} {b w : ℕ → ℂ} {z : ℂ}
    (hb : HasSum b logTwo⁻¹) (hv : A.Boundary h b w z) (hz : z ≠ 0) :
    ¬ Summable (fun p => w p / (A.Q p : ℂ)) := by
  intro hs
  have hu : Tendsto (A.moving (fun _ => 0)) atTop (𝓝 0) := by
    have hzero : A.moving (fun _ => 0) = fun _ : ℕ => (0 : ℂ) := by
      funext X
      simp [moving]
    rw [hzero]
    exact tendsto_const_nhds
  have he : Summable (fun p => (w p - 0) / (A.Q p : ℂ)) := by simpa using hs
  have ht := (A.ordinary_limit hb hu he).const_mul (h : ℂ)
  rw [mul_zero, mul_zero] at ht
  exact hz (tendsto_nhds_unique hv.ordinary ht)

end PrimeIndex
end HilbertXII.Dirichlet
end
