import MMSMPhysical.TotalAction.Transport.Spine.Projection
import MMSMPhysical.TotalAction.Transport.Spine.Shell
import MMSMPhysical.TotalAction.Realize.Spine.Assembly

/-! BX39–41. Keep the two constructions of Strips logically separate.
Only the sharpened estimate requires the extra low-ball input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace MMSMPhysical.TotalAction.Realize.R05

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T t E : ℝ} {e A R : ℝ → ℝ} {d : ℕ} {q : ℝ → ℝ≥0∞}

/-- The same real functions e,A,R are used on overlapping windows. -/
def Windows (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : ℕ) (ν : ℝ) (e A R : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ x : Tested H ν T e A R,
    Eligible d ν (e 0) T → Nonempty (Cutoff x d (radius d ν T))

def StrongWindows (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : ℕ) (ν : ℝ) (e A R : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ x : Tested H ν T e A R,
    Eligible d ν (e 0) T → ∃ p : Cutoff x d (radius d ν T), p.HasBottom

theorem StrongWindows.forget (p : StrongWindows H d ν e A R) : Windows H d ν e A R := by
  intro T ht
  obtain ⟨x,h⟩ := p T ht
  refine ⟨x, fun hel => ?_⟩
  obtain ⟨s,_⟩ := h hel
  exact ⟨s⟩

theorem Windows.trace (p : Windows H d ν e A R) : OnRay ν e A R := by
  intro T ht
  obtain ⟨x,_⟩ := p T ht
  exact x.trace

theorem Windows.strips (p : Windows H d ν e A R) (hv : 0 < ν) : Strips d ν (e 0) R := by
  intro T ht hel
  obtain ⟨x,h⟩ := p T ht
  obtain ⟨s⟩ := h hel
  exact ⟨s.strip hv ht (radius_pos d hv ht)⟩

theorem StrongWindows.bound (p : StrongWindows H d ν e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) (ht : 0 < T) (hel : Eligible d ν (e 0) T) :
    0 ≤ R T ∧ R T ≤ radius d ν T ^ (d-1) * (improved d * e 0) := by
  obtain ⟨x,h⟩ := p T ht
  obtain ⟨s,hb⟩ := h hel
  exact s.bound hb hd hv ht hel

theorem StrongWindows.cap (p : StrongWindows H d ν e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) (ht : 0 < T) (hel : Eligible d ν (e 0) T) :
    0 ≤ R T ∧ R T ≤ (2 * radius d ν T) ^ (d-1) * e 0 := by
  obtain ⟨hn,hr⟩ := p.bound hd hv ht hel
  refine ⟨hn,hr.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right (improved_lt_weight hd).le p.forget.trace.energy_nonneg
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (radius_pos d hv ht).le (d-1))).trans_eq ?_
  rw [Dyadic.weight, mul_pow]
  ring

theorem StrongWindows.comparison (p : StrongWindows H d ν e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) : Strips d ν (e 0) R :=
  strips_of_cap p.forget.trace.energy_nonneg (fun _ ht he => p.cap hd hv ht he)

theorem later (hd : 3 ≤ d) (hv : 0 < ν) (ht : 0 < T) (hel : Eligible d ν E T)
    (h : T ≤ t) : Eligible d ν E t := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : radius d ν t ≤ radius d ν T :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (scale_pos d hv).le ht h)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (radius_pos d hv (ht.trans_le h)).le
    hk (show 0 ≤ ((d : ℝ) - 2) / 2 by linarith)) (Real.sqrt_nonneg E)).trans hel

/-- (94) at every eligible positive observation time. The finiteness
needed by toReal is a conclusion, obtained before passing to the tail. -/
theorem StrongWindows.tail (p : StrongWindows H d ν e A R)
    (hd : 3 ≤ d) (hv : 0 < ν) (hq : ∀ t, 0 ≤ t → q t = ENNReal.ofReal (R t ^ 2))
    (ht : 0 < T) (hel : Eligible d ν (e 0) T) :
    total (series ν ⊤ q) < ⊤ ∧
      (total (series ν ⊤ q)).toReal - (cost ν ⊤ q T).toReal ∈
        Icc 0 ((scale d ν ^ (d-1) * (improved d * e 0) ^ 2) /
          (((d - 2 : ℕ) : ℝ) * ν ^ 3 * T ^ (d-2))) := by
  have w := p.forget.trace
  have hf := strips_total hd hv w (p.comparison hd hv) hq
  refine ⟨hf, sub_nonneg.mpr (ENNReal.toReal_mono hf.ne ?_),
    Late.tail_le hd hv w.continuous hq hf ht ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt T
    have hh : T ≤ horizon n := hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))
    exact (cost_mono ν ⊤ q hh).trans (window_le (series ν ⊤ q) n)
  · intro t h
    have ht' := ht.trans_le h
    obtain ⟨hn,hr⟩ := p.bound hd hv ht' (later hd hv ht hel h)
    exact scaled_square (d-1) hn ht'.le hr (radius_eq d hv ht')

/-- Generic version of the event comparison, usable with the standalone file. -/
theorem transport_cell {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (hv : 0 < ν) (τ : X → ℝ≥0∞) (f : X → ℝ → ℝ≥0∞)
    (hc : ∀ a, Cal (τ a) (series ν (τ a) (f a)))
    (ha : ∀ a, τ a = ⊤ → ∃ e A R : ℝ → ℝ,
      (∀ t, 0 ≤ t → f a t = ENNReal.ofReal (R t ^ 2)) ∧
      ((d = 2 ∧ TwoWindows H ν e A R) ∨ (3 ≤ d ∧ Windows H d ν e A R))) :
    (∀ a, total (series ν (τ a) (f a)) < ⊤ ↔ τ a = ⊤) ∧
    ((∀ n, μ {a | series ν (τ a) (f a) n = ⊤} = 0) ↔
      μ {a | total (series ν (τ a) (f a)) = ⊤} = 0) := by
  apply observed_cell (d := d) μ hv τ f hc
  intro a ht
  obtain ⟨e,A,R,hq',h⟩ := ha a ht
  rcases h with ⟨hd,p⟩ | ⟨hd,p⟩
  · exact ⟨e,A,R,p.result.1,hq',Or.inl ⟨hd,p.result.2⟩⟩
  · exact ⟨e,A,R,p.trace,hq',Or.inr ⟨hd,p.strips hv⟩⟩

end MMSMPhysical.TotalAction.Realize.R05
end
