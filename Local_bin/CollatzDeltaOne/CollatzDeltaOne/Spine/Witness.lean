import CollatzDeltaOne.Spine.Ordinary

/-! A bounded ordinary-orbit check for each sufficiently large cutoff.
This gives no claimed rate for the cutoff or for the witness time. -/
namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false

/-- All the tests at (X,T) are finite. -/
def witnessed (X T : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun n =>
    ∃ k ∈ Finset.range (T+1), CollatzDensity.ordinaryOrbit k n = 1

def WitnessBound : Prop :=
  ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ T : ℕ,
    (2 * L)^Q * X ≤ 7 * 4^(Q*L) * (witnessed X T).card

theorem witnessed_eq (X : ℕ) : ∃ T, witnessed X T = Inverse.hits X := by
  classical
  have hex : ∀ n : ℕ, ∃ t : ℕ, hit n → CollatzDensity.ordinaryOrbit t n = 1 := by
    intro n
    by_cases h : hit n
    · obtain ⟨k,hk⟩ := h.2
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using hex
  let T := (Finset.Icc 1 X).sup t
  refine ⟨T, ?_⟩
  ext n
  rw [witnessed, Finset.mem_filter, mem_hits]
  constructor
  · rintro ⟨hn,k,_,hk⟩
    obtain ⟨hp,hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hu,hp,k,hk⟩
  · rintro ⟨hu,hh⟩
    have hn : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨hh.1,hu⟩
    exact ⟨hn,t n,Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := t) hn)),
      ht n hh⟩

private theorem slack (w : ℝ) (hw : 0 < w) :
    w / 7 < (99 / 1000 * w) / (4 * drift) := by
  have hd : drift ≤ 1/6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  have hp := drift_pos
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 7)
    (mul_pos (by norm_num : (0 : ℝ) < 4) hp)]
  linarith only [mul_le_mul_of_nonneg_left hd hw.le, hw]

private theorem clear_bound (l q X c : ℕ) (hx : 0 < X)
    (h : (((2 * (l : ℝ))^q) / (4:ℝ)^(q*l)) / 7 < (c:ℝ)/X) :
    (2*l)^q * X ≤ 7 * 4^(q*l) * c := by
  rw [show (((2 * (l : ℝ))^q) / (4:ℝ)^(q*l)) / 7 =
    (2 * (l : ℝ))^q / ((4:ℝ)^(q*l) * 7) by field_simp <;> ring] at h
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have he : (2*(l:ℝ))^q * (X:ℝ) ≤ 7 * (4:ℝ)^(q*l) * (c:ℝ) := by
    have ht := (div_lt_div_iff₀ (by positivity : 0 < (4:ℝ)^(q*l) * 7) hx').mp h
    linarith only [ht]
  exact_mod_cast he

theorem finite_witness (h : CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY) :
    WitnessBound := by
  obtain ⟨_,δ,hl,_,ht⟩ := h
  have hs : weight / 7 < δ := (slack weight weight_pos).trans_le hl
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    ((ht.eventually (lt_mem_nhds hs)).and (eventually_gt_atTop (0:ℕ)))
  refine ⟨X₀, ?_⟩
  intro X hx
  obtain ⟨T,hT⟩ := witnessed_eq X
  refine ⟨T, ?_⟩
  rw [hT,hits_count]
  exact clear_bound L Q X _ (hX₀ X hx).2 (hX₀ X hx).1

end CollatzDeltaOne
