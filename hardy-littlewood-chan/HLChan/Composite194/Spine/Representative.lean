import HLChan.Composite194.Spine.Lift
import HLChan.Composite194.Spine.Cover
import HLChan.Composite194.Spine.Obstruction
import HLChan.Composite194.Spine.Variation

/-!
Insert one value per cell in the original array of shift sets, once for
each translate and with zero on every omitted pattern. No asymptotics
are needed for the exact rational moment formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

abbrev CellValues := ℕ → ℕ → Cell → ℚ

def representative (t : ℕ) (z : Cell) : Finset ℕ := pack t ⟨z, 0⟩

def spread (k t B : ℕ) (v : Cell → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ w ∈ tickets k t B, if pack t w = s then v w.1 else 0

def extendQ (k : ℕ) (U : CellValues) (t B : ℕ) : Row :=
  spread k t B (fun z => (U t B z : ℝ))

def cellEnergy (k : ℕ) (U : CellValues) (t B : ℕ) : ℚ :=
  (k.factorial : ℚ) * ∑ z ∈ cells k t B,
    (multiplicity t B z : ℚ) * (U t B z) ^ 2

variable {k t B : ℕ} {w : Ticket}

theorem first_ticket (hw : w ∈ tickets k t B) :
    (⟨w.1, 0⟩ : Ticket) ∈ tickets k t B := by
  obtain ⟨hc, hi⟩ := Finset.mem_sigma.mp hw
  have hp := Finset.mem_range.mp hi
  exact Finset.mem_sigma.mpr ⟨hc, Finset.mem_range.mpr
    (lt_of_le_of_lt (Nat.zero_le w.2) hp)⟩

theorem representative_mem (hk : 2 ≤ k) (hw : w ∈ tickets k t B) :
    representative t w.1 ∈ box k B :=
  pack_mem hk (first_ticket hw)

theorem pack_translate (t : ℕ) (w : Ticket) :
    pack t w = shift w.2 (representative t w.1) := by
  unfold representative shift pack
  rw [Finset.image_image]
  refine Finset.image_congr ?_
  intro d _
  change baseIndex t w + d = w.2 + (baseIndex t ⟨w.1, 0⟩ + d)
  simp only [baseIndex, Nat.add_zero]
  omega

theorem spread_pack (v : Cell → ℝ) (hw : w ∈ tickets k t B) :
    spread k t B v (pack t w) = v w.1 := by
  unfold spread
  rw [Finset.sum_eq_single_of_mem w hw]
  · exact if_pos rfl
  · intro u hu hne
    exact if_neg fun e => hne (pack_inj hu hw e)

theorem spread_outside (v : Cell → ℝ) {s : Finset ℕ}
    (ho : s ∉ (tickets k t B).image (pack t)) :
    spread k t B v s = 0 := by
  unfold spread
  apply Finset.sum_eq_zero
  intro u hu
  exact if_neg fun e => ho (Finset.mem_image.mpr ⟨u, hu, e⟩)

theorem spread_mass (hk : 2 ≤ k) (t B : ℕ) (v : Cell → ℝ) :
    mass k B (spread k t B v) =
      (k.factorial : ℝ) * ∑ z ∈ cells k t B, (multiplicity t B z : ℝ) * v z ^ 2 := by
  have hsub : (tickets k t B).image (pack t) ⊆ box k B := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    exact pack_mem hk hu
  unfold mass
  congr 1
  calc
    _ = ∑ s ∈ (tickets k t B).image (pack t), spread k t B v s ^ 2 := by
      symm
      refine Finset.sum_subset hsub ?_
      intro s _ ho
      rw [spread_outside v ho]
      norm_num
    _ = ∑ w ∈ tickets k t B, v w.1 ^ 2 := by
      rw [Finset.sum_image (pack_inj (k := k) (t := t) (B := B))]
      exact Finset.sum_congr rfl fun w hw => by rw [spread_pack v hw]
    _ = _ := by
      unfold tickets
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl ?_
      intro z _
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem cellEnergy_cast (hk : 2 ≤ k) (U : CellValues) (t B : ℕ) :
    (cellEnergy k U t B : ℝ) = mass k B (extendQ k U t B) := by
  have hsum (S : Finset Cell) (f : Cell → ℚ) :
      ((∑ z ∈ S, f z : ℚ) : ℝ) = ∑ z ∈ S, (f z : ℝ) :=
    map_sum (Rat.castHom ℝ) f S
  unfold extendQ
  rw [spread_mass hk, cellEnergy]
  simp only [Rat.cast_mul, Rat.cast_natCast, hsum, Rat.cast_pow]

theorem eventual_squares {P : ℕ → Prop} (hp : ∀ᶠ x in atTop, P x) :
    ∀ᶠ t : ℕ in atTop, P (t ^ 2) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 hp
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (2 : ℕ)] with t ht ht'
  exact hn _ (ht.trans (show t ≤ t ^ 2 by nlinarith))

/-- A pointwise square bound on the unpadded box is uniform in B. -/
theorem grid_of_pointwise {u : ArrayRow} {D : ℝ} (hd : 0 < D)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ t ^ 2 →
      ∀ s ∈ box k B, u t B s ^ 2 ≤ D * ((t : ℝ) ^ 2) ^ (1 + ε)) : GridAt k u := by
  intro ε he
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hu ε he)
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨(k.factorial : ℝ) * D, mul_pos hf hd, n, ?_⟩
  intro t ht _ B hB hb _
  have hc : (box k B).card ≤ B ^ k := by
    rw [box, Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_le_pow B k
  have hc' : ((box k B).card : ℝ) ≤ (B : ℝ) ^ k := by exact_mod_cast hc
  have hs : (∑ s ∈ box k B, u t B s ^ 2) ≤
      (B : ℝ) ^ k * (D * ((t : ℝ) ^ 2) ^ (1 + ε)) := by
    calc
      _ ≤ ∑ _s ∈ box k B, D * ((t : ℝ) ^ 2) ^ (1 + ε) :=
        Finset.sum_le_sum (hn t ht B hB hb)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc' (by positivity)
  exact (mul_le_mul_of_nonneg_left hs hf.le).trans_eq (by ring)

def diff (u v : ArrayRow) (t B : ℕ) (s : Finset ℕ) : ℝ := u t B s - v t B s

theorem grid_sub {u v : ArrayRow} (hu : GridAt k u) (hv : GridAt k v) :
    GridAt k (diff u v) := by
  refine grid_combine hu hv ?_
  intro t B s _
  unfold diff
  nlinarith only [sq_nonneg (u t B s + v t B s)]

theorem grid_iff_of_diff {u v : ArrayRow} (h : GridAt k (diff u v)) :
    GridAt k u ↔ GridAt k v := by
  constructor
  · intro hu
    refine grid_combine hu h ?_
    intro t B s _
    unfold diff
    nlinarith only [sq_nonneg (2 * u t B s - v t B s)]
  · intro hv
    refine grid_combine hv h ?_
    intro t B s _
    unfold diff
    nlinarith only [sq_nonneg (2 * v t B s - u t B s)]

def repRaw (k t B : ℕ) : Row :=
  spread k t B (fun z => chanError ⟨representative t z⟩ (t ^ 2))

/-- The box complement costs only the prime-power error. On the image,
subtracting the representative costs only the two short end intervals. -/
theorem representative_transfer (hk : 2 ≤ k) :
    GridAt k (diff squareRaw (repRaw k)) := by
  refine grid_of_pointwise (D := 1) zero_lt_one ?_
  intro ε he
  filter_upwards [variation_uniform k hk ε he,
    eventual_squares (obstructed_uniform k hk ε he),
    eventually_ge_atTop (2 : ℕ)] with t hv ho ht
  intro B _ hb s hs
  rw [one_mul]
  unfold diff squareRaw raw repRaw
  by_cases hm : s ∈ (tickets k t B).image (pack t)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    rw [spread_pack _ hw, pack_translate]
    exact hv _ (box_mono k hb (representative_mem hk hw)) w.2 (ticket_facts hw).2.2.1.le
  · rw [spread_outside _ hm, sub_zero]
    have h := ho s (box_mono k hb hs) (outside_obstruction hk ht hs hm)
    rw [Nat.cast_pow] at h
    exact h

theorem representative_iff_chan (hk : 2 ≤ k) :
    GridAt k (repRaw k) ↔ ChanAt k :=
  (grid_iff_of_diff (representative_transfer hk)).symm.trans (grid_iff_chan hk)

end MasterPackage.HardyLittlewood.Composite194
