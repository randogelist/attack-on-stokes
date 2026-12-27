import Erdos128Transfer.Spine.Certificates

/-!
BX26.11. The ten actual choices on five blocks. A block can carry
fractional mass at each vertex. All block masses are in units of 160.
Each pair of rows selects the same two full classes, interchanging
which one is consecutive to the partial class.
-/

noncomputable section
open Finset
namespace Erdos128Transfer.Pentagon.Counts

abbrev Label := Fin 5
abbrev Row := Fin 10

def attached : Row → Label := ![0,2,1,3,2,4,3,0,4,1]
def other : Row → Label := ![2,0,3,1,4,2,0,3,1,4]
def third : Row → Label := ![4,3,0,4,1,0,2,1,3,2]
def nextOne : Label → Label := ![1,2,3,4,0]
def nextTwo : Label → Label := ![2,3,4,0,1]

/-- Origins of the two chords AB and BC, and of the cycle edge AC. -/
def firstChord : Row → Label := ![0,0,1,1,2,2,3,3,4,4]
def secondChord : Row → Label := ![2,3,3,4,4,0,0,1,1,2]
def cycleEdge : Row → Label := ![4,2,0,3,1,4,2,0,3,1]

def full (s : Label → ℝ) (k : Row) := s (attached k) + s (other k)
def fill (s : Label → ℝ) (k : Row) := (80 - full s k) / s (third k)
def reference (s : Label → ℝ) (k : Row) := s (attached k) * (80 - full s k)

def mask (s : Label → ℝ) (k : Row) (i : Label) : ℝ :=
  (if i = attached k then 1 else 0) + (if i = other k then 1 else 0) +
  (if i = third k then fill s k else 0)

structure Sizes (s : Label → ℝ) : Prop where
  total : ∑ i, s i = 160
  single : ∀ i, 31 ≤ s i ∧ s i ≤ 34
  double : ∀ i, 62 ≤ s i + s (nextTwo i) ∧ s i + s (nextTwo i) ≤ 65

-- Check the table on finite labels before applying weights or graph pairings.
private theorem first_positions : ∀ k : Row,
    (attached k = firstChord k ∧ other k = nextTwo (firstChord k)) ∨
    (attached k = nextTwo (firstChord k) ∧ other k = firstChord k) := by decide

private theorem second_positions : ∀ k : Row,
    (other k = secondChord k ∧ third k = nextTwo (secondChord k)) ∨
    (other k = nextTwo (secondChord k) ∧ third k = secondChord k) := by decide

private theorem cycle_positions : ∀ k : Row,
    (attached k = cycleEdge k ∧ third k = nextOne (cycleEdge k)) ∨
    (attached k = nextOne (cycleEdge k) ∧ third k = cycleEdge k) := by decide

theorem full_bounds {s : Label → ℝ} (h : Sizes s) (k : Row) :
    62 ≤ full s k ∧ full s k ≤ 65 := by
  have he : full s k = s (firstChord k) + s (nextTwo (firstChord k)) := by
    unfold full
    rcases first_positions k with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, add_comm]
  rw [he]
  exact h.double _

theorem fill_bounds {s : Label → ℝ} (h : Sizes s) (k : Row) :
    15/34 ≤ fill s k ∧ fill s k ≤ 18/31 ∧
      full s k + s (third k) * fill s k = 80 := by
  obtain ⟨hl,hu⟩ := full_bounds h k
  exact fill_fraction hl hu (h.single _).1 (h.single _).2

private theorem sum_rows (f : Row → ℝ) :
    ∑ k, f k = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
      (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp [Row, Fin.sum_univ_succ]

private theorem sum_labels (f : Label → ℝ) :
    ∑ k, f k = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Label, Fin.sum_univ_succ]

theorem full_mean {s : Label → ℝ} (h : Sizes s) :
    ∑ k, (full s k - 64) = 0 := by
  have ht := h.total
  rw [sum_labels] at ht
  rw [sum_rows]
  change s 0 + s 2 - 64 + (s 2 + s 0 - 64 +
    (s 1 + s 3 - 64 + (s 3 + s 1 - 64 +
    (s 2 + s 4 - 64 + (s 4 + s 2 - 64 +
    (s 3 + s 0 - 64 + (s 0 + s 3 - 64 +
    (s 4 + s 1 - 64 + (s 1 + s 4 - 64))))))))) = 0
  linarith only [ht]

theorem reference_sum (s : Label → ℝ) :
    ∑ k, reference s k = ∑ k, ideal (full s k) := by
  rw [sum_rows, sum_rows]
  have pair (a b : ℝ) :
      a * (80 - (a+b)) + b * (80 - (b+a)) = ideal (a+b) + ideal (b+a) := by
    unfold ideal
    ring
  have aux (k l : Row) (h₁ : attached k = other l) (h₂ : other k = attached l) :
      reference s k + reference s l = ideal (full s k) + ideal (full s l) := by
    unfold reference full
    rw [h₁, h₂]
    exact pair _ _
  linear_combination aux 0 1 rfl rfl + aux 2 3 rfl rfl + aux 4 5 rfl rfl +
    aux 6 7 rfl rfl + aux 8 9 rfl rfl

/-- Inside-block errors appear four times at full mass and twice at
partial mass squared. Each chord occurs twice full and twice mixed.
Every missing consecutive edge occurs in two mixed positions. -/
def envelope (inside chord lost : Label → ℝ) (k : Row) : ℝ :=
  inside (attached k) + inside (other k) + (18/31)^2 * inside (third k) +
  chord (firstChord k) + (18/31) * chord (secondChord k) -
  (15/34) * lost (cycleEdge k)

set_option maxHeartbeats 800000 in
theorem exposure_identity (inside chord lost : Label → ℝ) :
    ∑ k, envelope inside chord lost k =
      (4 + 2*(18/31)^2) * (∑ i, inside i) +
      (2 + 2*(18/31)) * (∑ i, chord i) -
      2*(15/34) * (∑ i, lost i) := by
  rw [sum_rows, sum_labels, sum_labels, sum_labels]
  let e (a b c d f g : Label) := inside a + inside b + (18/31)^2 * inside c +
    chord d + (18/31) * chord f - (15/34) * lost g
  change e 0 2 4 0 2 4 + (e 2 0 3 0 3 2 +
    (e 1 3 0 1 3 0 + (e 3 1 4 1 4 3 +
    (e 2 4 1 2 4 1 + (e 4 2 0 2 0 4 +
    (e 3 0 2 3 0 2 + (e 0 3 1 3 1 0 +
    (e 4 1 3 4 1 3 + e 1 4 2 4 2 1)))))))) = _
  dsimp only [e]
  ring

theorem incidence {s : Label → ℝ} {cost : Row → ℝ}
    (inside chord lost : Label → ℝ) (hc : ∀ i, 0 ≤ chord i)
    (hrow : ∀ k, cost k - reference s k ≤ envelope inside chord lost k) :
    (∑ k, (cost k - ideal (full s k))) ≤
      10 * (extraRate * ((∑ i, inside i) + (∑ i, chord i)) -
        (3/34) * (∑ i, lost i)) := by
  have h := sum_le_sum (s := univ) (fun k _ => hrow k)
  rw [sum_sub_distrib, reference_sum, exposure_identity] at h
  rw [sum_sub_distrib]
  have hp : 0 ≤ ∑ i, chord i := sum_nonneg fun i _ => hc i
  unfold extraRate
  linarith only [h, hp]

section Blocks

variable {ι : Type*} [Fintype ι]
variable (G : Graph ι) (W : Label → ι → ℝ)

def size (i : Label) := mass (W i)
def raw (k : Row) : ι → ℝ :=
  W (attached k) + W (other k) + fill (size W) k • W (third k)
def trial (k : Row) : ι → ℝ := (1/160 : ℝ) • raw W k

def inside (i : Label) := G.cost (W i)
def chord (i : Label) := G.pair (W i) (W (nextTwo i))
def lost (i : Label) := size W i * size W (nextOne i) - G.pair (W i) (W (nextOne i))

theorem trial_mask (k : Row) (v : ι) :
    trial W k v = (∑ i, mask (size W) k i * W i v) / 160 := by
  simp only [trial, raw, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mask,
    add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul]
  simp
  ring

private theorem triple_le (u : Label → ℝ) (hu : ∀ i, 0 ≤ u i) (k : Row) :
    u (attached k) + u (other k) + u (third k) ≤ ∑ i, u i := by
  rw [sum_labels]
  have h (a b c d e : Label)
      (he : u a + u b + u c + u d + u e = u 0 + (u 1 + (u 2 + (u 3 + u 4)))) :
      u a + u b + u c ≤ u 0 + (u 1 + (u 2 + (u 3 + u 4))) := by linarith [hu d, hu e]
  fin_cases k
  · exact h 0 2 4 1 3 (by ring)
  · exact h 2 0 3 1 4 (by ring)
  · exact h 1 3 0 2 4 (by ring)
  · exact h 3 1 4 0 2 (by ring)
  · exact h 2 4 1 0 3 (by ring)
  · exact h 4 2 0 1 3 (by ring)
  · exact h 3 0 2 1 4 (by ring)
  · exact h 0 3 1 2 4 (by ring)
  · exact h 4 1 3 0 2 (by ring)
  · exact h 1 4 2 0 3 (by ring)

theorem trial_half {w : ι → ℝ} (hW : ∀ i, 0 ≤ W i)
    (ht : ∀ v, ∑ i, W i v = 160 * w v)
    (hs : Sizes (size W)) (k : Row) : Half w (trial W k) := by
  obtain ⟨hlo,hhi,he⟩ := fill_bounds hs k
  have hf : 0 ≤ fill (size W) k := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro v
    change 0 ≤ (1/160 : ℝ) * (W (attached k) v + W (other k) v +
      fill (size W) k * W (third k) v)
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (hW _ v) (hW _ v)) (mul_nonneg hf (hW _ v)))
  · intro v
    have h := triple_le (fun i => W i v) (fun i => hW i v) k
    rw [ht] at h
    have hp := mul_le_mul_of_nonneg_right
      (show fill (size W) k ≤ 1 by linarith) (show 0 ≤ W (third k) v from hW _ v)
    change (1/160 : ℝ) * (W (attached k) v + W (other k) v +
      fill (size W) k * W (third k) v) ≤ w v
    linarith only [h, hp]
  · unfold trial raw
    rw [mass_smul, mass_add, mass_add, mass_smul]
    change (1/160 : ℝ) * (full (size W) k + fill (size W) k * size W (third k)) = 1/2
    rw [mul_comm (fill (size W) k), he]
    norm_num

theorem chord_nonneg (hW : ∀ i, 0 ≤ W i) (i : Label) :
    0 ≤ chord G W i := by
  unfold chord Graph.pair
  exact sum_nonneg fun v _ => mul_nonneg (hW _ v) (G.degree_nonneg (hW _) v)

theorem lost_nonneg (hW : ∀ i, 0 ≤ W i) (i : Label) :
    0 ≤ lost G W i := by
  unfold lost size
  apply sub_nonneg.mpr
  apply G.pair_le_max (hW _)
  intro v
  unfold Graph.degree mass
  apply sum_le_sum
  intro u _
  rcases G.bit v u with hz | ho
  · rw [hz, zero_mul]
    exact hW _ u
  · simp [ho]

theorem edge_positions (k : Row) :
    G.pair (W (attached k)) (W (other k)) = chord G W (firstChord k) ∧
    G.pair (W (other k)) (W (third k)) = chord G W (secondChord k) ∧
    G.pair (W (attached k)) (W (third k)) =
      size W (attached k) * size W (third k) - lost G W (cycleEdge k) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold chord
    rcases first_positions k with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, G.pair_comm]
  · unfold chord
    rcases second_positions k with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, G.pair_comm]
  · unfold lost
    rcases cycle_positions k with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · rw [ha, hc, sub_sub_cancel]
    · rw [ha, hc, G.pair_comm, mul_comm, sub_sub_cancel]

set_option maxHeartbeats 800000 in
theorem row_estimate (hW : ∀ i, 0 ≤ W i) (hs : Sizes (size W)) (k : Row) :
    160^2 * G.cost (trial W k) - reference (size W) k ≤
      envelope (inside G W) (chord G W) (lost G W) k := by
  obtain ⟨hab,hbc,hac⟩ := edge_positions G W k
  obtain ⟨hl,hu,he⟩ := fill_bounds hs k
  have hf : fill (size W) k ^ 2 ≤ (18/31 : ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 18/31 + fill (size W) k by linarith)]
  have hi := mul_le_mul_of_nonneg_right hf (G.cost_nonneg (hW (third k)))
  have hj := mul_le_mul_of_nonneg_right hu (chord_nonneg G W hW (secondChord k))
  have hk := mul_le_mul_of_nonneg_right hl (lost_nonneg G W hW (cycleEdge k))
  have hv := congrArg (fun z : ℝ => size W (attached k) * z) he
  unfold trial raw
  rw [G.cost_smul, G.cost_add, G.cost_add, G.cost_smul, G.pair_smul_right,
      G.pair_add_left, hab, hbc, hac]
  unfold reference envelope inside
  nlinarith only [hi, hj, hk, hv]

theorem graph_incidence (hW : ∀ i, 0 ≤ W i) (hs : Sizes (size W)) :
    (∑ k, (160^2 * G.cost (trial W k) - ideal (full (size W) k))) ≤
      10 * (extraRate * ((∑ i, inside G W i) + (∑ i, chord G W i)) -
        (3/34) * (∑ i, lost G W i)) := by
  exact incidence _ _ _ (chord_nonneg G W hW) (row_estimate G W hW hs)

theorem sparse_of_partition {w : ι → ℝ} (hW : ∀ i, 0 ≤ W i)
    (ht : ∀ v, ∑ i, W i v = 160 * w v) (hs : Sizes (size W))
    (h27 : (∑ i, inside G W i) + (∑ i, chord G W i) ≤
      (5/32 + 1/31) * (∑ i, lost G W i)) :
    ∃ y, Half w y ∧ G.cost y ≤ 1/50 := by
  have hl : 0 ≤ ∑ i, lost G W i := sum_nonneg fun i _ => lost_nonneg G W hW i
  obtain ⟨k, hk⟩ := ten_choice_witness (full (size W))
    (fun j => 160^2 * G.cost (trial W j)) _ _ (full_mean hs)
    hl h27 (graph_incidence G W hW hs)
  refine ⟨trial W k, trial_half W hW ht hs k, ?_⟩
  linarith only [hk]

end Blocks
end Erdos128Transfer.Pentagon.Counts
