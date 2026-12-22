import URHCXReciprocal.Spine.Growth

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-- Numbering starts at 0. h is the number of rows in this packet. -/
def CX_REC (rows : ℕ → Test) : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ k : ℕ, 1 ≤ k ∧
    (∑ i ∈ Finset.range h, energy (rows i) (h*k)) ≤ 4^k

theorem packet_order_at {rows : ℕ → Test} (i : ℕ)
    (detect : Detects (rows i)) (packet : CX_REC rows) (z : ℂ) (hz : Right z) :
    (rows i).newOrd z ≤ (rows i).refOrd z := by
  apply le_of_not_gt
  intro bad
  obtain ⟨d, Q, hd, grows⟩ := detect ⟨z, hz, bad⟩
  let h := i + d + Q
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hi : i < h := by dsimp [h]; omega
  have dh : d ≤ h := by dsimp [h]; omega
  have qh : Q ≤ h := by dsimp [h]; omega
  obtain ⟨k, hk, upper⟩ := packet h hh
  have hq : h ≤ h*k := by simpa using Nat.mul_le_mul_left h hk
  have kd : k ≤ h*k/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right k dh
  have one : energy (rows i) (h*k) ≤
      ∑ j ∈ Finset.range h, energy (rows j) (h*k) := by
    exact Finset.single_le_sum (f := fun j : ℕ => energy (rows j) (h*k))
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  have lower : (4 : ℕ)^k ≤ 4^(h*k/d) :=
    Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) kd
  exact (not_lt_of_ge (le_trans (le_trans one upper) lower))
    (grows (h*k) (le_trans qh hq))

theorem packet_order {rows : ℕ → Test} (detect : ∀ i, Detects (rows i))
    (packet : CX_REC rows) (i : ℕ) (z : ℂ) (hz : Right z) :
    (rows i).newOrd z ≤ (rows i).refOrd z :=
  packet_order_at i (detect i) packet z hz

/-- A common cutoff exists for a fixed finite set. Its value need not be
uniform in the conductor, the rank, the row or the length of the packet. -/
private theorem common_cutoff {P : ℕ → ℕ → Prop}
    (event : ∀ i, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → P i k) (s : Finset ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i ∈ s, P i k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨A, old⟩ := ih
    obtain ⟨B, newRow⟩ := event i
    refine ⟨A+B, ?_⟩
    intro k hk j hj
    rcases Finset.mem_insert.mp hj with eq | inside
    · subst j
      exact newRow k (by omega)
    · exact old k (by omega) j inside

theorem packet_of_quiet {rows : ℕ → Test} (quiet : ∀ i, Quiet (rows i)) :
    CX_REC rows := by
  intro h hh
  obtain ⟨K, cut⟩ := common_cutoff
    (P := fun i k => h * energy (rows i) (h*k) ≤ 4^k)
    (fun i => quiet i h hh) (Finset.range h)
  let k := K+1
  refine ⟨k, Nat.succ_pos _, ?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ hh
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range h, (4 : ℕ)^k :=
      Finset.sum_le_sum (cut k (Nat.le_succ K))
    _ = h * 4^k := by simp

/-- All finite lists, with repetition, encoded as prefixes of sequences.
This can be used on a row type with no enumeration. -/
def CX_ALL {ι : Type*} (rows : ι → Test) : Prop :=
  ∀ pick : ℕ → ι, CX_REC (fun j => rows (pick j))

variable {ι : Type*}

def Covers (rows : ι → Test) (b f : ℂ → ℤ) : Prop :=
  ∃ i, (rows i).refOrd = b ∧ (rows i).newOrd = f

def Transfers (rows : ι → Test) : Prop :=
  ∀ b f : ℂ → ℤ, Covers rows b f → UnitOn b → NoZero f

def OrderBound (rows : ι → Test) : Prop :=
  ∀ i z, Right z → (rows i).newOrd z ≤ (rows i).refOrd z

theorem transfers_of_order {rows : ι → Test} (order : OrderBound rows) :
    Transfers rows := by
  rintro b f ⟨i, hb, hf⟩ old z hz
  have h := order i z hz
  rw [hb, hf, old z hz] at h
  exact h

theorem order_of_all {rows : ι → Test}
    (detect : ∀ i, Detects (rows i)) (all : CX_ALL rows) : OrderBound rows := by
  intro i z hz
  exact packet_order (rows := fun _ => rows i)
    (fun _ => detect i) (all (fun _ => i)) 0 z hz

theorem all_of_quiet {rows : ι → Test} (quiet : ∀ i, Quiet (rows i)) :
    CX_ALL rows := by
  intro pick
  exact packet_of_quiet (rows := fun j => rows (pick j)) (fun j => quiet (pick j))

theorem clear_of_noZero {F : Row} (h : NoZero F.order) : F.Clear := by
  intro z hz
  have a : (F.zeros z : ℤ) ≤ 0 := h z hz
  omega

end URHCXSpine.Reciprocal
end
