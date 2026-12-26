import HLChan.Composite194.Spine.Rows

/-!
Each representative contributes once for each admissible translate in its
cell, including the final truncated cell. Embed that finite family into
the project's zero-based full box and pad the complement by zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Composite194

abbrev Ticket := Sigma (fun _ : Cell => ℕ)

def tickets (k t B : ℕ) : Finset Ticket :=
  (cells k t B).sigma (fun z => Finset.range (multiplicity t B z))

def baseIndex (t : ℕ) (w : Ticket) : ℕ := w.1.2 * t + w.2

def pack (t : ℕ) (w : Ticket) : Finset ℕ :=
  (insert 0 w.1.1).image (fun d => baseIndex t w + d)

def box (k B : ℕ) : Finset (Finset ℕ) := (Finset.range B).powersetCard k

variable {k t B : ℕ} {w : Ticket}

theorem ticket_facts (hw : w ∈ tickets k t B) :
    w.1.1 ⊆ Finset.Ico 1 B ∧ w.1.1.card = k - 1 ∧ w.2 < t ∧
      baseIndex t w + diameter w.1.1 < B := by
  obtain ⟨hc, hi⟩ := Finset.mem_sigma.mp hw
  obtain ⟨hpair, _⟩ := Finset.mem_filter.mp hc
  obtain ⟨hs, he⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hpair).1
  have hn := Finset.mem_range.mp hi
  change w.2 < min t (B - diameter w.1.1 - w.1.2 * t) at hn
  have h₁ := lt_min_iff.mp hn
  refine ⟨hs, he, h₁.1, ?_⟩
  unfold baseIndex
  omega

theorem pack_mem (hk : 2 ≤ k) (hw : w ∈ tickets k t B) : pack t w ∈ box k B := by
  obtain ⟨hs, he, _, hlt⟩ := ticket_facts hw
  have hn : 0 ∉ w.1.1 := by
    intro h0
    have := (Finset.mem_Ico.mp (hs h0)).1
    omega
  apply Finset.mem_powersetCard.mpr
  constructor
  · intro j hj
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
    have hd' : d ≤ diameter w.1.1 := by
      rcases Finset.mem_insert.mp hd with rfl | hm
      · exact Nat.zero_le _
      · exact Finset.le_sup (f := id) hm
    exact Finset.mem_range.mpr (by omega)
  · unfold pack
    have hinj : Function.Injective (fun d : ℕ => baseIndex t w + d) :=
      fun _ _ h => Nat.add_left_cancel h
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_insert_of_notMem hn, he]
    omega

private theorem base_le {v : Ticket} (e : pack t w = pack t v) :
    baseIndex t w ≤ baseIndex t v := by
  have h : baseIndex t v ∈ pack t v :=
    Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, Nat.add_zero _⟩
  rw [← e] at h
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp h
  omega

private theorem gap_subset {v : Ticket} (hw : w ∈ tickets k t B)
    (e : pack t w = pack t v) : w.1.1 ⊆ v.1.1 := by
  have he := le_antisymm (base_le e) (base_le e.symm)
  intro d hd
  have hpos := (Finset.mem_Ico.mp ((ticket_facts hw).1 hd)).1
  have hm : baseIndex t w + d ∈ pack t w :=
    Finset.mem_image.mpr ⟨d, Finset.mem_insert_of_mem hd, rfl⟩
  rw [e, he] at hm
  obtain ⟨j, hj, hjd⟩ := Finset.mem_image.mp hm
  have h : j = d := Nat.add_left_cancel hjd
  subst j
  exact (Finset.mem_insert.mp hj).resolve_left (by omega)

private theorem index_le {v : Ticket} (hv : v ∈ tickets k t B)
    (e : pack t w = pack t v) : w.1.2 ≤ v.1.2 := by
  have hb := base_le e
  have hi := (ticket_facts hv).2.2.1
  by_contra hn
  have hmul := Nat.mul_le_mul_right t (show v.1.2 + 1 ≤ w.1.2 by omega)
  rw [Nat.add_mul, one_mul] at hmul
  unfold baseIndex at hb
  omega

theorem pack_inj : Set.InjOn (pack t) (↑(tickets k t B) : Set Ticket) := by
  intro u hu v hv e
  have hs := Finset.Subset.antisymm (gap_subset hu e) (gap_subset hv e.symm)
  have hj := le_antisymm (index_le hv e) (index_le hu e.symm)
  have hc : u.1 = v.1 := Prod.ext hs hj
  have he := le_antisymm (base_le e) (base_le e.symm)
  unfold baseIndex at he
  rw [hj] at he
  have hi : u.2 = v.2 := Nat.add_left_cancel he
  exact Sigma.ext hc (heq_of_eq hi)

def embedded (k t B : ℕ) (s : Finset ℕ) : ℤ :=
  ∑ w ∈ tickets k t B, if pack t w = s then signedRow k t B w.1 else 0

theorem embedded_pack (hw : w ∈ tickets k t B) :
    embedded k t B (pack t w) = signedRow k t B w.1 := by
  unfold embedded
  rw [Finset.sum_eq_single_of_mem w hw]
  · exact if_pos rfl
  · intro v hv hn
    exact if_neg fun e => hn (pack_inj hv hw e)

theorem embedded_outside {s : Finset ℕ}
    (hs : s ∉ (tickets k t B).image (pack t)) : embedded k t B s = 0 := by
  apply Finset.sum_eq_zero
  intro w hw
  exact if_neg fun e => hs (Finset.mem_image.mpr ⟨w, hw, e⟩)

private theorem cast_square (z : ℤ) :
    ((z ^ 2).toNat : ℝ) = (z : ℝ) ^ 2 := by
  have h : (((z ^ 2).toNat : ℤ) : ℝ) = (z : ℝ) ^ 2 := by
    rw [Int.toNat_of_nonneg (sq_nonneg z), Int.cast_pow]
  simpa only [Int.cast_natCast] using h

/-- Exact, with no error term and no counting assumption. -/
theorem numerator_eq (hk : 2 ≤ k) (t B : ℕ) :
    (numerator k t B : ℝ) =
      (k.factorial : ℝ) * ∑ s ∈ box k B, (embedded k t B s : ℝ) ^ 2 := by
  have hsub : (tickets k t B).image (pack t) ⊆ box k B := by
    intro s hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
    exact pack_mem hk hv
  have hsum : (∑ s ∈ box k B, (embedded k t B s : ℝ) ^ 2) =
      ∑ w ∈ tickets k t B, (signedRow k t B w.1 : ℝ) ^ 2 := by
    calc
      _ = ∑ s ∈ (tickets k t B).image (pack t), (embedded k t B s : ℝ) ^ 2 := by
        symm
        refine Finset.sum_subset hsub ?_
        intro s _ hn
        rw [embedded_outside hn]
        norm_num
      _ = _ := by
        rw [Finset.sum_image (pack_inj (k := k) (t := t) (B := B))]
        exact Finset.sum_congr rfl fun v hv => by rw [embedded_pack hv]
  rw [hsum, numerator, Nat.cast_mul, Nat.cast_sum]
  congr 1
  unfold tickets
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro z _
  simp only [Nat.cast_mul, cast_square, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end MasterPackage.HardyLittlewood.Composite194
