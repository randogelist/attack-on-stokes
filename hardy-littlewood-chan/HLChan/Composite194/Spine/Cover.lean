import HLChan.Composite194.Spine.Cells
import HLChan.Composite194.Spine.Translation

/-! Every pattern omitted by the ticket embedding has a local obstruction. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open scoped Classical

namespace MasterPackage.HardyLittlewood.Composite194

private theorem obstruction_of_gap_failure (k a : ℕ) (g : Finset ℕ)
    (hf : ¬ gapAdmissible k g) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧
      ∀ n : ℕ, ∃ i ∈ shift a (insert 0 g), (n + i) % p = 0 := by
  by_contra ho
  apply hf
  intro p hpk hp
  by_contra hcount
  have hsub : (insert 0 g).image (fun d => d % p) ⊆ Finset.range p := by
    intro r hr
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt d hp.pos)
  have hall := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range]
    exact le_of_not_gt hcount)
  apply ho
  refine ⟨p, hp, (Finset.mem_Icc.mp hpk).2, ?_⟩
  intro n
  have hr : (p - (n + a) % p) % p ∈ (insert 0 g).image (fun d => d % p) := by
    rw [hall]
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  obtain ⟨d, hd, he⟩ := Finset.mem_image.mp hr
  change d % p = (p - (n + a) % p) % p at he
  have hc : (n + a) % p + (p - (n + a) % p) = p := by
    have := Nat.mod_lt (n + a) hp.pos
    omega
  refine ⟨a + d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
  rw [← Nat.add_assoc, Nat.add_mod (n + a) d p, he, Nat.add_mod_mod, hc, Nat.mod_self]

private theorem pack_shift {k t B a : ℕ} {g : Finset ℕ}
    (ht : 2 ≤ t) (hsub : g ⊆ Finset.Ico 1 B) (hcard : g.card = k - 1)
    (hfit : a + diameter g < B) (had : gapAdmissible k g) :
    shift a (insert 0 g) ∈ (tickets k t B).image (pack t) := by
  have hsplit : a / t * t + a % t = a := Nat.div_add_mod' a t
  have hq : a / t < B := lt_of_le_of_lt (Nat.div_le_self a t) (by omega)
  have hr : a % t < t := Nat.mod_lt a (by omega)
  have hcell : (g, a / t) ∈ cells k t B := by
    unfold cells
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, Finset.mem_range.mpr hq⟩, ?_⟩
    change a / t * t + diameter g < B ∧ gapAdmissible k g
    exact ⟨by omega, had⟩
  let w : Ticket := ⟨(g, a / t), a % t⟩
  have hw : w ∈ tickets k t B := by
    unfold tickets
    refine Finset.mem_sigma.mpr ⟨hcell, Finset.mem_range.mpr ?_⟩
    change a % t < min t (B - diameter g - a / t * t)
    exact lt_min_iff.mpr ⟨hr, by omega⟩
  refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
  change shift (a / t * t + a % t) (insert 0 g) = shift a (insert 0 g)
  rw [hsplit]

/-- Normalize by the least shift. If the gaps miss a residue at every
small prime then quotient and remainder give a ticket, including in the
last cell. Otherwise a single prime obstructs all translates. -/
theorem outside_obstruction {k t B : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    {s : Finset ℕ} (hs : s ∈ box k B)
    (ho : s ∉ (tickets k t B).image (pack t)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ ∀ n : ℕ, ∃ i ∈ s, (n + i) % p = 0 := by
  obtain ⟨hbox, hcard⟩ := Finset.mem_powersetCard.mp hs
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  let a := s.min' hne
  have ha : a ∈ s := Finset.min'_mem s hne
  have haB : a < B := Finset.mem_range.mp (hbox ha)
  have hmin : ∀ i ∈ s, a ≤ i := fun i hi => Finset.min'_le s i hi
  let u := s.image (fun i => i - a)
  let g := u.erase 0
  have hzero : 0 ∈ u := Finset.mem_image.mpr ⟨a, ha, Nat.sub_self a⟩
  have hinsert : insert 0 g = u := Finset.insert_erase hzero
  have hshift : shift a (insert 0 g) = s := by
    rw [hinsert]
    unfold shift
    ext i
    constructor
    · intro hi
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨j, hj, hjd⟩ := Finset.mem_image.mp hd
      change j - a = d at hjd
      have := hmin j hj
      change a + d ∈ s
      rw [show a + d = j by omega]
      exact hj
    · intro hi
      have := hmin i hi
      exact Finset.mem_image.mpr
        ⟨i - a, Finset.mem_image.mpr ⟨i, hi, rfl⟩, by omega⟩
  have hroom (d : ℕ) (hd : d ∈ g) : a + d < B := by
    have hm : a + d ∈ shift a (insert 0 g) :=
      Finset.mem_image.mpr ⟨d, Finset.mem_insert_of_mem hd, rfl⟩
    rw [hshift] at hm
    exact Finset.mem_range.mp (hbox hm)
  have hsub : g ⊆ Finset.Ico 1 B := by
    intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have := hroom d hd
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsize : g.card = k - 1 := by
    have hz : 0 ∉ g := Finset.notMem_erase 0 u
    have hc := shift_card a (insert 0 g)
    rw [hshift, hcard, Finset.card_insert_of_notMem hz] at hc
    omega
  have hfit : a + diameter g < B := by
    have hsup : diameter g ≤ B - a - 1 := by
      unfold diameter
      refine Finset.sup_le ?_
      intro d hd
      change d ≤ B - a - 1
      have := hroom d hd
      omega
    omega
  have hf : ¬ gapAdmissible k g := by
    intro had
    have hm := pack_shift ht hsub hsize hfit had
    rw [hshift] at hm
    exact ho hm
  have hp := obstruction_of_gap_failure k a g hf
  rw [hshift] at hp
  exact hp

end MasterPackage.HardyLittlewood.Composite194
