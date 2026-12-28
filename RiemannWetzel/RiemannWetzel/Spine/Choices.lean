import RiemannWetzel.Spine.Counts

/-! Free coordinates, support and separation by an actual zero. -/
noncomputable section
namespace RiemannWetzel.Spectrum
open Filter Set
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {D : Spectrum} {b c : Config} {U : Set ℝ}

theorem active_cover (hid : D.Identifies) : J U ⊆ D.g '' D.active U := by
  intro t ht
  obtain ⟨k, hk⟩ := (hid.heights t).mp ht.1
  rcases D.cutoff t with h | ⟨i, hi, hu⟩
  · exact (h.not_ge ((D.sorted (Nat.zero_le k)).trans_eq hk)).elim
  have hki : k ≤ i := le_of_not_gt fun h =>
    hu.not_ge ((D.sorted (Nat.succ_le_of_lt h)).trans_eq hk)
  have he : D.g i = t := le_antisymm hi (hk.symm.trans_le (D.sorted hki))
  exact ⟨i, ⟨by rw [he]; exact ht, hi.trans_lt hu⟩, he⟩

theorem active_inf (hid : D.Identifies) (hu : (J U).Infinite) :
    (D.active U).Infinite :=
  fun hf => hu ((hf.image D.g).subset (active_cover hid))

theorem all_heights_infinite (hid : D.Identifies) : (J univ).Infinite := by
  intro hf
  obtain ⟨M, hM⟩ := hf.bddAbove
  obtain ⟨n, hn⟩ := (D.escapes.eventually (eventually_gt_atTop M)).exists
  have h : D.g n ∈ J univ :=
    ⟨(hid.heights _).mpr ⟨n,rfl⟩, D.g n + 1, by linarith, subset_univ _⟩
  exact hn.not_ge (hM h)

theorem room {i : ℕ} (hi : i ∈ D.active U) :
    ∃ r : ℝ, D.a i < r ∧ ∀ x ∈ Ioo (D.a i) r, D.canMove U i x := by
  classical
  obtain ⟨u, hu, hU⟩ := hi.1.2
  have hp := D.positive i
  have hm := hi.2
  have h₁ : D.a i < D.a (i+1) := by unfold a; nlinarith
  have h₂ : D.a i < u^2 := by unfold a; nlinarith
  refine ⟨min (D.a i + 1) (min (D.a (i+1)) (u^2)),
    lt_min (by linarith) (lt_min h₁ h₂), ?_⟩
  rintro x ⟨hx, hx'⟩
  obtain ⟨h₃, h₄⟩ := lt_min_iff.mp hx'
  obtain ⟨h₅, h₆⟩ := lt_min_iff.mp h₄
  unfold canMove
  rw [if_pos hi]
  exact ⟨hx, h₃, h₅, u, (Real.sqrt_lt ((D.a_pos i).trans hx).le (hp.trans hu).le).mpr h₆, hU⟩

theorem has_config (D : Spectrum) (U : Set ℝ) : ∃ b, D.allowed U b := by
  classical
  have hall (i : ℕ) : ∃ x, D.canMove U i x := by
    by_cases hi : i ∈ D.active U
    · obtain ⟨r, hr, h⟩ := room hi
      obtain ⟨x, h₁, h₂⟩ := exists_between hr
      exact ⟨x, h x ⟨h₁, h₂⟩⟩
    · exact ⟨D.a i, by simp only [canMove, if_neg hi]⟩
  exact Classical.axiomOfChoice hall

theorem active_strict (hb : D.allowed U b) {i : ℕ} (hi : i ∈ D.active U) :
    D.a i < b i ∧ b i < D.a (i+1) := by
  have hh := hb i
  unfold canMove at hh
  rw [if_pos hi] at hh
  exact ⟨hh.1, hh.2.2.1⟩

/-- No multiplicity theorem is required to decode a reserved coordinate. -/
theorem recover (hb : D.allowed U b) (hc : D.allowed U c)
    (he : D.curve b = D.curve c) {i : ℕ} (hi : i ∈ D.active U) : b i = c i := by
  obtain ⟨hl, hu⟩ := active_strict hb hi
  let z := half + (Real.sqrt (b i) : ℂ) * Complex.I
  have hz : (z - half)^2 = -(b i : ℂ) := by
    simp only [z, add_sub_cancel_left, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt ((D.a_pos i).trans hl).le, mul_neg_one]
  have hzero := (D.bx04_zero (allowed_box hb) z).mpr ⟨i, by rw [hz, neg_add_cancel]⟩
  rw [he] at hzero
  obtain ⟨j,hj⟩ := (D.bx04_zero (allowed_box hc) z).mp hzero
  rw [hz] at hj
  have hbc : b i = c j := Complex.ofReal_injective (by linear_combination -hj)
  rcases lt_trichotomy j i with h | rfl | h
  · exact (hl.not_ge (hbc.trans_le ((next_bound (allowed_box hc) j).trans
      (D.mono (Nat.succ_le_of_lt h))))).elim
  · exact hbc
  · exact (hu.not_ge (((D.mono (Nat.succ_le_of_lt h)).trans
      (allowed_box hc j).1).trans_eq hbc.symm)).elim

theorem free_coordinate (hid : D.Identifies) (hu : (J U).Nonempty) :
    ∃ i : ℕ, ∃ tag : Fn → ℝ, (∀ t : ℝ, ∃ b, D.allowed U b ∧ tag (D.curve b) = t) ∧
      ∀ b c, D.allowed U b → D.allowed U c → b i = c i → tag (D.curve b) = tag (D.curve c) := by
  classical
  obtain ⟨t,ht⟩ := hu
  obtain ⟨i,hi,_⟩ := active_cover hid ht
  obtain ⟨r,hr,hroom⟩ := room hi
  have hcard : Cardinal.mk ℝ = Cardinal.mk (Ioo (D.a i) r) :=
    Cardinal.mk_real.trans (Cardinal.mk_Ioo_real hr).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let enc : ℝ → ℝ := fun x => (e x).val
  have hen : Function.Injective enc := fun _ _ h => e.injective (Subtype.ext h)
  let coord : Fn → ℝ := fun f => if h : ∃ c, D.allowed U c ∧ D.curve c = f then h.choose i else 0
  have hcoord (b : Config) (hb : D.allowed U b) : coord (D.curve b) = b i := by
    have hh : ∃ c, D.allowed U c ∧ D.curve c = D.curve b := ⟨b, hb, rfl⟩
    dsimp only [coord]
    rw [dif_pos hh]
    exact recover hh.choose_spec.1 hb hh.choose_spec.2 hi
  refine ⟨i, fun f => Function.invFun enc (coord f), ?_, ?_⟩
  · intro x
    obtain ⟨a₀,h₀⟩ := D.has_config U
    let d := Function.update a₀ i (enc x)
    have hd : D.allowed U d := by
      intro j
      by_cases hj : j = i
      · subst j
        rw [show d i = enc x from Function.update_self _ _ _]
        exact hroom _ (e x).property
      · simpa only [d, Function.update_of_ne hj] using h₀ j
    refine ⟨d,hd,?_⟩
    change Function.invFun enc (coord (D.curve d)) = x
    rw [hcoord d hd, show d i = enc x from Function.update_self _ _ _]
    exact Function.leftInverse_invFun hen x
  · intro b c hb hc h
    change Function.invFun enc (coord (D.curve b)) = Function.invFun enc (coord (D.curve c))
    rw [hcoord b hb, hcoord c hc, h]

theorem block_data (hid : D.Identifies) (hu : (J U).Nonempty)
    (h : LocalBlock (D.allowed U) D.curve) : BlockData (D.allowed U) D.curve where
  reserved := free_coordinate hid hu
  coordinatewise := by
    intro b hb i
    obtain ⟨c,hc,he⟩ := hb i
    rw [he]
    exact hc i
  observations := D.curve_jet_continuity fun _ hb => allowed_box hb
  localBlock := h

end RiemannWetzel.Spectrum
end
