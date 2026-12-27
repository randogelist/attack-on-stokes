import HLChan.PrimeRoot.Spine.Step

/-!
Two distinct entries from the same successor chain satisfy a short
remainder condition. For fixed gap h this condition alone leaves at
most 2t positive lower entries when h ≤ t².
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical

namespace MasterPackage.HardyLittlewood.PrimeRoot

/-- A necessary arithmetic condition for r to be a proper descendant of q. -/
def Along (q r : ℕ) : Prop :=
  ∃ d b : ℕ, 1 ≤ b ∧ b ≤ d ∧ r = (d + 1) * q + b

theorem Along.lt {q r : ℕ} (h : Along q r) : q < r := by
  obtain ⟨d, b, hb, _, he⟩ := h
  rw [add_mul, one_mul] at he
  omega

theorem Along.trans {q r s : ℕ} (hqr : Along q r) (hrs : Along r s) : Along q s := by
  obtain ⟨d, b, hb, hbd, he⟩ := hqr
  obtain ⟨e, c, hc, hce, hf⟩ := hrs
  refine ⟨(e + 1) * d + e, (e + 1) * b + c, by omega, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ hbd) hce
  · rw [hf, he]
    ring

theorem step_prime {q : ℕ} (hq3 : 3 ≤ q) : (step q).Prime := by
  have hpow : (2 : ℕ) ^ 3 ≤ 2 ^ q :=
    pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hq3
  have hbig : 8 ≤ (2 : ℕ) ^ q := hpow
  exact Nat.minFac_prime (show (2 : ℕ) ^ q - 1 ≠ 1 by omega)

theorem along_step {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) : Along q (step q) := by
  obtain ⟨m, hm, he⟩ := progression hq hq3 (step_prime hq3) (step_dvd q)
  refine ⟨2 * m - 1, 1, le_rfl, by omega, ?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ 2 * m by omega)]
  exact he

theorem Along.next_step {q r : ℕ} (h : Along q r) (hr : r.Prime) (hr3 : 3 ≤ r) :
    Along q (step r) :=
  h.trans (along_step hr hr3)

theorem step_iterate_valid {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (i : ℕ) :
    (step^[i] q).Prime ∧ 3 ≤ step^[i] q := by
  induction i generalizing q with
  | zero => exact ⟨hq, hq3⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_prime hq3) (hq3.trans (along_step hq hq3).lt.le)

theorem along_iterate {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (i : ℕ) :
    Along q (step^[i + 1] q) := by
  induction i generalizing q with
  | zero => exact along_step hq hq3
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h := along_step hq hq3
    exact h.trans (ih (step_prime hq3) (hq3.trans h.lt.le))

theorem along_iterate_of_lt {p i j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hij : i < j) :
    Along (step^[i] p) (step^[j] p) := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, j = (a + 1) + i := ⟨j - i - 1, by omega⟩
  obtain ⟨hq, hq3⟩ := step_iterate_valid hp hp3 i
  rw [ha, Function.iterate_add_apply]
  exact along_iterate hq hq3 a

/-- A common seed is enough. Its minimality as a root is unnecessary. -/
theorem along_of_shared_seed {p i j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hlt : step^[i] p < step^[j] p) : Along (step^[i] p) (step^[j] p) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact along_iterate_of_lt hp hp3 hij
  · subst j
    exact False.elim ((lt_irrefl _) hlt)
  · exact False.elim ((not_lt_of_ge (along_iterate_of_lt hp hp3 hij).lt.le) hlt)

/-- The remainder is positive, so dividing h−1 recovers the lower entry. -/
theorem Along.gap_quotient {q h t : ℕ} (ha : Along q (q + h)) (hqt : t < q)
    (hh : h ≤ t ^ 2) : ∃ d ∈ Finset.Icc 1 t, (h - 1) / d = q := by
  obtain ⟨d, b, hb, hbd, he⟩ := ha
  rw [add_mul, one_mul, mul_comm d q] at he
  have hd : 0 < d := by omega
  have hdt : d ≤ t := by
    by_contra hn
    have hbad : t ^ 2 ≤ q * d := by
      rw [pow_two]
      exact Nat.mul_le_mul hqt.le (by omega)
    omega
  refine ⟨d, Finset.mem_Icc.mpr ⟨hd, hdt⟩, ?_⟩
  apply le_antisymm
  · have hl : (h - 1) / d < q + 1 := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [add_mul, one_mul]
      omega
    omega
  · exact (Nat.le_div_iff_mul_le hd).mpr (by omega)

theorem along_gap_card (S : Finset ℕ) {h t : ℕ} (hh : h ≤ t ^ 2) :
    (S.filter (fun q => t < q ∧ Along q (q + h))).card ≤ t := by
  have hsub : S.filter (fun q => t < q ∧ Along q (q + h)) ⊆
      (Finset.Icc 1 t).image (fun d => (h - 1) / d) := by
    intro q hq
    obtain ⟨_, hqt, ha⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_image.mpr (ha.gap_quotient hqt hh)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Nat.card_Icc]
  omega

theorem along_gap_card_pos (S : Finset ℕ) {h t : ℕ} (hh : h ≤ t ^ 2) :
    (S.filter (fun q => 0 < q ∧ Along q (q + h))).card ≤ 2 * t := by
  let U := S.filter (fun q => t < q ∧ Along q (q + h))
  have hsub : S.filter (fun q => 0 < q ∧ Along q (q + h)) ⊆ Finset.Icc 1 t ∪ U := by
    intro q hq
    obtain ⟨hs, hp, ha⟩ := Finset.mem_filter.mp hq
    rcases le_or_gt q t with hle | hgt
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hp, hle⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hs, hgt, ha⟩))
  have hu : U.card ≤ t := along_gap_card S hh
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Icc]
  omega

/-- In the Chan convention the lower entry is n + 1 + i. -/
theorem along_start_card (S : Finset ℕ) {i j t : ℕ} (hij : i < j) (hj : j ≤ t ^ 2) :
    (S.filter (fun n => t < n + 1 + i ∧ Along (n + 1 + i) (n + 1 + j))).card ≤ t := by
  let f (n : ℕ) := n + 1 + i
  let U := S.filter (fun n => t < n + 1 + i ∧ Along (n + 1 + i) (n + 1 + j))
  have hinj : Function.Injective f := by
    intro a b hab
    unfold f at hab
    omega
  have hsub : U.image f ⊆ (S.image f).filter (fun q => t < q ∧ Along q (q + (j - i))) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hs, ht, ha⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n, hs, rfl⟩, ht, ?_⟩
    rw [show f n + (j - i) = n + 1 + j by unfold f; omega]
    exact ha
  change U.card ≤ t
  rw [← Finset.card_image_of_injective U hinj]
  exact (Finset.card_le_card hsub).trans
    (along_gap_card (S.image f) (h := j - i) (t := t) (by omega))

end MasterPackage.HardyLittlewood.PrimeRoot
