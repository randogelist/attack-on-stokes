import CollatzNaturalClock.Spine.Schedule
import CollatzNaturalClock.Spine.Path

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem window_reduced {e N d m : ℕ} (hw : window e N d m) (hd : d ≤ m) :
    64 * 2^e * 4^m ≤ 3^(m-d)*N ∧
    3 * (3^(m-d)*N) < 4 * (64 * 2^e * 4^m) := by
  have he : 3^m * N = 3^d * (3^(m-d)*N) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
  obtain ⟨hl, hu⟩ := hw
  rw [he, mul_comm _ (3^d)] at hl
  rw [he] at hu
  refine ⟨Nat.le_of_mul_le_mul_left hl (by positivity), ?_⟩
  by_contra! h
  have hv := Nat.mul_le_mul_left (3^d) h
  linarith only [hu, hv]

theorem Row.placed {e m d x N : ℕ} (a : Row e m d x)
    (hw : window e N d m) (hd : d ≤ m) :
    64*x < N ∧ N ≤ 2*(64*x) := by
  obtain ⟨hl, hu⟩ := window_reduced hw hd
  have h₁ := Nat.mul_lt_mul_of_pos_left a.hi (by decide : 0 < 64)
  have h₂ := Nat.mul_le_mul_left 64 a.lo
  have hp : 0 < 3^(m-d) * N := by
    have := lt_of_lt_of_le (show 0 < 64 * 2^e * 4^m by positivity) hl
    exact this
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left (3^(m-d)) h
    linarith only [h₁, hl, this]
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (3:ℕ)^(m-d) by positivity)
    linarith only [h₂, hu, hp]

noncomputable def family (e m d : ℕ) : Finset ℕ :=
  (rows e m d).image (fun x => 64*x)

theorem family_mem {e m d n : ℕ} :
    n ∈ family e m d ↔ ∃ x : ℕ, Row e m d x ∧ 64*x=n := by
  simp only [family, Finset.mem_image, row_mem]

theorem family_card (e m d : ℕ) :
    (family e m d).card = (rows e m d).card := by
  unfold family
  apply Finset.card_image_of_injective
  intro a b h
  change 64 * a = 64 * b at h
  omega

theorem family_pass {e m d n : ℕ} (h : n ∈ family e m d) :
    Pass n (arrival e m d) := by
  obtain ⟨x, a, rfl⟩ := family_mem.mp h
  exact a.pass

/-- An entire clock row embeds into the frozen set, preserving cardinality. -/
theorem bx107 {e m d N : ℕ} (hw : window e N d m) (hd : d ≤ m) :
    family e m d ⊆ selected N ∧
    ∀ n ∈ family e m d, Pass n (arrival e m d) := by
  refine ⟨?_, fun _ hn => family_pass hn⟩
  intro n hn
  obtain ⟨x, a, rfl⟩ := family_mem.mp hn
  exact mem_selected.mpr ⟨a.placed hw hd, _, a.pass⟩

/-- At scale N each row contributes at least N divided by a fixed
    constant times the binary logarithm. All divisions are cleared. -/
theorem family_size {e m d N A : ℕ} (hw : window e N d m)
    (hd : d ≤ m) (hm : m ≤ 8*L N)
    (h : 4^m ≤ A * m * 3^(m-d) * (rows e m d).card) :
    N ≤ (2048 * 2^e * A) * L N * (family e m d).card := by
  rw [family_card]
  obtain ⟨_, hu⟩ := window_reduced hw hd
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (3:ℕ)^(m-d) by positivity)
  have h' := Nat.mul_le_mul
    (Nat.mul_le_mul_right (3^(m-d)) (Nat.mul_le_mul_left A hm))
    (le_refl (rows e m d).card)
  have h'' := Nat.mul_le_mul_left (4 * (64 * 2^e)) (h.trans h')
  have hp : 0 ≤ 3^(m-d)*N := Nat.zero_le _
  linarith only [hu, h'', hp]

theorem disjoint_times {e a b m k : ℕ} (hab : a < b)
    (hbk : b ≤ k) (hkm : k ≤ m) :
    Disjoint (family e m a) (family e k b) := by
  apply Finset.disjoint_left.mpr
  intro n hn hn'
  have he := first_unique (family_pass hn).1 (family_pass hn').1
  unfold arrival at he
  omega

/-- Squaring the sum removes the square root without losing a logarithm. -/
theorem combine_band {N D : ℕ} (hN : 2 ≤ N)
    (S : ℕ → Finset ℕ)
    (hs : ∀ d ∈ band N, S d ⊆ selected N)
    (hc : ∀ d ∈ band N, N ≤ D * L N * (S d).card)
    (hd : ∀ a ∈ band N, ∀ b ∈ band N, a < b → Disjoint (S a) (S b)) :
    N^2 ≤ D^2 * L N * count N ^ 2 := by
  have hi : (band N : Set ℕ).PairwiseDisjoint S := by
    intro a ha b hb hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hd a ha b hb h
    · exact (hd b hb a ha h).symm
  have hu : (band N).biUnion S ⊆ selected N := by
    intro n hn
    obtain ⟨d,hd',hn'⟩ := Finset.mem_biUnion.mp hn
    exact hs d hd' hn'
  have hsum : (band N).card * N ≤ D * L N * count N := by
    calc
      _ = ∑ _d ∈ band N, N := by simp
      _ ≤ ∑ d ∈ band N, D * L N * (S d).card := Finset.sum_le_sum hc
      _ = D * L N * ((band N).biUnion S).card := by
          rw [Finset.card_biUnion hi, Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hu)
  have hl : 1 ≤ L N := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hN)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < L N from hl)
  calc
    _ ≤ (band N).card ^ 2 * N^2 := Nat.mul_le_mul_right _ (band_size N)
    _ = ((band N).card * N)^2 := (mul_pow _ _ 2).symm
    _ ≤ (D * L N * count N)^2 := Nat.pow_le_pow_left hsum _
    _ = _ := by ring

theorem lower_bound (h : LocalMass) :
    ∃ K N₀ : ℕ, 1 ≤ K ∧ 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      N^2 ≤ K * L N * count N ^ 2 := by
  obtain ⟨e,A,M,hA,hmass⟩ := h
  obtain ⟨N₀,h₀,hs⟩ := schedule e M
  have hp : 0 < A := hA
  refine ⟨(2048 * 2^e * A)^2, N₀, Nat.succ_le_of_lt (by positivity), h₀, ?_⟩
  intro N hN
  obtain ⟨f, hf, hmono⟩ := hs N hN
  refine combine_band (h₀.trans hN) (fun d => family e (f d) d) ?_ ?_ ?_
  · intro d hd
    exact (bx107 (hf d hd).1 (hf d hd).2.2.1).1
  · intro d hd
    obtain ⟨hw,hM,h₁,h₂,h₃,h₄⟩ := hf d hd
    exact family_size hw h₁ h₄ (hmass _ _ hM ⟨h₁,h₂,h₃⟩)
  · intro a ha b hb hab
    exact disjoint_times hab (hf b hb).2.2.1 (hmono a ha b hb hab)

end CollatzNaturalClock
