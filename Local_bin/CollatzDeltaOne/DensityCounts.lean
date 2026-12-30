import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace DensityCounts

/-- Distinct natural numbers in a set, below an exclusive integer cutoff. -/
noncomputable def members (p : Nat → Prop) (X : Nat) : List Nat :=
  (List.range X).filter (fun n => Classical.propDecidable (p n) |>.decide)

noncomputable def count (p : Nat → Prop) (X : Nat) : Nat := (members p X).length

@[simp] theorem mem_members (p : Nat → Prop) (X n : Nat) :
    n ∈ members p X ↔ n < X ∧ p n := by
  classical
  simp [members]

theorem members_nodup (p : Nat → Prop) (X : Nat) : (members p X).Nodup := by
  exact List.nodup_range.filter _

theorem count_le (p : Nat → Prop) (X : Nat) : count p X ≤ X := by
  simpa [count, members] using (List.filter_sublist (l := List.range X)
    (p := fun n => Classical.propDecidable (p n) |>.decide)).length_le

theorem count_mono {p q : Nat → Prop} {X Y : Nat}
    (hXY : X ≤ Y) (hpq : ∀ n, n < X → p n → q n) : count p X ≤ count q Y := by
  apply List.Nodup.length_le_of_subset (members_nodup p X)
  intro n hn
  obtain ⟨hnX, hpn⟩ := (mem_members p X n).mp hn
  exact (mem_members q Y n).mpr ⟨by omega, hpq n hnX hpn⟩

theorem count_mono_cutoff (p : Nat → Prop) {X Y : Nat} (h : X ≤ Y) :
    count p X ≤ count p Y := count_mono h (by intros; assumption)

theorem nodup_map_on {α β : Type} {l : List α} (hl : l.Nodup) (f : α → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact hl.imp_of_mem (by
    intro a b ha hb hab he
    exact hab (hf a ha b hb he))

theorem count_inject {p q : Nat → Prop} {X Y : Nat} (f : Nat → Nat)
    (hmap : ∀ n, n < X → p n → f n < Y ∧ q (f n))
    (hinj : ∀ a, a < X → p a → ∀ b, b < X → p b → f a = f b → a = b) :
    count p X ≤ count q Y := by
  have hnd := nodup_map_on (members_nodup p X) f (by
    intro a ha b hb he
    obtain ⟨haX, hpa⟩ := (mem_members p X a).mp ha
    obtain ⟨hbX, hpb⟩ := (mem_members p X b).mp hb
    exact hinj a haX hpa b hbX hpb he)
  have hh := hnd.length_le_of_subset (l₂ := members q Y) (by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hnX, hpn⟩ := (mem_members p X n).mp hn
    exact (mem_members q Y (f n)).mpr (hmap n hnX hpn))
  simpa [count] using hh

/-- A union bound; overlap can only increase the right side. -/
theorem count_union_le (p q : Nat → Prop) (X : Nat) :
    count (fun n => p n ∨ q n) X ≤ count p X + count q X := by
  have hh := (members_nodup (fun n => p n ∨ q n) X).length_le_of_subset
    (l₂ := members p X ++ members q X) (by
      intro n hn
      obtain ⟨hnX, hpn | hqn⟩ := (mem_members _ X n).mp hn
      · exact List.mem_append_left _ ((mem_members p X n).mpr ⟨hnX, hpn⟩)
      · exact List.mem_append_right _ ((mem_members q X n).mpr ⟨hnX, hqn⟩))
  simpa [count] using hh

/-- Reciprocal integer encoding of positive lower natural density. -/
def PositiveLower (p : Nat → Prop) : Prop :=
  ∃ c : Nat, 0 < c ∧ ∃ X₀ : Nat, ∀ X, X₀ ≤ X → X ≤ c * count p X

/-- The complement has arbitrarily small relative size at arbitrarily large cutoffs. -/
def UpperDensityOne (p : Nat → Prop) : Prop :=
  ∀ c : Nat, 0 < c → ∀ X₀ : Nat, ∃ X : Nat,
    X₀ ≤ X ∧ 0 < X ∧ c * count (fun n => ¬ p n) X < X

theorem positiveLower_mono {p q : Nat → Prop}
    (hp : PositiveLower p) (hpq : ∀ n, p n → q n) : PositiveLower q := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hp
  refine ⟨c, hc, X₀, ?_⟩
  intro X hX
  exact Nat.le_trans (hX₀ X hX) (Nat.mul_le_mul_left c
    (count_mono (Nat.le_refl X) (by intro n _ hn; exact hpq n hn)))

theorem positiveLower_not_upperDensityOne {p : Nat → Prop}
    (hbad : PositiveLower (fun n => ¬ p n)) : ¬ UpperDensityOne p := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hbad
  intro h
  obtain ⟨X, hX, _, hs⟩ := h c hc X₀
  have := hX₀ X hX
  omega

/-- Count the source using finitely many injective branches into the target. -/
theorem count_branches {p q : Nat → Prop} {X Y J : Nat}
    (R : Nat → Nat → Nat → Prop)
    (hmap : ∀ n, n < X → p n → ∃ j t, j < J ∧ t < Y ∧ q t ∧ R j n t)
    (hinj : ∀ j a b t, R j a t → R j b t → a = b) :
    count p X ≤ J * count q Y := by
  classical
  have hex (n : Nat) : ∃ w : Nat × Nat,
      n < X ∧ p n → w.1 < J ∧ w.2 < Y ∧ q w.2 ∧ R w.1 n w.2 := by
    by_cases hn : n < X ∧ p n
    · obtain ⟨j, t, hj, ht, hq, hr⟩ := hmap n hn.1 hn.2
      exact ⟨(j, t), fun _ => ⟨hj, ht, hq, hr⟩⟩
    · exact ⟨(0, 0), fun h => (hn h).elim⟩
  let f (n : Nat) : Nat × Nat := Classical.choose (hex n)
  have hf (n : Nat) (hn : n < X ∧ p n) :
      (f n).1 < J ∧ (f n).2 < Y ∧ q (f n).2 ∧ R (f n).1 n (f n).2 :=
    Classical.choose_spec (hex n) hn
  let target := (List.range J).flatMap (fun j => (members q Y).map (fun t => (j, t)))
  have hnd := nodup_map_on (members_nodup p X) f (by
    intro a ha b hb hab
    have hfa := hf a ((mem_members p X a).mp ha)
    have hfb := hf b ((mem_members p X b).mp hb)
    rw [← hab] at hfb
    exact hinj _ a b _ hfa.2.2.2 hfb.2.2.2)
  have hlen := hnd.length_le_of_subset (l₂ := target) (by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hj, ht, hq, _⟩ := hf n ((mem_members p X n).mp hn)
    apply List.mem_flatMap.mpr
    refine ⟨(f n).1, List.mem_range.mpr hj, ?_⟩
    exact List.mem_map.mpr ⟨(f n).2, (mem_members q Y _).mpr ⟨ht, hq⟩, rfl⟩)
  have htarget : target.length = J * count q Y := by
    simp [target, List.length_flatMap, List.map_const', List.sum_replicate_nat, count]
  simpa [List.length_map, htarget, count] using hlen

theorem positiveLower_scaled {p q : Nat → Prop} {L J : Nat}
    (hL : 0 < L) (hJ : 0 < J) (hp : PositiveLower p)
    (hcount : ∀ X, count p X ≤ J * count q (L * X)) : PositiveLower q := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hp
  refine ⟨2 * L * c * J,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hL) hc) hJ,
    L * (X₀ + 1), ?_⟩
  intro Y hY
  let X := Y / L
  have hX : X₀ + 1 ≤ X := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    simpa [Nat.mul_comm] using hY
  have hLX : L * X ≤ Y := by
    simpa [X, Nat.mul_comm] using Nat.div_mul_le_self Y L
  have hrem := Nat.mod_lt Y hL
  have hdiv := Nat.mod_add_div Y L
  have hY2 : Y ≤ 2 * (L * X) := by
    have hx1 : 1 ≤ X := by omega
    have hlx : L ≤ L * X := by simpa using Nat.mul_le_mul_left L hx1
    dsimp [X] at *
    omega
  have hqmono := count_mono_cutoff q hLX
  have hb : X ≤ c * (J * count q Y) :=
    Nat.le_trans (hX₀ X (by omega))
      (Nat.mul_le_mul_left c (Nat.le_trans (hcount X) (Nat.mul_le_mul_left J hqmono)))
  have hh := Nat.mul_le_mul_left (2 * L) hb
  calc
    Y ≤ 2 * (L * X) := hY2
    _ ≤ (2 * L * c * J) * count q Y := by
      simpa [Nat.mul_assoc] using hh

theorem count_double {p : Nat → Prop}
    (hp : ∀ n, p (2 * n) → p n) (X : Nat) :
    count p (2 * X) ≤ count (fun n => p n ∧ n % 2 = 1) (2 * X) + count p X := by
  have hcover := count_mono (p := p)
    (q := fun n => (p n ∧ n % 2 = 1) ∨ (p n ∧ n % 2 = 0))
    (Nat.le_refl (2 * X)) (by
      intro n _ hn
      by_cases hm : n % 2 = 1
      · exact Or.inl ⟨hn, hm⟩
      · exact Or.inr ⟨hn, by omega⟩)
  have heven : count (fun n => p n ∧ n % 2 = 0) (2 * X) ≤ count p X := by
    apply count_inject (fun n => n / 2)
    · intro n hn hpn
      have he : n = 2 * (n / 2) := by omega
      exact ⟨by omega, hp (n / 2) (by rw [← he]; exact hpn.1)⟩
    · intro a _ ha b _ hb hab
      omega
  have hu := count_union_le (fun n => p n ∧ n % 2 = 1)
    (fun n => p n ∧ n % 2 = 0) (2 * X)
  omega

theorem count_dyadic {p : Nat → Prop} (hp : ∀ n, p (2 * n) → p n) (k X : Nat) :
    count p (2 ^ k * X) ≤ k * count (fun n => p n ∧ n % 2 = 1) (2 ^ k * X) + X := by
  induction k with
  | zero => simpa using count_le p X
  | succ k ih =>
    have hh := count_double hp (2 ^ k * X)
    have hcut : 2 ^ k * X ≤ 2 * (2 ^ k * X) := by omega
    have hm := Nat.mul_le_mul_left k
      (count_mono_cutoff (fun n => p n ∧ n % 2 = 1) hcut)
    have he : 2 ^ (k + 1) * X = 2 * (2 ^ k * X) := by
      simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
    rw [he]
    grind

theorem positiveLower_odd {p : Nat → Prop}
    (hp : PositiveLower p) (hd : ∀ n, p (2 * n) → p n) :
    PositiveLower (fun n => p n ∧ n % 2 = 1) := by
  obtain ⟨c, hc, X₀, hX₀⟩ := hp
  let k := 2 * c
  let B := 2 ^ k
  have hB : 0 < B := Nat.pow_pos (by decide)
  have hbig : 2 * c ≤ B := Nat.le_of_lt (Nat.lt_two_pow_self)
  refine ⟨4 * c * k,
    Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.mul_pos (by decide) hc),
    B * (X₀ + 1), ?_⟩
  intro Y hY
  let X := Y / B
  have hX : X₀ + 1 ≤ X := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    simpa [Nat.mul_comm] using hY
  have hBX : B * X ≤ Y := by simpa [X, Nat.mul_comm] using Nat.div_mul_le_self Y B
  have hrem := Nat.mod_lt Y hB
  have hdiv := Nat.mod_add_div Y B
  have hY2 : Y ≤ 2 * (B * X) := by
    have hx1 : 1 ≤ X := by omega
    have hbx : B ≤ B * X := by simpa using Nat.mul_le_mul_left B hx1
    dsimp [X] at *
    omega
  have hx0 : X₀ ≤ B * X := by
    have hxle : X ≤ B * X := by
      simpa using Nat.mul_le_mul_right X (show 1 ≤ B by omega)
    omega
  have he := hX₀ (B * X) hx0
  have hb := count_dyadic hd k X
  change count p (B * X) ≤ k * count (fun n => p n ∧ n % 2 = 1) (B * X) + X at hb
  have hcb := Nat.mul_le_mul_left c hb
  have hcx := Nat.mul_le_mul_right X hbig
  have hm := Nat.mul_le_mul_left (4 * c * k)
    (count_mono_cutoff (fun n => p n ∧ n % 2 = 1) hBX)
  grind

end DensityCounts
