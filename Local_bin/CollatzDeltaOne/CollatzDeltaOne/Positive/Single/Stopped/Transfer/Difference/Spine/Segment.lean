import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Powers

/-!
A segment assigns descending binary exponents to consecutive ternary
positions. Exponent intervals include their lower endpoint and exclude
their upper endpoint, so adjacent segments may share a boundary.
-/
namespace CollatzDeltaOne.Positive.Single.Steering

set_option autoImplicit false
set_option maxHeartbeats 1000000

def Segment (t n lo hi : ℕ) (z : ℤ) : Prop :=
  ∃ h : Fin n → ℕ, (∀ i, lo ≤ h i ∧ h i < hi) ∧ StrictAnti h ∧
    (∑ i : Fin n, (3:ℤ)^(t+i.val) * 2^(h i)) = z

private theorem anti_append {n m mid : ℕ} (u : Fin n → ℕ) (v : Fin m → ℕ)
    (hu : StrictAnti u) (hv : StrictAnti v)
    (h₁ : ∀ i, mid ≤ u i) (h₂ : ∀ j, v j < mid) :
    StrictAnti (Fin.append u v) := by
  have step (i j : Fin (n+m)) : i < j → Fin.append u v j < Fin.append u v i := by
    revert j
    refine Fin.addCases (fun x => ?_) (fun x => ?_) i
    · intro j
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j
      · intro h
        rw [Fin.append_left, Fin.append_left]
        exact hu (show x < y from h)
      · intro _
        rw [Fin.append_right, Fin.append_left]
        exact (h₂ y).trans_le (h₁ x)
    · intro j
      refine Fin.addCases (fun y => ?_) (fun y => ?_) j
      · intro h
        change n + x.val < y.val at h
        omega
      · intro h
        rw [Fin.append_right, Fin.append_right]
        change n + x.val < n + y.val at h
        exact hv (show x < y by omega)
  intro i j hij
  exact step i j hij

theorem Segment.join {t n m lo mid hi : ℕ} {a b : ℤ}
    (ha : Segment t n mid hi a) (hb : Segment (t+n) m lo mid b)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) : Segment t (n+m) lo hi (a+b) := by
  obtain ⟨u, hu, hsu, heu⟩ := ha
  obtain ⟨v, hv, hsv, hev⟩ := hb
  refine ⟨Fin.append u v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i
    · rw [Fin.append_left]
      exact ⟨hlo.trans (hu x).1, (hu x).2⟩
    · rw [Fin.append_right]
      exact ⟨(hv y).1, (hv y).2.trans_le hhi⟩
  · exact anti_append (mid := mid) u v hsu hsv (fun i => (hu i).1) (fun j => (hv j).2)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
      ← Nat.add_assoc]
    rw [heu, hev]

theorem plain {t n lo hi : ℕ} (h : lo+n ≤ hi) : ∃ z, Segment t n lo hi z := by
  let f : Fin n → ℕ := fun i => lo + (n-1-i.val)
  refine ⟨∑ i : Fin n, (3:ℤ)^(t+i.val) * 2^(f i), f, ?_, ?_, rfl⟩
  · intro i
    unfold f
    omega
  · intro i j hij
    unfold f
    omega

theorem singleSlot {t lo hi e : ℕ} (h : lo ≤ e) (h' : e < hi) :
    Segment t 1 lo hi ((3:ℤ)^t * 2^e) := by
  refine ⟨fun _ => e, fun _ => ⟨h,h'⟩, ?_, ?_⟩
  · intro i j hij
    omega
  · simp [Fin.sum_univ_one]

theorem Segment.divisible {t n lo hi : ℕ} {z : ℤ}
    (h : Segment t n lo hi z) : (3:ℤ)^t ∣ z := by
  obtain ⟨u, _, _, hu⟩ := h
  rw [← hu]
  refine Finset.dvd_sum fun i _ => ?_
  exact ⟨(3:ℤ)^i.val * 2^(u i), by rw [pow_add, mul_assoc]⟩

theorem Segment.natValue {n hi : ℕ} {z : ℤ} (h : Segment 0 n 0 hi z) :
    ∃ a : Fin n → ℕ, (∀ i, a i < hi) ∧ StrictAnti a ∧ (polynomial a : ℤ) = z := by
  obtain ⟨u, hu, hsu, heu⟩ := h
  refine ⟨u, fun i => (hu i).2, hsu, ?_⟩
  unfold polynomial
  push_cast
  simpa only [Nat.zero_add] using heu

end CollatzDeltaOne.Positive.Single.Steering
