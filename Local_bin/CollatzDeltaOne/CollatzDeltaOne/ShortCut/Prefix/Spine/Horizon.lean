import CollatzDeltaOne.ShortCut.Prefix.Spine.Counts

/-! Finite horizons differ by one step on the even part. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open CollatzDensity
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem double_orbit (k a : ℕ) :
    ordinaryOrbit (k+1) (2*a) = ordinaryOrbit k a := by
  have he : C (2*a) = a := by
    unfold C
    split <;> omega
  have hone : ordinaryOrbit 1 (2*a) = a := he
  rw [ordinaryOrbit_add k 1 (2*a), hone]

theorem witnessed_double (X T a : ℕ) :
    2*a ∈ witnessed (2*X) (T+1) ↔ a ∈ witnessed X T := by
  rw [mem_witnessed, mem_witnessed, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨ha,hx⟩,k,hk,he⟩
    rw [Finset.mem_range] at hk
    cases k with
    | zero =>
      change 2*a = 1 at he
      omega
    | succ k =>
      rw [double_orbit] at he
      exact ⟨⟨by omega,by omega⟩,k,Finset.mem_range.mpr (by omega),he⟩
  · rintro ⟨⟨ha,hx⟩,k,hk,he⟩
    rw [Finset.mem_range] at hk
    exact ⟨⟨by omega,by omega⟩,k+1,Finset.mem_range.mpr (by omega),
      (double_orbit k a).trans he⟩

private def windowDouble : ℕ ↪ ℕ :=
  ⟨fun n => 2*n, fun a b h => by change 2*a = 2*b at h; omega⟩

/-- All starts and the odd part use T+1. The doubled part uses T. -/
theorem finite_parity (X T : ℕ) :
    oddStarts X (T+1) + allStarts X T = allStarts (2*X) (T+1) := by
  let O := (witnessed (2*X) (T+1)).filter (fun n => n%2=1)
  let E := (witnessed X T).map windowDouble
  have hd : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro n ho he
    have hn := (Finset.mem_filter.mp ho).2
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp he
    change 2*a = n at ha
    omega
  have hu : O ∪ E = witnessed (2*X) (T+1) := by
    ext n
    unfold O E
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro (⟨hn,_⟩ | ⟨a,ha,rfl⟩)
      · exact hn
      · exact (witnessed_double X T a).mpr ha
    · intro hn
      by_cases ho : n%2=1
      · exact Or.inl ⟨hn,ho⟩
      · have he : 2*(n/2) = n := by omega
        have ha : n/2 ∈ witnessed X T := (witnessed_double X T (n/2)).mp (by rw [he]; exact hn)
        exact Or.inr ⟨n/2,ha,he⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  unfold E at hc
  rw [Finset.card_map] at hc
  exact hc.symm

end CollatzDeltaOne.ShortCut.Prefix
