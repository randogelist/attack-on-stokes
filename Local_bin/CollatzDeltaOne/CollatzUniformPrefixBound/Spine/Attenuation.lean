import CollatzUniformPrefixBound.Spine.CarryWords
import CollatzUniformPrefixBound.Spine.Reduced
import CollatzUniformPrefixBound.Spine.Paths
import CollatzUniformPrefixBound.Spine.Scale

/-! On every collection of paths that use at most i ones, the normalized
sum of damping products tends to zero uniformly in the initial character.
For induction we use only a fixed small bound, depending on k. -/
noncomputable section
namespace CollatzUniformPrefixBound
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem few_norms {i M n h t j : ℕ} {z : Res h}
    (hi : 1000 ≤ i) (hg : 100*(Nat.log 2 i+1) ≤ i)
    (hL : 1 ≤ i/(100*(2*M+1+1))) (hn : n = 9*i/10)
    (hz : z * 3^h ≠ 0) (hij : i+j=h) (ht : 2*n+2 ≤ t)
    (S : Finset (Word (2*n))) (hw : ∀ w ∈ S, wt w ≤ i)
    (hs : ∀ w ∈ S, lowCount h z t j pairRho w < M) :
    (S.card:ℝ) ≤ cost (2*M+1) i * 4^n := by
  refine Carry.words_bound (M := M) hi hg hL hn S
    (fun w => red z t j (pc w)) (fun w => phaseCarry z t j (pc w))
    (fun _ _ _ he => red_history z t j he)
    (fun w _ => red_chain z hij (pc w) ht)
    (fun w _ => red_centered z hij t (pc w) n) ?_ ?_
  · intro w hmem u hu
    exact red_nonzero (n := n) (c := pc w) hz hij t
      (by rw [sum_pc,ones_eq_wt]; exact hw w hmem) hu
  · intro w hmem
    refine (red_large z hij t (pc w) n).trans ?_
    -- Compare membership propositions, avoiding equality of the two
    -- DecidablePred instances used to build the filtered finsets.
    refine le_trans ?_ (hs w hmem).le
    unfold lowCount
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk, hnorm⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk, ?_⟩
    simpa only [pairPhase, sum_pc, phaseAt] using hnorm

theorem attenuation (k : ℕ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ i n h : ℕ, R ≤ i → n = 9*i/10 →
      ∀ z : Res h, z*3^h ≠ 0 → ∀ t j : ℕ, i+j=h → 2*n+2 ≤ t →
      ∀ S : Finset (Word (2*n)), (∀ w ∈ S, wt w ≤ i) →
        (20:ℝ)^k * (∑ w ∈ S, prodDamp h z t j w) ≤ 4^n / 2 := by
  let δ := 1 / (4 * (20:ℝ)^k)
  have hd : 0 < δ := by unfold δ; positivity
  let θ := (1+pairRho)/2
  have hp : 0 < θ := by unfold θ; linarith [pairRho_nonneg]
  have hq : θ < 1 := by unfold θ; linarith [pairRho_lt_one]
  obtain ⟨M,hM⟩ := small_geometric 0 hp hq (by norm_num : (0:ℝ) ≤ 1) hd
  have he : θ^M ≤ δ := by simpa using hM M le_rfl
  obtain ⟨R,hR⟩ := cost_small (2*M+1) hd
  refine ⟨R+1,by omega,?_⟩
  intro i n h hri hn z hz t j hij ht S hw
  obtain ⟨hi,hg,hL,hcost⟩ := hR i (by omega)
  let p := fun w : Word (2*n) => lowCount h z t j pairRho w < M
  let F := fun w : Word (2*n) => prodDamp h z t j w
  have hf : (∑ w ∈ S.filter p, F w) ≤ δ * 4^n := by
    calc
      _ ≤ ∑ _w ∈ S.filter p, (1:ℝ) := sum_le_sum (fun w _ => prodDamp_le_one h z t j w)
      _ = ((S.filter p).card:ℝ) := by simp
      _ ≤ cost (2*M+1) i * 4^n :=
        few_norms (M := M) hi hg hL hn hz hij ht _ (fun w h' => hw w (mem_filter.mp h').1)
          (fun _ h' => (mem_filter.mp h').2)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost (by positivity)
  have hm : (∑ w ∈ S.filter (fun w => ¬ p w), F w) ≤ 4^n * δ :=
    (sum_prodDamp_many h z t j n M pairRho_nonneg pairRho_lt_one.le _
      (fun _ h' => le_of_not_gt (mem_filter.mp h').2)).trans
        (mul_le_mul_of_nonneg_left he (by positivity))
  change (20:ℝ)^k * (∑ w ∈ S, F w) ≤ _
  rw [← sum_filter_add_sum_filter_not S p F]
  refine (mul_le_mul_of_nonneg_left (add_le_add hf hm) (by positivity :
    (0:ℝ) ≤ 20^k)).trans_eq ?_
  unfold δ
  field_simp
  <;> ring

end CollatzUniformPrefixBound
end
