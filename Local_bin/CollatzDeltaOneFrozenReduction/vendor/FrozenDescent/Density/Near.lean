/- Adapted from Level.Descent.Density.Near by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Dilation
public import Mathlib.Topology.Sequences

/-! Two multiplicatively independent scales give quotients arbitrarily close to one. -/

@[expose] public section
namespace CollatzLocal.Descent
open Filter Topology
variable {F : ℕ → Prop} {a b : ℕ}

private def levelTwo (i : ℕ) := (2:ℕ) ^ Nat.log 2 (3 ^ i)
private noncomputable def phaseThree (i : ℕ) : ℝ := (3:ℝ)^i / levelTwo i

private theorem phase_pos (i : ℕ) : 0 < levelTwo i := by unfold levelTwo; positivity
private theorem phase_interval (i : ℕ) : phaseThree i ∈ Set.Icc (1:ℝ) 2 := by
  have hp : (0:ℝ) < levelTwo i := by exact_mod_cast phase_pos i
  have h : levelTwo i ≤ (3:ℕ)^i := Nat.pow_log_le_self _ (by positivity)
  have hu : (3:ℕ)^i ≤ 2 * levelTwo i := by
    have hr := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((3:ℕ)^i)
    rw [pow_succ'] at hr
    exact hr.le
  change 1 ≤ (3:ℝ)^i / levelTwo i ∧ (3:ℝ)^i / levelTwo i ≤ 2
  rw [le_div_iff₀ hp,div_le_iff₀ hp,one_mul]
  exact ⟨by exact_mod_cast h,by exact_mod_cast hu⟩

private theorem phase_distinct {i j : ℕ} (hij : i < j) : phaseThree i ≠ phaseThree j := by
  intro he
  have h : (3:ℕ)^i * levelTwo j = 3^j * levelTwo i := by
    unfold phaseThree at he
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (phase_pos i).ne')
      (Nat.cast_ne_zero.mpr (phase_pos j).ne')] at he
    exact_mod_cast he
  have eq : 3^j = (3:ℕ)^i * 3^(j-i) := by rw [← pow_add, Nat.add_sub_of_le hij.le]
  rw [eq,mul_assoc] at h
  have hd : 3 ∣ levelTwo j := by
    rw [Nat.eq_of_mul_eq_mul_left (by positivity) h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

private theorem near_phase {ε : ℝ} (he : 0 < ε) :
    ∃ i j : ℕ, phaseThree j < phaseThree i ∧ phaseThree i ≤ (1 + ε) * phaseThree j := by
  obtain ⟨z,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq phase_interval
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (ε/2) (by positivity))
  have h1 := hn n le_rfl
  have h2 := hn (n+1) (by omega)
  simp only [Function.comp_apply,Real.dist_eq,abs_lt] at h1 h2
  rcases (phase_distinct (hφ (Nat.lt_succ_self n))).lt_or_gt with h|h
  · exact ⟨φ (n+1),φ n,h,by nlinarith [(phase_interval (φ n)).1]⟩
  · exact ⟨φ n,φ (n+1),h,by nlinarith [(phase_interval (φ (n+1))).1]⟩

theorem close_dilations (hf : Stable F) {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ℕ, Dilation F a ∧ Dilation F b ∧ 1 < (a:ℝ) / b ∧ (a:ℝ) / b ≤ 1 + ε := by
  obtain ⟨i,j,h,h'⟩ := near_phase he
  have hd (i : ℕ) : Dilation F (levelTwo i) := (dilate_two hf).pow _
  have hpi : (0:ℝ) < levelTwo i := by exact_mod_cast phase_pos i
  have hpj : (0:ℝ) < levelTwo j := by exact_mod_cast phase_pos j
  have h0 := (phase_interval j).1
  have hp : 0 < phaseThree j := by linarith
  refine ⟨_,_,((dilate_three hf).pow i).mul (hd j),((dilate_three hf).pow j).mul (hd i),?_⟩
  have eq : (↑(3^i * levelTwo j : ℕ) : ℝ) / ↑(3^j * levelTwo i : ℕ) =
      phaseThree i / phaseThree j := by
    unfold phaseThree
    push_cast
    field_simp
  rw [eq,one_lt_div hp,div_le_iff₀ hp]
  exact ⟨h,h'⟩

theorem Dilation.approx (ha : Dilation F a) :
    Tendsto (fun n => average F (a*n) - average F n) atTop (𝓝 0) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha.1
  have h := ha.2.ratio.div_const (a:ℝ)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [average,Nat.cast_mul]
  field_simp
  <;> ring

end CollatzLocal.Descent
end
