import MonopoleEquations.WeightedAnalysis.WeightComparability
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace WeightedMollifierBound
open WeightedPuncturedPlane

def derivWeight (m : ℂ → ℝ) (p : ℝ) (j : ℕ) (z : ℂ) : ℝ := slowWeight z ^ (2 * p) * m z ^ 2 * (lengthScale z ^ j) ^ 2 / lengthScale z ^ 2

theorem derivWeight_nonneg (hW : ScaleFunctionsProperties) (m : ℂ → ℝ) (p : ℝ) (j : ℕ) (z : ℂ) : 0 ≤ derivWeight m p j z := by
  obtain ⟨-, -, hall, -⟩ := hW
  have h1 : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg (by linarith [(hall z).2.2.1]) _
  unfold derivWeight; positivity

theorem continuousOn_derivWeight (hW : ScaleFunctionsProperties) {m : ℂ → ℝ} (hm : IsWeight m) (p : ℝ) (j : ℕ) : ContinuousOn (derivWeight m p j) originComplement := by
  obtain ⟨-, -, hall, -, -, hWl, hWr, -⟩ := hW
  have hr : ContinuousOn (fun z => slowWeight z ^ (2 * p)) originComplement :=
    hWr.contDiffOn.continuousOn.rpow_const fun z _ => Or.inl (by linarith [(hall z).2.2.1])
  exact (((hr.mul (hm.contDiffOn.continuousOn.pow 2)).mul ((hWl.contDiffOn.continuousOn.pow j).pow 2)).div
    (hWl.contDiffOn.continuousOn.pow 2) fun z _ => pow_ne_zero _ (hall z).1.ne')

theorem exists_derivWeight_le_mul_of_norm_sub_le (hW : ScaleFunctionsProperties) {m : ℂ → ℝ} (hm : IsWeight m) (p : ℝ) (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧
    ∀ j ≤ k, ∀ z ∈ originComplement, ∀ w, ‖w - z‖ ≤ lengthScale z / 8 → derivWeight m p j z ≤ D * derivWeight m p j w := by
  obtain ⟨Cg, hCg1, hg⟩ := exists_lengthScale_slowWeight_comparable hW
  obtain ⟨Cm, hCm, hmc⟩ := exists_weight_le_mul_of_norm_sub_le hW hm
  obtain ⟨-, -, hall, -⟩ := hW
  refine ⟨Cg ^ |2 * p| * Cm ^ 2 * Cg ^ (2 * k) * Cg ^ 2, by positivity, ?_⟩
  intro j hj z hz w hw
  have hlz := (hall z).1
  obtain ⟨hwO, hl1, hl2, hr1, hr2⟩ := hg z hz w (by linarith)
  have hlw := (hall w).1
  have hrz : 0 < slowWeight z := by linarith [(hall z).2.2.1]
  have hrw : 0 < slowWeight w := by linarith [(hall w).2.2.1]
  have hA := rpow_le_pow_abs_mul_rpow (q := 2 * p) hrz hrw hCg1 hr2 hr1
  have hmz := hm.pos z hz
  have hB : m z ^ 2 ≤ Cm ^ 2 * m w ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hmz.le (hmc z hz w hw) 2
  have hC : (lengthScale z ^ j) ^ 2 ≤ Cg ^ (2 * k) * (lengthScale w ^ j) ^ 2 := by
    have h1 : lengthScale z ^ j ≤ Cg ^ j * lengthScale w ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlz.le hl2 j
    have h2 : (lengthScale z ^ j) ^ 2 ≤ (Cg ^ j) ^ 2 * (lengthScale w ^ j) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (Cg ^ j) ^ 2 ≤ Cg ^ (2 * k) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hCg1 (by omega)
    calc (lengthScale z ^ j) ^ 2 ≤ (Cg ^ j) ^ 2 * (lengthScale w ^ j) ^ 2 := h2
      _ ≤ Cg ^ (2 * k) * (lengthScale w ^ j) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hD : (lengthScale z ^ 2)⁻¹ ≤ Cg ^ 2 * (lengthScale w ^ 2)⁻¹ := by
    have h1 : lengthScale w ^ 2 ≤ Cg ^ 2 * lengthScale z ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlw.le hl1 2
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    rw [div_le_iff₀ (by positivity)]; linarith
  have e1 : derivWeight m p j z = slowWeight z ^ (2 * p) * m z ^ 2 * (lengthScale z ^ j) ^ 2 * (lengthScale z ^ 2)⁻¹ := by
    unfold derivWeight; rw [div_eq_mul_inv]
  have e2 : derivWeight m p j w = slowWeight w ^ (2 * p) * m w ^ 2 * (lengthScale w ^ j) ^ 2 * (lengthScale w ^ 2)⁻¹ := by
    unfold derivWeight; rw [div_eq_mul_inv]
  have hrz' : 0 ≤ slowWeight z ^ (2 * p) := Real.rpow_nonneg hrz.le _
  have hrw' : 0 ≤ slowWeight w ^ (2 * p) := Real.rpow_nonneg hrw.le _
  rw [e1, e2]
  calc slowWeight z ^ (2 * p) * m z ^ 2 * (lengthScale z ^ j) ^ 2 * (lengthScale z ^ 2)⁻¹
      ≤ (Cg ^ |2 * p| * slowWeight w ^ (2 * p)) * (Cm ^ 2 * m w ^ 2) * (Cg ^ (2 * k) * (lengthScale w ^ j) ^ 2) *
        (Cg ^ 2 * (lengthScale w ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

theorem slowWeight_rpow_mul_scaledJetNormSq_div_eq_sum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (m : ℂ → ℝ) (p : ℝ) (k : ℕ)
    (h : ℂ → W) (z : ℂ) : slowWeight z ^ (2 * p) * (m z ^ 2 * scaledJetNormSq k h z) / lengthScale z ^ 2 =
      ∑ j ∈ Finset.range (k + 1), derivWeight m p j z * ‖iteratedFDeriv ℝ j h z‖ ^ 2 := by
  unfold scaledJetNormSq derivWeight
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem scaledJetNormSq_eq_zero_of_not_mem_tsupport {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (h : ℂ → W) (z : ℂ)
    (hz : z ∉ tsupport h) : scaledJetNormSq k h z = 0 := by
  unfold scaledJetNormSq
  refine Finset.sum_eq_zero fun j _ => ?_
  have : iteratedFDeriv ℝ j h z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h' => hz (tsupport_iteratedFDeriv_subset j h')
  simp [this]

end WeightedMollifierBound
end MonopoleEquations
