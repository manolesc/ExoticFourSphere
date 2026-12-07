import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
import MonopoleEquations.WeightedAnalysis.WeightedFirstOrderEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedFirstOrderEstimates
open WeightedPuncturedPlane

def complementCutoffWeight (n : ℕ) (p : ℝ) (z : ℂ) : ℝ := (1 - exhaustionCutoff n z) * slowWeight z ^ p

def complementCutoffWeightDeriv (n : ℕ) (p : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 - exhaustionCutoff n z) • ((p * slowWeight z ^ (p - 1)) • fderiv ℝ slowWeight z) + slowWeight z ^ p • (0 - fderiv ℝ (exhaustionCutoff n) z)

theorem contDiffOn_slowWeight (hW : ScaleFunctionsProperties) : ContDiffOn ℝ ∞ slowWeight originComplement := hW.2.2.2.2.2.2.1.contDiffOn

theorem hasFDerivAt_complementCutoffWeight (hW : ScaleFunctionsProperties) (hCut : CutoffProperties) (n : ℕ) (p : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    HasFDerivAt (complementCutoffWeight n p) (complementCutoffWeightDeriv n p z) z := by
  have hc : HasFDerivAt (exhaustionCutoff n) (fderiv ℝ (exhaustionCutoff n) z) z :=
    (((hCut.1 n).1.differentiable (by simp)) z).hasFDerivAt
  have hr : HasFDerivAt slowWeight (fderiv ℝ slowWeight z) z :=
    (((contDiffOn_slowWeight hW).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hasFDerivAt_const (1 : ℝ) z).sub hc
  have h2 := hr.rpow_const (p := p) (Or.inl (slowWeight_pos hW z).ne')
  exact h1.mul h2

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem firstOrderOperator_smul (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') {f : ℂ → W} {m : ℂ → ℝ}
    {m' : ℂ →L[ℝ] ℝ} {z : ℂ} (hfd : DifferentiableAt ℝ f z) (hm : HasFDerivAt m m' z) :
    firstOrderOperator γ B (fun y => m y • f y) z = m z • firstOrderOperator γ B f z + ∑ i, (lengthScale z * m' (coordDirection i)) • γ i (f z) := by
  have h : ∀ v, fderiv ℝ (fun y => m y • f y) z v = m z • fderiv ℝ f z v + m' v • f z := by
    intro v
    have H : HasFDerivAt (fun y => m y • f y) _ z := hm.smul hfd.hasFDerivAt
    rw [H.fderiv]; simp
  simp only [firstOrderOperator, h, Fin.sum_univ_two, map_add, map_smul]
  module

theorem norm_coordDirection (i : Fin 2) : ‖coordDirection i‖ = 1 := by
  fin_cases i <;> simp [coordDirection]

theorem exists_bound_complementCutoffWeightDeriv (hW : ScaleFunctionsProperties) (hCut : CutoffProperties) (p : ℝ) : ∃ K, 0 ≤ K ∧ ∀ n : ℕ, ∀ z ∈ originComplement, ∀ i : Fin 2,
    |lengthScale z * complementCutoffWeightDeriv n p z (coordDirection i)| ≤ K * slowWeight z ^ (p - 1) := by
  obtain ⟨Cρ, hCρ⟩ := hW.2.2.2.2.2.2.2.2.1.scaledJetNormSq_le 0
  obtain ⟨Cc, hCc⟩ := hCut.2.1 0
  refine ⟨|p| * √Cρ + √Cc, by positivity, fun n z hz i => ?_⟩
  have hρ := slowWeight_pos hW z
  have hρ' : 0 < slowWeight z ^ (p - 1) := Real.rpow_pos_of_pos hρ _
  have e : slowWeight z ^ p = slowWeight z ^ (p - 1) * slowWeight z := by rw [← Real.rpow_add_one hρ.ne', sub_add_cancel]
  obtain ⟨c0, c1, -, -, -⟩ := (hCut.1 n).2.2.2 z
  have hu2 : |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)| ≤ √Cρ := by
    have h := hCρ z hz
    rw [scaledJetNormSq_zero] at h; simp only [mul_zero, Real.rpow_zero, mul_one] at h
    have h2 : |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)| ≤ ‖lengthScale z • fderiv ℝ slowWeight z‖ := by
      have := (lengthScale z • fderiv ℝ slowWeight z).le_opNorm (coordDirection i)
      rw [norm_coordDirection, mul_one, ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs] at this
      exact this
    exact h2.trans (by simpa using Real.abs_le_sqrt h)
  have hv2 : |slowWeight z * lengthScale z * fderiv ℝ (exhaustionCutoff n) z (coordDirection i)| ≤ √Cc := by
    have h := (hCc n z hz).2 i
    rw [scaledJetNormSq_zero, Real.norm_eq_abs, sq_abs] at h
    exact Real.abs_le_sqrt h
  have ea : lengthScale z * complementCutoffWeightDeriv n p z (coordDirection i) = (1 - exhaustionCutoff n z) * p * slowWeight z ^ (p - 1) * (lengthScale z * fderiv ℝ slowWeight z (coordDirection i)) -
      slowWeight z ^ (p - 1) * (slowWeight z * lengthScale z * fderiv ℝ (exhaustionCutoff n) z (coordDirection i)) := by
    simp only [complementCutoffWeightDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, smul_eq_mul, e]
    ring
  rw [ea]
  have hX : |(1 - exhaustionCutoff n z) * p * slowWeight z ^ (p - 1) * (lengthScale z * fderiv ℝ slowWeight z (coordDirection i))| ≤
      |p| * slowWeight z ^ (p - 1) * √Cρ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - exhaustionCutoff n z), abs_of_pos hρ']
    have h1 : 1 - exhaustionCutoff n z ≤ 1 := by linarith
    have := abs_nonneg p
    have := abs_nonneg (lengthScale z * fderiv ℝ slowWeight z (coordDirection i))
    calc (1 - exhaustionCutoff n z) * |p| * slowWeight z ^ (p - 1) * |lengthScale z * fderiv ℝ slowWeight z (coordDirection i)|
        ≤ 1 * |p| * slowWeight z ^ (p - 1) * √Cρ := by gcongr
      _ = _ := by ring
  have hY : |slowWeight z ^ (p - 1) * (slowWeight z * lengthScale z * fderiv ℝ (exhaustionCutoff n) z (coordDirection i))| ≤ slowWeight z ^ (p - 1) * √Cc := by
    rw [abs_mul, abs_of_pos hρ']; exact mul_le_mul_of_nonneg_left hv2 hρ'.le
  rw [abs_le] at hX hY ⊢
  constructor <;> nlinarith [hX.1, hX.2, hY.1, hY.2]

theorem slowWeight_rpow_mul_norm_sq_le (hW : ScaleFunctionsProperties) (hCut : CutoffProperties) (p : ℝ) (n : ℕ) {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) :
    slowWeight z ^ (2 * p) * ‖f z‖ ^ 2 ≤
      ‖complementCutoffWeight n p z • f z‖ ^ 2 + 8 * ((n : ℝ) + 1) ^ 2 * (slowWeight z ^ (2 * (p - 1)) * ‖f z‖ ^ 2) := by
  have hρ := slowWeight_pos hW z
  obtain ⟨c0, c1, -, -, hout⟩ := (hCut.1 n).2.2.2 z
  have ht : 0 < slowWeight z ^ (2 * (p - 1)) := Real.rpow_pos_of_pos hρ _
  have e1 : slowWeight z ^ (2 * p) = slowWeight z ^ (2 * (p - 1)) * slowWeight z ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hρ]; ring_nf
  have e2 : ‖complementCutoffWeight n p z • f z‖ ^ 2 = (1 - exhaustionCutoff n z) ^ 2 * slowWeight z ^ (2 * p) * ‖f z‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, complementCutoffWeight, two_mul, Real.rpow_add hρ]; ring
  have key : slowWeight z ^ 2 * (1 - (1 - exhaustionCutoff n z) ^ 2) ≤ 8 * ((n : ℝ) + 1) ^ 2 := by
    by_cases hc : exhaustionCutoff n z = 0
    · rw [hc]; simp; positivity
    · have hlt : slowWeight z < 2 * ((n : ℝ) + 1) := by
        by_contra h; exact hc (hout (not_lt.1 h))
      have hq : 0 ≤ 1 - (1 - exhaustionCutoff n z) ^ 2 := by nlinarith
      have hq1 : 1 - (1 - exhaustionCutoff n z) ^ 2 ≤ 1 := by nlinarith
      have hr2 : slowWeight z ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
  have := mul_le_mul_of_nonneg_left key (mul_nonneg ht.le (sq_nonneg ‖f z‖))
  rw [e2, e1]
  nlinarith [sq_nonneg ‖f z‖]

theorem exists_norm_sq_firstOrderOperator_weight_smul_le (hW : ScaleFunctionsProperties) (hCut : CutoffProperties) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W') (p : ℝ) :
    ∃ E, 0 ≤ E ∧ ∀ n : ℕ, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
      ‖firstOrderOperator γ B (fun y => complementCutoffWeight n p y • f y) z‖ ^ 2 ≤
        2 * (slowWeight z ^ (2 * p) * ‖firstOrderOperator γ B f z‖ ^ 2) + 2 * E ^ 2 * (slowWeight z ^ (2 * (p - 1)) * ‖f z‖ ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_complementCutoffWeightDeriv hW hCut p
  refine ⟨K * ∑ i, ‖γ i‖, by positivity, fun n f hf z hz => ?_⟩
  have hfd : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
  rw [firstOrderOperator_smul γ B hfd (hasFDerivAt_complementCutoffWeight hW hCut n p hz)]
  have hρ := slowWeight_pos hW z
  have hρ' : 0 < slowWeight z ^ (p - 1) := Real.rpow_pos_of_pos hρ _
  have hρp : 0 < slowWeight z ^ p := Real.rpow_pos_of_pos hρ _
  have hS : ‖∑ i, (lengthScale z * complementCutoffWeightDeriv n p z (coordDirection i)) • γ i (f z)‖ ≤
      K * (∑ i, ‖γ i‖) * slowWeight z ^ (p - 1) * ‖f z‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |lengthScale z * complementCutoffWeightDeriv n p z (coordDirection i)| * ‖γ i (f z)‖ ≤ (K * slowWeight z ^ (p - 1)) * (‖γ i‖ * ‖f z‖) :=
          mul_le_mul (hK n z hz i) ((γ i).le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨c0, c1, -, -, -⟩ := (hCut.1 n).2.2.2 z
  have hm : |complementCutoffWeight n p z| ≤ slowWeight z ^ p := by
    unfold complementCutoffWeight
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - exhaustionCutoff n z), abs_of_pos hρp]
    nlinarith
  have hA : ‖complementCutoffWeight n p z • firstOrderOperator γ B f z‖ ≤ slowWeight z ^ p * ‖firstOrderOperator γ B f z‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have htot := (norm_add_le _ _).trans (add_le_add hA hS)
  have hx2 := pow_le_pow_left₀ (norm_nonneg _) htot 2
  have e1 : slowWeight z ^ (2 * p) = slowWeight z ^ p * slowWeight z ^ p := by rw [two_mul, Real.rpow_add hρ]
  have e2 : slowWeight z ^ (2 * (p - 1)) = slowWeight z ^ (p - 1) * slowWeight z ^ (p - 1) := by rw [two_mul, Real.rpow_add hρ]
  rw [e1, e2]
  nlinarith [sq_nonneg (slowWeight z ^ p * ‖firstOrderOperator γ B f z‖ - K * (∑ i, ‖γ i‖) * slowWeight z ^ (p - 1) * ‖f z‖)]

end
end WeightedFirstOrderEstimates
end MonopoleEquations
