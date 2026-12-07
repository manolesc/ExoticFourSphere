import MonopoleEquations.ExponentialDecay.SpinorTwistPeriodicity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace SpinorFieldDecay

def frameComponentsOneThree : FieldSpace →L[ℝ] GaugeAlgebra × GaugeAlgebra := (piLpProj GaugeAlgebra 1 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).prod (piLpProj GaugeAlgebra 3 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)
def frameComponentTwo : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace

lemma fiberPotentials_eq_frameComponentsOneThree (u : ℂ → FieldSpace) : fiberPotentials u = fun w => frameComponentsOneThree (u w) := rfl
lemma spinorField_eq_orthogonalSumSnd (u : ℂ → FieldSpace) : spinorField u = fun w => orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace (u w) := rfl
lemma potentialIm_cylinderMetric_eq_exp_smul_frameComponentTwo (τ : ℝ) (u : ℂ → FieldSpace) : potentialIm (cylinderMetric τ) u = fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • frameComponentTwo (u w) := rfl

lemma leftHalfPlane_mono {a b : ℝ} (h : a ≤ b) : leftHalfPlane a ⊆ leftHalfPlane b := fun x hx => by
  simp only [leftHalfPlane, Set.mem_setOf_eq] at hx ⊢; linarith

section
variable {t₀ t' τ : ℝ} {y : Fin 4 → ℝ} {u : ℂ → FieldSpace}

lemma contDiffOn_fiberPotentials (hu : IsHalfCylinderSolution t₀ t' τ y u) : ContDiffOn ℝ ∞ (fiberPotentials u) (leftHalfPlane (1 / 2)) := by
  rw [fiberPotentials_eq_frameComponentsOneThree]; exact frameComponentsOneThree.contDiff.comp_contDiffOn hu.contDiffOn
lemma contDiffOn_spinorField (hu : IsHalfCylinderSolution t₀ t' τ y u) : ContDiffOn ℝ ∞ (spinorField u) (leftHalfPlane (1 / 2)) := by
  rw [spinorField_eq_orthogonalSumSnd]; exact (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hu.contDiffOn
lemma contDiff_logConformalFactor (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (cylinderMetric τ).logConformalFactor :=
  contDiffOn_univ.1 (cylinderMetric_isSmoothPositiveOn_univ hC hτ).contDiffOn_logConformalFactor
lemma contDiff_exp_logConformalFactor (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) := (contDiff_logConformalFactor hC hτ).exp
lemma contDiffOn_potentialIm (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (potentialIm (cylinderMetric τ) u) (leftHalfPlane (1 / 2)) := by
  rw [potentialIm_cylinderMetric_eq_exp_smul_frameComponentTwo]; exact (contDiff_exp_logConformalFactor hC hτ).contDiffOn.smul (frameComponentTwo.contDiff.comp_contDiffOn hu.contDiffOn)
lemma contDiffOn_shiftedPotentialIm (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (shiftedPotentialIm τ y u) (leftHalfPlane (1 / 2)) :=
  (contDiffOn_potentialIm hC hτ hu).add contDiffOn_const
lemma contDiff_derivAlong_logConformalWarpProduct (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ (derivAlongReal (logConformalWarpProduct (cylinderMetric τ))) ∧ ContDiff ℝ ∞ (derivAlongImag (logConformalWarpProduct (cylinderMetric τ))) := by
  have h := (contDiff_infty_iff_fderiv.1 (contDiff_logConformalWarpProduct hC hτ)).2
  exact ⟨h.clm_apply contDiff_const, h.clm_apply contDiff_const⟩
lemma contDiffOn_exp_smul_fiberPotentialCoupling (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • fiberPotentialCoupling (fiberPotentials u w)) (leftHalfPlane (1 / 2)) :=
  (contDiff_exp_logConformalFactor hC hτ).contDiffOn.smul (fiberPotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_fiberPotentials hu))
lemma contDiffOn_rescaledSpinorPotential (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (rescaledSpinorPotential τ y u) (leftHalfPlane (1 / 2)) :=
  (basePotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_shiftedPotentialIm hC hτ hu)).add (contDiffOn_exp_smul_fiberPotentialCoupling hC hτ hu)
lemma contDiffOn_spinorPotential (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (spinorPotential τ u) (leftHalfPlane (1 / 2)) :=
  ((((basePotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_potentialIm hC hτ hu)).sub
    ((contDiff_derivAlong_logConformalWarpProduct hC hτ).1.contDiffOn.smul contDiffOn_const)).add
    ((contDiff_derivAlong_logConformalWarpProduct hC hτ).2.contDiffOn.smul contDiffOn_const)).add (contDiffOn_exp_smul_fiberPotentialCoupling hC hτ hu))
lemma contDiffOn_rescaledSpinor (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) :
    ContDiffOn ℝ ∞ (rescaledSpinor τ u) (leftHalfPlane (1 / 2)) :=
  (((contDiff_logConformalWarpProduct hC hτ).div_const 2).exp).contDiffOn.smul (contDiffOn_spinorField hu)

lemma contDiffAt_of_contDiffOn_leftHalfPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {F : ℂ → A} {s : ℝ}
    (h : ContDiffOn ℝ ∞ F (leftHalfPlane s)) {x : ℂ} (hx : x ∈ leftHalfPlane s) (n : ℕ) : ContDiffAt ℝ n F x :=
  (h.contDiffAt ((isOpen_leftHalfPlane _).mem_nhds hx)).of_le (natCast_le_infty n)

lemma two_div_three_le_coneExponent_and_le_one (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 2 / 3 ≤ coneExponent τ ∧ coneExponent τ ≤ 1 := by
  simp only [coneExponent]; constructor <;> linarith [hτ.1, hτ.2]

lemma iteratedFDerivNorm_exp_smul_fiberPotentialCoupling_le (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, w.re < -1 →
      iteratedFDerivNorm n (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w) • fiberPotentialCoupling (fiberPotentials u w)) w ≤ K * Real.exp (w.re / 2) := by
  obtain ⟨C0, -, hbb, -⟩ := hu.exists_expBoundedOnLeftHalfPlane
  obtain ⟨hκ1, hκ2⟩ := two_div_three_le_coneExponent_and_le_one hτ
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (‖fiberPotentialCoupling‖ * |C0 (n - i)|), by positivity,
    fun w hw => ?_⟩
  have hU : IsOpen (leftHalfPlane (-1)) := isOpen_leftHalfPlane _
  have hwU : w ∈ leftHalfPlane (-1) := hw
  have hs := leftHalfPlane_mono (show (-1 : ℝ) ≤ 1 / 2 by norm_num)
  have hf : ContDiffOn ℝ ∞ (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) (leftHalfPlane (-1)) := (contDiff_exp_logConformalFactor hC hτ).contDiffOn
  have hG : ContDiffOn ℝ ∞ (fun w => fiberPotentialCoupling (fiberPotentials u w)) (leftHalfPlane (-1)) :=
    (fiberPotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_fiberPotentials hu)).mono hs
  refine (iteratedFDerivNorm_smul_le hU hf hG hwU n).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hσeq : Set.EqOn (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) (fun w : ℂ => Real.exp (coneExponent τ * w.re))
      (leftHalfPlane (-1)) := fun x hx => by
    simp only
    rw [(hC.1 τ hτ).2 x (le_of_lt hx)]
  have e1 : iteratedFDerivNorm i (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) w ≤ Real.exp (coneExponent τ * w.re) := by
    rw [iteratedFDerivNorm_eq_of_eqOn hU hσeq hwU]; exact iteratedFDerivNorm_exp_mul_re_le _ (by linarith) hκ2 i w
  have e2 : iteratedFDerivNorm (n - i) (fun w => fiberPotentialCoupling (fiberPotentials u w)) w ≤
      ‖fiberPotentialCoupling‖ * (|C0 (n - i)| * Real.exp (-(1 / 10) * w.re)) := by
    refine (iteratedFDerivNorm_clm_apply_le fiberPotentialCoupling (contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_fiberPotentials hu) (hs hwU) _)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hw0 : w.re ≤ 0 := by have : w.re < -1 := hw; linarith
    exact (hbb (n - i) w hw0).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have e3 : Real.exp (coneExponent τ * w.re) * Real.exp (-(1 / 10) * w.re) ≤ Real.exp (w.re / 2) := by
    rw [← Real.exp_add]
    have : w.re < -1 := hw
    exact Real.exp_le_exp.2 (by nlinarith)
  have d2 : 0 ≤ iteratedFDerivNorm (n - i) (fun w => fiberPotentialCoupling (fiberPotentials u w)) w := norm_nonneg _
  have hc : (0 : ℝ) ≤ n.choose i := by positivity
  calc (n.choose i : ℝ) * iteratedFDerivNorm i (fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) w * iteratedFDerivNorm (n - i) (fun w => fiberPotentialCoupling (fiberPotentials u w)) w
      ≤ (n.choose i : ℝ) * Real.exp (coneExponent τ * w.re) *
        (‖fiberPotentialCoupling‖ * (|C0 (n - i)| * Real.exp (-(1 / 10) * w.re))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hc) e2 d2 (by positivity)
    _ = (n.choose i * (‖fiberPotentialCoupling‖ * |C0 (n - i)|)) *
        (Real.exp (coneExponent τ * w.re) * Real.exp (-(1 / 10) * w.re)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e3 (by positivity)

lemma iteratedFDerivNorm_rescaledSpinorPotential_le (hC : CylinderChartProperties) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hu : IsHalfCylinderSolution t₀ t' τ y u) {CA : ℕ → ℝ}
    (hA : ExpBoundedOnLeftHalfPlane (coneExponent τ) 0 CA (shiftedPotentialIm τ y u)) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℂ, w.re < -1 → iteratedFDerivNorm n (rescaledSpinorPotential τ y u) w ≤ K * Real.exp (w.re / 2) := by
  obtain ⟨K4, hK4, h4⟩ := iteratedFDerivNorm_exp_smul_fiberPotentialCoupling_le hC hτ hu n
  obtain ⟨hκ1, -⟩ := two_div_three_le_coneExponent_and_le_one hτ
  refine ⟨‖basePotentialCoupling‖ * |CA n| + K4, by positivity, fun w hw => ?_⟩
  have hs := leftHalfPlane_mono (show (-1 : ℝ) ≤ 1 / 2 by norm_num)
  have hwU : w ∈ leftHalfPlane (1 / 2) := hs hw
  have hw0 : w.re ≤ 0 := by have : w.re < -1 := hw; linarith
  have ha : ContDiffAt ℝ n (fun w => basePotentialCoupling (shiftedPotentialIm τ y u w)) w :=
    contDiffAt_of_contDiffOn_leftHalfPlane (basePotentialCoupling.contDiff.comp_contDiffOn (contDiffOn_shiftedPotentialIm hC hτ hu)) hwU n
  have hb := contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_exp_smul_fiberPotentialCoupling hC hτ hu) hwU n
  refine (iteratedFDerivNorm_add_le ha hb).trans ?_
  have e1 : iteratedFDerivNorm n (fun w => basePotentialCoupling (shiftedPotentialIm τ y u w)) w ≤ ‖basePotentialCoupling‖ * |CA n| * Real.exp (w.re / 2) := by
    refine (iteratedFDerivNorm_clm_apply_le basePotentialCoupling (contDiffAt_of_contDiffOn_leftHalfPlane (contDiffOn_shiftedPotentialIm hC hτ hu) hwU n)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (hA n w hw0).trans ?_
    refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (abs_nonneg _)
  have e2 := h4 w hw
  linarith [show (‖basePotentialCoupling‖ * |CA n| + K4) * Real.exp (w.re / 2) =
    ‖basePotentialCoupling‖ * |CA n| * Real.exp (w.re / 2) + K4 * Real.exp (w.re / 2) by ring]
end

end SpinorFieldDecay
end MonopoleEquations
