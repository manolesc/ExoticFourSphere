import MonopoleEquations.ExponentialDecay.CylinderFrameSmoothness
open scoped ContDiff Topology Nat Quaternion
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace LogStripDerivativeBounds
open PlanarFieldEquations

lemma warpedMetric_isSmoothPositiveOn (hMZ : InterpolatedMetricFamilyProperties) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (R : ℝ) : (warpedMetric τ).IsSmoothPositiveOn (puncturedPlane ∩ ball 0 R) := by
  have h := (hMZ.2.2.2.2.2.1 τ hτ).1
  exact ⟨isOpen_puncturedPlane_inter_ball R, h.contDiffOn_logConformalFactor.mono inter_subset_left, h.contDiffOn_firstFiberWarp.mono inter_subset_left, h.contDiffOn_secondFiberWarp.mono inter_subset_left,
    fun z hz => h.fiberWarps_pos z hz.1⟩

lemma isSmoothUnitaryGauge_puncturedPlane_inter_ball {k : ℂ → GaugeAmbientAlgebra 2 2} {R : ℝ} (hk : IsSmoothUnitaryGauge (ball 0 R) k) : IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 R) k :=
  ⟨hk.contDiffOn.mono inter_subset_right, fun z hz => hk.mem_unitary z hz.2⟩

lemma fst_zero_eq_exp_smul_potentialRe (m : WarpedMetric) (x : ℂ → FieldSpace) (z : ℂ) : (x z).fst 0 = Real.exp (-m.logConformalFactor z) • potentialRe m x z := by
  simp [potentialRe, smul_smul, ← Real.exp_add]

lemma fst_two_eq_exp_smul_potentialIm (m : WarpedMetric) (x : ℂ → FieldSpace) (z : ℂ) : (x z).fst 2 = Real.exp (-m.logConformalFactor z) • potentialIm m x z := by
  simp [potentialIm, smul_smul, ← Real.exp_add]

lemma gaugeAction_sub_referenceConfiguration_components (hGF : GaugeActionCoordFormulas) (hSA : SeedReferenceProperties) (hMZ : InterpolatedMetricFamilyProperties) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ) (hc : ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R))
    (hk : IsSmoothUnitaryGauge (ball 0 R) k) (z : ℂ) (hz : z ∈ puncturedPlane ∩ ball 0 R) :
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).fst 0 = Real.exp (-(warpedMetric τ).logConformalFactor z) • (InfinitesimalGaugeAlgebra.adjointAction (k z) (potentialRe (warpedMetric τ) c z) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal k z * star (k z)) - (radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y) ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).fst 2 = Real.exp (-(warpedMetric τ).logConformalFactor z) • (InfinitesimalGaugeAlgebra.adjointAction (k z) (potentialIm (warpedMetric τ) c z) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag k z * star (k z)) + (radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector y) ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).fst 1 = InfinitesimalGaugeAlgebra.adjointAction (k z) (firstFiberPotential c z) - ((1 - radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).fst 3 = InfinitesimalGaugeAlgebra.adjointAction (k z) (secondFiberPotential c z) - ((1 - radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧
    ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).snd = bifundamentalDoubletFirstRep.groupAction (k z) (spinorField c z) - (1 - radialCutoff z) • basePointSpinor := by
  obtain ⟨-, -, -, hG⟩ := hGF (warpedMetric τ) _ (warpedMetric_isSmoothPositiveOn hMZ τ hτ R) k (isSmoothUnitaryGauge_puncturedPlane_inter_ball hk) c hc
  obtain ⟨gAt, gAh, ga1, ga3, gph, -⟩ := hG z hz
  obtain ⟨-, -, hcr⟩ := hSA.2.2.2.2.2.1 τ hτ y
  obtain ⟨-, -, rAt, rAh, ra1, ra3, rph⟩ := hcr z hz.1
  have e0 : ∀ i, ((planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y) z).fst i = (planarGaugeAction (warpedMetric τ) k c z).fst i - (referenceConfiguration τ y z).fst i :=
    fun i => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, fst_zero_eq_exp_smul_potentialRe (warpedMetric τ) (planarGaugeAction (warpedMetric τ) k c), fst_zero_eq_exp_smul_potentialRe (warpedMetric τ) (referenceConfiguration τ y), gAt, rAt, ← smul_sub]
  · rw [e0, fst_two_eq_exp_smul_potentialIm (warpedMetric τ) (planarGaugeAction (warpedMetric τ) k c), fst_two_eq_exp_smul_potentialIm (warpedMetric τ) (referenceConfiguration τ y), gAh, rAh, ← smul_sub]
    congr 1; rw [neg_smul, sub_neg_eq_add]
  · rw [e0]; exact congrArg₂ (· - ·) ga1 ra1
  · rw [e0]; exact congrArg₂ (· - ·) ga3 ra3
  · exact congrArg₂ (· - ·) gph rph

def connectionComponentInclusion (i : Fin 4) : GaugeAlgebra →L[ℝ] FieldSpace :=
  orthogonalSumProd (piLpCLM fun l => if l = i then ContinuousLinearMap.id ℝ GaugeAlgebra else 0) 0

def spinorInclusion : MatterSpace →L[ℝ] FieldSpace := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ MatterSpace)

lemma eq_sum_componentInclusion_add_spinorInclusion (x : FieldSpace) : x = connectionComponentInclusion 0 (x.fst 0) + connectionComponentInclusion 1 (x.fst 1) + connectionComponentInclusion 2 (x.fst 2) + connectionComponentInclusion 3 (x.fst 3) + spinorInclusion x.snd := by
  have h1 : ∀ i : Fin 4, (connectionComponentInclusion 0 (x.fst 0) + connectionComponentInclusion 1 (x.fst 1) + connectionComponentInclusion 2 (x.fst 2) + connectionComponentInclusion 3 (x.fst 3) + spinorInclusion x.snd).fst i = x.fst i := by
    intro i
    fin_cases i <;> simp [connectionComponentInclusion, spinorInclusion, orthogonalSumProd, piLpCLM]
  have h2 : (connectionComponentInclusion 0 (x.fst 0) + connectionComponentInclusion 1 (x.fst 1) + connectionComponentInclusion 2 (x.fst 2) + connectionComponentInclusion 3 (x.fst 3) + spinorInclusion x.snd).snd = x.snd := by
    simp [connectionComponentInclusion, spinorInclusion, orthogonalSumProd, piLpCLM]
  exact (WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext h1) h2)).symm

end LogStripDerivativeBounds
end MonopoleEquations
