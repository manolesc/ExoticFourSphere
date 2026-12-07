import MonopoleEquations.WeightedAnalysis.ScaledConfigurationWeights
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

def scaledDerivComponents {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (m : WarpedMetric) (f : ℂ → A) (z : ℂ) : Fin 4 → A :=
  ![Real.exp (-m.logConformalFactor z) • derivAlongReal f z, 0, Real.exp (-m.logConformalFactor z) • derivAlongImag f z, 0]

theorem gaugeCovariantDerivative_fst (D : CouplingPath) (s c : ℝ) (G : ℂ → ModelFibreAlgebra) (z : ℂ) (i : Fin 4) :
    (D.gaugeCovariantDerivative s c G z).fst i = (connectionWeights D s z i)⁻¹ • (scaledDerivComponents (D.warpedMetricAt s) G z i + fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ((D.referenceConfigurationAt s z).fst i)) (G z)) := by
  fin_cases i <;> rfl

theorem gaugeCovariantDerivative_snd (D : CouplingPath) (s c : ℝ) (G : ℂ → ModelFibreAlgebra) (z : ℂ) :
    (D.gaugeCovariantDerivative s c G z).snd = (D.spinorWeight s z)⁻¹ • ((G z).positivePart (D.referenceConfigurationAt s z).snd - c • (D.referenceConfigurationAt s z).snd) := rfl

theorem gaugePart_scaledDerivComponents (m : WarpedMetric) {G : ℂ → ModelFibreAlgebra} {z : ℂ} (hG : DifferentiableAt ℝ G z) (i : Fin 4) :
    (scaledDerivComponents m G z i).gaugePart = scaledDerivComponents m (fun x => (G x).gaugePart) z i := by
  fin_cases i
  · simp [scaledDerivComponents, gaugePart_smul, derivAlongReal_gaugePart hG]
  · simp [scaledDerivComponents, gaugePart_zero]
  · simp [scaledDerivComponents, gaugePart_smul, derivAlongImag_gaugePart hG]
  · simp [scaledDerivComponents, gaugePart_zero]

theorem gaugeAction_fst (hGF : GaugeActionCoordFormulas) {m : WarpedMetric} (hm : m.IsSmoothPositiveOn originComplement) {h : ℂ → GaugeAmbientAlgebra 2 2} (hh : IsSmoothUnitaryGauge originComplement h) {c : ℂ → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c originComplement) {z : ℂ} (hz : z ∈ originComplement) (i : Fin 4) :
    (planarGaugeAction m h c z).fst i = InfinitesimalGaugeAlgebra.adjointAction (h z) ((c z).fst i) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (scaledDerivComponents m h z i * star (h z)) := by
  obtain ⟨hAt, hAh, ha1, ha3, -⟩ := (hGF m originComplement hm h hh c hc).2.2.2 z hz
  have ee : Real.exp (m.logConformalFactor z) * Real.exp (-m.logConformalFactor z) = 1 := by rw [← Real.exp_add]; simp
  fin_cases i
  · apply eq_of_exp_smul_eq (m.logConformalFactor z)
    change potentialRe m (planarGaugeAction m h c) z = _
    rw [hAt]
    simp only [scaledDerivComponents, potentialRe, Fin.zero_eta, Matrix.cons_val_zero, smul_sub, map_smul, smul_mul_assoc, smul_smul, ee, one_smul]
  · change firstFiberPotential (planarGaugeAction m h c) z = _
    rw [ha1]; simp [scaledDerivComponents, firstFiberPotential]
  · apply eq_of_exp_smul_eq (m.logConformalFactor z)
    change potentialIm m (planarGaugeAction m h c) z = _
    rw [hAh]
    simp only [scaledDerivComponents, potentialIm, Fin.reduceFinMk, Matrix.cons_val, smul_sub, map_smul, smul_mul_assoc, smul_smul, ee, one_smul]
  · change secondFiberPotential (planarGaugeAction m h c) z = _
    rw [ha3]; simp [scaledDerivComponents, secondFiberPotential]

theorem gaugeAction_snd (m : WarpedMetric) (h : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ) :
    (planarGaugeAction m h c z).snd = bifundamentalDoubletFirstRep.groupAction (h z) (c z).snd := rfl

end MonopoleEquations.ScaledConfigurationCalculus
