import MonopoleEquations.WeightedAnalysis.SlowWeightRegionSplitting
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeVariationDecay

def scaledFieldComponentFirst (D : CouplingPath) (u : ℂ → FieldSpace) (z : ℂ) : GaugeAmbientAlgebra 2 2 := InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 0))
def scaledFieldComponentThird (D : CouplingPath) (u : ℂ → FieldSpace) (z : ℂ) : GaugeAmbientAlgebra 2 2 := InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 2))
def expConformalWeight (D : CouplingPath) (s : ℝ) (z : ℂ) : ℝ := Real.exp ((D.warpedMetricAt s).logConformalFactor z) * D.baseConnectionWeight s z
def torusElementAt (D : CouplingPath) (s : ℝ) : GaugeAmbientAlgebra 2 2 := InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.torusParameter s))

theorem toGaugeAlgebra_potentialRe_variation (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.variation s u) z) = expConformalWeight D s z • scaledFieldComponentFirst D u z := by
  have : (D.variation s u z).fst 0 = D.baseConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 0) := rfl
  simp only [potentialRe, this, map_smul, smul_smul, expConformalWeight, scaledFieldComponentFirst]

theorem toGaugeAlgebra_potentialIm_variation (D : CouplingPath) (s : ℝ) (u : ℂ → FieldSpace) (z : ℂ) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.variation s u) z) = expConformalWeight D s z • scaledFieldComponentThird D u z := by
  have : (D.variation s u z).fst 2 = D.baseConnectionWeight s z • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ((u z).fst 2) := rfl
  simp only [potentialIm, this, map_smul, smul_smul, expConformalWeight, scaledFieldComponentThird]

theorem warpedMetricAt_isSmoothPositiveOn [Fact InterpolatedMetricFamilyProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement :=
  ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 _ (hD.path_isAdmissible.admissibleAt s).mem_unitInterval).1

theorem derivAlongReal_derivAlongImag_of_gaugeAction [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (g : ℂ → GaugeAmbientAlgebra 2 2) (hg : IsSmoothUnitaryGauge originComplement g) (u u' : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ (D.configuration s u) originComplement)
    (hgu : ∀ z ∈ originComplement, D.configuration s u' z = planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u) z) (z : ℂ) (hz : z ∈ originComplement) :
    derivAlongReal g z = expConformalWeight D s z • (g z * scaledFieldComponentFirst D u z - scaledFieldComponentFirst D u' z * g z) +
      (diskCutoff z * z.im / ‖z‖ ^ 2) • (g z * torusElementAt D s - torusElementAt D s * g z) ∧
    derivAlongImag g z = expConformalWeight D s z • (g z * scaledFieldComponentThird D u z - scaledFieldComponentThird D u' z * g z) -
      (diskCutoff z * z.re / ‖z‖ ^ 2) • (g z * torusElementAt D s - torusElementAt D s * g z) := by
  have h := ((Fact.out : GaugeActionCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) g hg (D.configuration s u) hc).2.2.2 z hz
  have hS := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.1 (D.path.tauAt s) (hD.path_isAdmissible.admissibleAt s).mem_unitInterval (D.path.exponentsAt s)).2.2 z hz
  have hu : g z ∈ unitary (GaugeAmbientAlgebra 2 2) := hg.mem_unitary z hz
  have hsg : star (g z) * g z = 1 := Unitary.star_mul_self_of_mem hu
  have hA : potentialRe (D.warpedMetricAt s) (D.configuration s u') z = potentialRe (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u)) z := by
    simp only [potentialRe]; rw [hgu z hz]
  have hH : potentialIm (D.warpedMetricAt s) (D.configuration s u') z = potentialIm (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g (D.configuration s u)) z := by
    simp only [potentialIm]; rw [hgu z hz]
  have hcA : ∀ v : ℂ → FieldSpace, potentialRe (D.warpedMetricAt s) (D.configuration s v) z = potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z + potentialRe (D.warpedMetricAt s) (D.variation s v) z := by
    intro v; simp [CouplingPath.configuration, potentialRe, smul_add]
  have hcH : ∀ v : ℂ → FieldSpace, potentialIm (D.warpedMetricAt s) (D.configuration s v) z = potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z + potentialIm (D.warpedMetricAt s) (D.variation s v) z := by
    intro v; simp [CouplingPath.configuration, potentialIm, smul_add]
  have hrA : potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = (diskCutoff z * z.im / ‖z‖ ^ 2) • torusVector (D.torusParameter s) := hS.2.2.1
  have hrH : potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = -(diskCutoff z * z.re / ‖z‖ ^ 2) • torusVector (D.torusParameter s) := hS.2.2.2.1
  constructor
  · have e0 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z)) =
        InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe (D.warpedMetricAt s) (D.configuration s u) z) - potentialRe (D.warpedMetricAt s) (D.configuration s u') z := by
      rw [hA, h.1]; abel
    have e1 : derivAlongReal g z * star (g z) = g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u) z) * star (g z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u') z) := by
      rw [← h.2.2.2.2.2.2.1, e0, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
    have e2 : derivAlongReal g z = g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u) z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe (D.warpedMetricAt s) (D.configuration s u') z) * g z := by
      calc derivAlongReal g z = derivAlongReal g z * star (g z) * g z := by rw [mul_assoc, hsg, mul_one]
        _ = _ := by rw [e1, sub_mul, mul_assoc _ (star (g z)), hsg, mul_one]
    rw [e2, hcA, hcA, map_add, map_add, toGaugeAlgebra_potentialRe_variation, toGaugeAlgebra_potentialRe_variation, hrA, map_smul]
    simp only [torusElementAt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  · have e0 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z)) =
        InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm (D.warpedMetricAt s) (D.configuration s u) z) - potentialIm (D.warpedMetricAt s) (D.configuration s u') z := by
      rw [hH, h.2.1]; abel
    have e1 : derivAlongImag g z * star (g z) = g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u) z) * star (g z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u') z) := by
      rw [← h.2.2.2.2.2.2.2.1, e0, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
    have e2 : derivAlongImag g z = g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u) z) -
        InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm (D.warpedMetricAt s) (D.configuration s u') z) * g z := by
      calc derivAlongImag g z = derivAlongImag g z * star (g z) * g z := by rw [mul_assoc, hsg, mul_one]
        _ = _ := by rw [e1, sub_mul, mul_assoc _ (star (g z)), hsg, mul_one]
    rw [e2, hcH, hcH, map_add, map_add, toGaugeAlgebra_potentialIm_variation, toGaugeAlgebra_potentialIm_variation, hrH, map_smul]
    simp only [torusElementAt, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, neg_smul, mul_neg, neg_mul]
    abel

theorem gaugeAction_congr [Fact GaugeActionCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact FieldComponentProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
    (g₁ g₂ : ℂ → GaugeAmbientAlgebra 2 2) (h1 : IsSmoothUnitaryGauge originComplement g₁) (h2 : IsSmoothUnitaryGauge originComplement g₂) (he : ∀ z ∈ originComplement, g₁ z = g₂ z)
    (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c originComplement) (z : ℂ) (hz : z ∈ originComplement) :
    planarGaugeAction (D.warpedMetricAt s) g₁ c z = planarGaugeAction (D.warpedMetricAt s) g₂ c z := by
  have hev : g₁ =ᶠ[𝓝 z] g₂ := Filter.eventuallyEq_of_mem (isOpen_puncturedPlane.mem_nhds hz) he
  have hdt : derivAlongReal g₁ z = derivAlongReal g₂ z := by simp only [derivAlongReal]; rw [hev.fderiv_eq]
  have hdh : derivAlongImag g₁ z = derivAlongImag g₂ z := by simp only [derivAlongImag]; rw [hev.fderiv_eq]
  have hG := (Fact.out : GaugeActionCoordFormulas)
  have e1 := (hG (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) g₁ h1 c hc).2.2.2 z hz
  have e2 := (hG (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) g₂ h2 c hc).2.2.2 z hz
  have hz' := he z hz
  have hAt : potentialRe (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g₁ c) z = potentialRe (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g₂ c) z := by
    rw [e1.1, e2.1, hz', hdt]
  have hAh : potentialIm (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g₁ c) z = potentialIm (D.warpedMetricAt s) (planarGaugeAction (D.warpedMetricAt s) g₂ c) z := by
    rw [e1.2.1, e2.2.1, hz', hdh]
  have ha1 : firstFiberPotential (planarGaugeAction (D.warpedMetricAt s) g₁ c) z = firstFiberPotential (planarGaugeAction (D.warpedMetricAt s) g₂ c) z := by rw [e1.2.2.1, e2.2.2.1, hz']
  have ha3 : secondFiberPotential (planarGaugeAction (D.warpedMetricAt s) g₁ c) z = secondFiberPotential (planarGaugeAction (D.warpedMetricAt s) g₂ c) z := by rw [e1.2.2.2.1, e2.2.2.2.1, hz']
  have hph : spinorField (planarGaugeAction (D.warpedMetricAt s) g₁ c) z = spinorField (planarGaugeAction (D.warpedMetricAt s) g₂ c) z := by rw [e1.2.2.2.2.1, e2.2.2.2.2.1, hz']
  simp only [potentialRe, potentialIm] at hAt hAh
  have hF := (Fact.out : FieldComponentProperties).2.1
  rw [← hF (planarGaugeAction (D.warpedMetricAt s) g₁ c z), ← hF (planarGaugeAction (D.warpedMetricAt s) g₂ c z)]
  refine congrArg₂ mkField ?_ hph
  · funext i
    fin_cases i
    · exact smul_right_injective GaugeAlgebra (Real.exp_pos _).ne' hAt
    · exact ha1
    · exact smul_right_injective GaugeAlgebra (Real.exp_pos _).ne' hAh
    · exact ha3

end PlanarGaugeVariationDecay
end MonopoleEquations
