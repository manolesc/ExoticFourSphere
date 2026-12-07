import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace SmoothUnitaryGauge
theorem isSmoothUnitaryGauge_mul {U : Set ℂ} {g h : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hh : IsSmoothUnitaryGauge U h) : IsSmoothUnitaryGauge U (g * h) :=
  ⟨hg.contDiffOn.mul hh.contDiffOn, fun z hz => mul_mem (hg.mem_unitary z hz) (hh.mem_unitary z hz)⟩
theorem contDiff_unitaryExp : ContDiff ℝ ∞ expTwoThirds := by
  unfold expTwoThirds
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul contDiff_id)
theorem zero_mem_Icc_zero_one : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
end SmoothUnitaryGauge
open SmoothUnitaryGauge

theorem exponentTypeGaugeInvariant_holds [Fact ExtensionGaugeEquivalentOfWeighted] [Fact CoverIntertwinerDescends] [Fact TypeGaugeInvariance] [Fact IntertwinerIsWeightedGauge] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties]
    [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact WeightedVariationCharacterization] [Fact CylinderChartProperties] : ExponentTypeGaugeInvariant := by
  intro y hy y' hy' c c' cU cU' hc hc' hE hE'
  obtain ⟨-, -, h3, hsub, -, -, hsin⟩ := (Fact.out : TypeClassificationProperties)
  have hyT := hsub hy
  have hyT' := hsub hy'
  constructor
  · rintro ⟨gu, hgu, hcU'⟩
    obtain ⟨sc, ec, -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 zero_mem_Icc_zero_one).2.2 y c hc
    obtain ⟨sc', ec', -⟩ := ((Fact.out : WeightedVariationCharacterization) 0 zero_mem_Icc_zero_one).2.2 y' c' hc'
    obtain ⟨-, -, hT⟩ := (Fact.out : TorusGaugeCylinderProperties) y
    obtain ⟨-, gT', hT'⟩ := (Fact.out : TorusGaugeCylinderProperties) y'
    obtain ⟨-, gTn, -⟩ := (Fact.out : TorusGaugeCylinderProperties) (-y)
    obtain ⟨e1, -, -⟩ := ((hT c sc ec).2.2.2 hyT).2.2 cU hE
    obtain ⟨-, e2, -⟩ := ((hT' c' sc' ec').2.2.2 hyT').2.2 cU' hE'
    have hguO : IsSmoothUnitaryGauge puncturedPlane gu := ⟨hgu.contDiffOn.mono (Set.subset_univ _), fun z _ => hgu.mem_unitary z (Set.mem_univ z)⟩
    have e3 := (Fact.out : BranchedCylinderCoverProperties).2.2.2.2 gu cU hguO hE.1.contDiffOn
    have hgE : IsSmoothUnitaryGauge Set.univ (fun w => gu (expTwoThirds w)) :=
      ⟨((contDiffOn_univ.1 hgu.contDiffOn).comp contDiff_unitaryExp).contDiffOn, fun z _ => hgu.mem_unitary _ (Set.mem_univ _)⟩
    have hsm : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := ((Fact.out : CylinderChartProperties).1 0 zero_mem_Icc_zero_one).1.isSmoothPositiveOn_source
    have stc : ContDiff ℝ ∞ (toCylinderFrame c) := ((Fact.out : CylinderCoverProperties).2.1 c).2.2.2.2.1 sc
    have GF := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hsm
    have hG : IsSmoothUnitaryGauge Set.univ (torusExpIm y' * ((fun w => gu (expTwoThirds w)) * torusExpIm (-y))) := isSmoothUnitaryGauge_mul gT' (isSmoothUnitaryGauge_mul hgE gTn)
    have key : toCylinderFrame c' = planarGaugeAction (cylinderMetric 0) (torusExpIm y' * ((fun w => gu (expTwoThirds w)) * torusExpIm (-y))) (toCylinderFrame c) := by
      have a1 : planarGaugeAction (cylinderMetric 0) ((fun w => gu (expTwoThirds w)) * torusExpIm (-y)) (toCylinderFrame c) =
          planarGaugeAction (cylinderMetric 0) (fun w => gu (expTwoThirds w)) (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) :=
        funext fun z => (GF _ hgE (toCylinderFrame c) stc.contDiffOn).2.1 _ gTn z (Set.mem_univ z)
      have a2 : planarGaugeAction (cylinderMetric 0) (torusExpIm y' * ((fun w => gu (expTwoThirds w)) * torusExpIm (-y))) (toCylinderFrame c) =
          planarGaugeAction (cylinderMetric 0) (torusExpIm y') (planarGaugeAction (cylinderMetric 0) ((fun w => gu (expTwoThirds w)) * torusExpIm (-y)) (toCylinderFrame c)) :=
        funext fun z => (GF _ gT' (toCylinderFrame c) stc.contDiffOn).2.1 _ (isSmoothUnitaryGauge_mul hgE gTn) z (Set.mem_univ z)
      rw [a2, a1, ← e1, ← e3, ← hcU']
      exact e2
    obtain ⟨γ, -, g, hg, eg, -, hcc, hlim⟩ := (Fact.out : CoverIntertwinerDescends) 0 zero_mem_Icc_zero_one y y' c c' _ hc hc' hG key
    obtain ⟨s0, s1, s2, s3⟩ := (Fact.out : TypeGaugeInvariance) 0 zero_mem_Icc_zero_one y y' c c' g hc hc' hg eg hcc
    have al := (h3 y hyT).1
    have al' := (h3 y' hyT').1
    have hyy : y = y' := by
      funext i
      fin_cases i
      · exact hsin _ _ al.1 al'.1 s0
      · exact hsin _ _ al.2 al'.2 s1
      · exact s2
      · exact s3
    subst hyy
    exact ⟨rfl, g, (Fact.out : IntertwinerIsWeightedGauge) 0 zero_mem_Icc_zero_one y c c' g hc hc' hg eg hcc hlim, hcc⟩
  · rintro ⟨rfl, hW⟩
    exact (Fact.out : ExtensionGaugeEquivalentOfWeighted) y hyT c c' cU cU' hc hE hE' hW

instance instFactExponentTypeGaugeInvariant
    [Fact ExtensionGaugeEquivalentOfWeighted] [Fact CoverIntertwinerDescends] [Fact TypeGaugeInvariance] [Fact IntertwinerIsWeightedGauge] [Fact TorusGaugeCylinderProperties] [Fact BranchedCylinderCoverProperties] [Fact CylinderCoverProperties]
    [Fact TypeClassificationProperties] [Fact GaugeActionCoordFormulas] [Fact WeightedVariationCharacterization] [Fact CylinderChartProperties] : Fact ExponentTypeGaugeInvariant := ⟨exponentTypeGaugeInvariant_holds⟩
end MonopoleEquations
