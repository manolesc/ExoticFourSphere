import MonopoleEquations.RadialAndCylinderGauges.TorusRotationLiftGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TorusGaugeSymmetry
open PlanarFieldEquations

theorem toCylinderFrameOfBranched_congr {g g' : ℂ → FieldSpace} (h : ∀ u, u ≠ 0 → g u = g' u) : toCylinderFrameOfBranched g = toCylinderFrameOfBranched g' := by
  funext w
  simp only [toCylinderFrameOfBranched, fieldPullback]
  rw [h (expTwoThirds w) (Complex.exp_ne_zero _)]

theorem torusExpIm_mul_neg [Fact TypeClassificationProperties] (y : Fin 4 → ℝ) : torusExpIm y * torusExpIm (-y) = 1 := by
  funext w
  obtain ⟨-, -, -, -, hm, -⟩ := (Fact.out : TypeClassificationProperties)
  simp only [Pi.mul_apply, Pi.one_apply, torusExpIm]
  rw [(hm y (-y) w.im).1, add_neg_cancel, torusExp_zero_left]

end TorusGaugeSymmetry
open PlanarFieldEquations TorusGaugeSymmetry

theorem torusGaugeCylinderProperties_holds [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TypeClassificationProperties] [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] : TorusGaugeCylinderProperties := by
  intro y
  refine ⟨satisfiesShiftRelation_torusExpIm y, isSmoothUnitaryGauge_torusExpIm y, fun c hc hz => ?_⟩
  obtain ⟨-, hZ2, -⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨-, -, -, -, hsm, hper⟩ := hZ2 c
  have hC := hsm hc
  have hP := hper hz
  have hPF : IsGaugePeriodic (typeIsotropy y) (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) := isGaugePeriodic_gaugeAction_torusExpIm y _ hC hP
  have heq : ∀ u ∈ puncturedPlane, toBranchedFrame y c u = branchedOfCylinderFrame (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) u :=
    fun u hu => toBranchedFrame_eq_gaugeAction y c hC hu
  refine ⟨hPF, isGaugePeriodic_fieldSymmetryAction_torusExpIm y _ hP, fun u hu => ⟨heq u hu, toBranchedFrameVariation_eq y c hu⟩, fun hy => ?_⟩
  obtain ⟨hChg, hU2, hU3, -⟩ := (Fact.out : BranchedCylinderCoverProperties)
  obtain ⟨hGs, hGc, hG1, -⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hChg.isSmoothPositiveOn_source (torusExpIm (-y))
    (isSmoothUnitaryGauge_torusExpIm (-y)) (toCylinderFrame c) hC.contDiffOn
  have hFs : ContDiff ℝ ∞ (planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c)) := contDiffOn_univ.mp hGs
  obtain ⟨-, hhY, hTT, -⟩ := (Fact.out : TypeClassificationProperties)
  have hh3 : typeIsotropy y ^ 3 * centralInvolution ∈ actionKernel := ((hhY y).2.1 (hTT y hy).1).mpr hy
  obtain ⟨hsmU, hback⟩ := hU3 _ (typeIsotropy y) hFs (typeIsotropy_mem_unitary y) hh3 hPF
  have hcU : toCylinderFrameOfBranched (toBranchedFrame y c) = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c) := by
    rw [← hback]; exact toCylinderFrameOfBranched_congr fun u hu => heq u hu
  refine ⟨hsmU.congr fun u hu => heq u hu, hcU, fun cU hext => ?_⟩
  have hcU' : toCylinderFrameOfBranched cU = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c) := by
    rw [← hcU]; exact toCylinderFrameOfBranched_congr fun u hu => hext.2 u hu
  refine ⟨hcU', ?_, ?_⟩
  · rw [hcU']
    funext w
    obtain ⟨-, hGc', -⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ hChg.isSmoothPositiveOn_source (torusExpIm y) (isSmoothUnitaryGauge_torusExpIm y)
      (toCylinderFrame c) hC.contDiffOn
    have h1 := hGc' (torusExpIm (-y)) (isSmoothUnitaryGauge_torusExpIm (-y)) w (Set.mem_univ w)
    rw [← h1, torusExpIm_mul_neg, hG1 w (Set.mem_univ w)]
  · obtain ⟨-, -, -, -, hE⟩ := hU2 cU
    exact (hE (typeIsotropy y) (typeIsotropy_mem_unitary y)).2 hext.1.continuous (by rw [hcU']; exact hPF)

instance instFactTorusGaugeCylinderProperties [Fact CylinderCoverProperties] [Fact BranchedCylinderCoverProperties] [Fact TypeClassificationProperties]
    [Fact FrameChangeActionProperties] [Fact GaugeActionCoordFormulas] : Fact TorusGaugeCylinderProperties := ⟨torusGaugeCylinderProperties_holds⟩

end MonopoleEquations
