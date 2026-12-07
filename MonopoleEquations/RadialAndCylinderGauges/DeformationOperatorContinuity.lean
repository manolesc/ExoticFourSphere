import MonopoleEquations.RadialAndCylinderGauges.DeformationWeightedInnerEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace DeformationCoercivity
open PlanarFieldEquations

theorem differentiableAt_of_contDiff {c : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c) (z : ℂ) : DifferentiableAt ℝ c z :=
  (hc.differentiable (by simp)) z

theorem continuous_deformationFirstOrderPart [Fact LinearizationCoordFormulas] (hm : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ) {c v : ℂ → FieldSpace} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) : Continuous (fun z => deformationFirstOrderPart hyperbolicPlaneProductMetric c v z) := by
  have F := fun z => (Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hm (fun _ => 1) c v z (Set.mem_univ z) (differentiableAt_of_contDiff hc z) (differentiableAt_of_contDiff hv z)
  have k1 := (contDiff_potentialRe hc).continuous
  have k2 := (contDiff_potentialIm hc).continuous
  have k3 := (contDiff_firstFiberPotential hc).continuous
  have k4 := (contDiff_secondFiberPotential hc).continuous
  have k5 := (contDiff_potentialRe hv).continuous
  have k6 := (contDiff_potentialIm hv).continuous
  have k7 := (contDiff_firstFiberPotential hv).continuous
  have k8 := (contDiff_secondFiberPotential hv).continuous
  have k9 := (contDiff_spinorField hv).continuous
  have d1 := continuous_derivAlongReal (contDiff_potentialRe hv)
  have d2 := continuous_derivAlongImag (contDiff_potentialRe hv)
  have d3 := continuous_derivAlongReal (contDiff_potentialIm hv)
  have d4 := continuous_derivAlongImag (contDiff_potentialIm hv)
  have d5 := continuous_derivAlongReal (contDiff_firstFiberPotential hv)
  have d6 := continuous_derivAlongImag (contDiff_firstFiberPotential hv)
  have d7 := continuous_derivAlongReal (contDiff_secondFiberPotential hv)
  have d8 := continuous_derivAlongImag (contDiff_secondFiberPotential hv)
  have d9 := continuous_derivAlongReal (contDiff_spinorField hv)
  have d10 := continuous_derivAlongImag (contDiff_spinorField hv)
  have l1 := continuous_derivAlongReal contDiff_logFirstFiberWarp
  have l2 := continuous_derivAlongImag contDiff_logFirstFiberWarp
  have l3 := continuous_derivAlongReal contDiff_logSecondFiberWarp
  have l4 := continuous_derivAlongImag contDiff_logSecondFiberWarp
  have l5 := continuous_derivAlongReal contDiff_logConformalWarpProduct
  have l6 := continuous_derivAlongImag contDiff_logConformalWarpProduct
  have kσ : Continuous hyperbolicPlaneProductMetric.logConformalFactor := continuous_const
  have h0 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.fst := by
    refine Continuous.congr (f := fun z => -(adjointCovDerivRe hyperbolicPlaneProductMetric c (potentialRe hyperbolicPlaneProductMetric v) z + adjointCovDerivIm hyperbolicPlaneProductMetric c (potentialIm hyperbolicPlaneProductMetric v) z +
      (derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z + derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z) • potentialRe hyperbolicPlaneProductMetric v z + (derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z + derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z) • potentialIm hyperbolicPlaneProductMetric v z) -
      (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (firstFiberPotential v z) + InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (secondFiberPotential v z))) ?_ fun z => ?_
    · simp only [adjointCovDerivRe, adjointCovDerivIm]; fun_prop
    · have := (F z).2.2.1; simp only [exp_two_mul_logConformalFactor_eq_one, one_smul] at this; exact this.symm
  have h11 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.snd 1 := by
    refine Continuous.congr (f := fun z => adjointCovDerivRe hyperbolicPlaneProductMetric c (potentialIm hyperbolicPlaneProductMetric v) z - adjointCovDerivIm hyperbolicPlaneProductMetric c (potentialRe hyperbolicPlaneProductMetric v) z +
      (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential v z) - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (secondFiberPotential v z))) ?_ fun z => ?_
    · simp only [adjointCovDerivRe, adjointCovDerivIm]; fun_prop
    · have := (F z).2.2.2.1; simp only [exp_two_mul_logConformalFactor_eq_one, one_smul] at this; exact this.symm
  have h10 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.snd 0 := by
    refine Continuous.congr (f := fun z => adjointCovDerivRe hyperbolicPlaneProductMetric c (firstFiberPotential v) z + derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z • firstFiberPotential v z + adjointCovDerivIm hyperbolicPlaneProductMetric c (secondFiberPotential v) z +
      derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z • secondFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialRe hyperbolicPlaneProductMetric v z) - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialIm hyperbolicPlaneProductMetric v z)) ?_ fun z => ?_
    · simp only [adjointCovDerivRe, adjointCovDerivIm]; fun_prop
    · have := (F z).2.2.2.2.1; simp only [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at this; exact this.symm
  have h12 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.snd 2 := by
    refine Continuous.congr (f := fun z => adjointCovDerivRe hyperbolicPlaneProductMetric c (secondFiberPotential v) z + derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z • secondFiberPotential v z - adjointCovDerivIm hyperbolicPlaneProductMetric c (firstFiberPotential v) z -
      derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z • firstFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialRe hyperbolicPlaneProductMetric v z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialIm hyperbolicPlaneProductMetric v z)) ?_ fun z => ?_
    · simp only [adjointCovDerivRe, adjointCovDerivIm]; fun_prop
    · have := (F z).2.2.2.2.2.1; simp only [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at this; exact this.symm
  have h2 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).snd := by
    refine Continuous.congr (f := fun z => scaledChiralOperator hyperbolicPlaneProductMetric c (spinorField v) z) ?_ fun z => ?_
    · simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm]; fun_prop
    · have := (F z).2.2.2.2.2.2.1; simp only [exp_logConformalFactor_hyperbolicPlaneProductMetric, one_smul] at this; exact this.symm
  have h1 : Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.snd := by
    have : ∀ a, Continuous fun z => (deformationFirstOrderPart hyperbolicPlaneProductMetric c v z).fst.snd a := by
      intro a; fin_cases a
      exacts [h10, h11, h12]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi this)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    (((WithLp.prod_continuous_toLp 2 _ _).comp (h0.prodMk h1)).prodMk h2)

theorem continuous_deformationMassPart (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) {v : ℂ → FieldSpace} (hv : Continuous v) :
    Continuous fun z => deformationMassPart t Φ (v z) := by
  have hs : Continuous fun z => (v z).snd := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.comp hv
  have hf : ∀ i, Continuous fun z => (v z).fst i := fun i => ((piLpProj GaugeAlgebra i).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).continuous.comp hv
  have m0 : Continuous fun z => bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (v z).snd :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun α => continuous_const.inner hs)
  have m2 : Continuous fun z => bifundamentalDoubletFirstRep.scaledMomentMap t Φ (v z).snd :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (InfinitesimalGaugeAlgebra.couplingScale t).continuous.comp
      ((bifundamentalDoubletFirstRep.polarizedMomentMap a Φ).continuous.comp hs))
  have g : Continuous fun z => ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation ((v z).fst i) Φ) :=
    continuous_finsetSum _ fun i _ => (bifundamentalDoubletFirstRep.symbol i).continuous.comp ((infinitesimalRepresentation.continuous.comp (hf i)).clm_apply continuous_const)
  have a1 : Continuous fun z => (-(2 : ℝ)) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ (v z).snd) := by
    fun_prop
  have a2 : Continuous fun z => (-(2 : ℝ)) • bifundamentalDoubletFirstRep.scaledMomentMap t Φ (v z).snd := by fun_prop
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (((WithLp.prod_continuous_toLp 2 _ _).comp
    (a1.prodMk a2)).prodMk g)

end DeformationCoercivity
end MonopoleEquations
