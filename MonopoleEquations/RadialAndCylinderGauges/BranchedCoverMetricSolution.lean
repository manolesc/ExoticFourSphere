import MonopoleEquations.RadialAndCylinderGauges.PerturbedEquationSymmetries
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverPerturbedEquations
open PlanarFieldEquations

theorem cylinderMetric_zero_isSmoothPositiveOn_univ [Fact BranchedCylinderCoverProperties] : (cylinderMetric 0).IsSmoothPositiveOn Set.univ := (Fact.out : BranchedCylinderCoverProperties).1.isSmoothPositiveOn_source

theorem perturbedEquations_branchedCoverMetric_eq_zero [Fact EquationsChartCompatibility] [Fact BranchedCylinderCoverProperties] [Fact GaugeActionCoordFormulas] [Fact FrameChangeActionProperties] {t₀ t' : ℝ} {e : ℂ → BoundedPolynomialMap}
    (he : ∀ z, (e z).IsEquivariant) (hsym : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1))
    {c' : ℂ → FieldSpace} (hc' : ContDiffOn ℝ ∞ c' puncturedPlane) (hsol : ∀ z ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') (warpedMetric 0) e c' z = 0)
    {y : Fin 4 → ℝ} (hg : IsSmoothUnitaryGauge Set.univ (torusExpIm (-y)))
    {G : ℂ → FieldSpace} (hG : ContDiffOn ℝ ∞ G puncturedPlane) (hGc : toCylinderFrameOfBranched G = planarGaugeAction (cylinderMetric 0) (torusExpIm (-y)) (toCylinderFrame c')) :
    ∀ u ∈ puncturedPlane, perturbedEquations (doubletCouplings t₀ t') branchedCoverMetric (polynomialToBranchedFrame e) G u = 0 := by
  intro u hu
  have hu0 : u ≠ 0 := hu
  have hw : expTwoThirds (3 / 2 * Complex.log u) = u := expTwoThirds_three_halves_mul_log hu0
  have hC1 := (Fact.out : EquationsChartCompatibility) t₀ t' e c' c' hc' hc' he
  have hC2 := (Fact.out : EquationsChartCompatibility) t₀ t' e G G hG hG he
  have h1 : perturbedEquations (doubletCouplings t₀ t') (cylinderMetric 0) (polynomialToCylinderFrame e) (toCylinderFrame c') (3 / 2 * Complex.log u) = 0 := by
    rw [(hC1.2.1 0 ⟨le_rfl, zero_le_one⟩ _).1, hsol _ (mem_puncturedPlane_of_ne_zero (Complex.exp_ne_zero _)), map_zero]
  have h2 := (hC2.2.2 hsym (3 / 2 * Complex.log u)).1
  obtain ⟨-, -, -, hz⟩ := (Fact.out : GaugeActionCoordFormulas) (cylinderMetric 0) Set.univ cylinderMetric_zero_isSmoothPositiveOn_univ (torusExpIm (-y)) hg (toCylinderFrame c')
    (contDiff_toCylinderFrame_of_contDiffOn hc').contDiffOn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hE, -⟩ := hz (3 / 2 * Complex.log u) (Set.mem_univ _)
  have h3 := hE (polynomialToCylinderFrame e) (doubletCouplings t₀ t') (hC1.1 _)
  rw [← hGc, h1, map_zero, h2, hw] at h3
  have hn := norm_equationSymmetryAction_of_mem_unitary (rotationLift_mem_unitary (2 / 3 * (3 / 2 * Complex.log u).im) (one_mem _))
    (perturbedEquations (doubletCouplings t₀ t') branchedCoverMetric (polynomialToBranchedFrame e) G u)
  rw [h3, norm_zero] at hn
  exact norm_eq_zero.mp hn.symm

theorem contDiff_derivAlongReal_and_derivAlongImag {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivAlongReal f) ∧ ContDiff ℝ ∞ (derivAlongImag f) := by
  have h := hf.fderiv_right (m := ∞) le_rfl
  exact ⟨h.clm_apply contDiff_const, h.clm_apply contDiff_const⟩

theorem contDiff_fieldEquations [Fact FieldEquationsCoordFormulas] {m : WarpedMetric} (hm : m.IsSmoothPositiveOn Set.univ) (t : GaugeFactor 2 2 → ℝ) {c : ℂ → FieldSpace}
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (fieldEquations t m c) := by
  have hF := fun z => (Fact.out : FieldEquationsCoordFormulas) m Set.univ hm t c z (Set.mem_univ z)
    (hc.differentiable (by simp) z)
  have hσ : ContDiff ℝ ∞ m.logConformalFactor := contDiffOn_univ.mp hm.contDiffOn_logConformalFactor
  have hP : ContDiff ℝ ∞ m.firstFiberWarp := contDiffOn_univ.mp hm.contDiffOn_firstFiberWarp
  have hQ : ContDiff ℝ ∞ m.secondFiberWarp := contDiffOn_univ.mp hm.contDiffOn_secondFiberWarp
  have hpos := fun z => hm.fiberWarps_pos z (Set.mem_univ z)
  have hlP : ContDiff ℝ ∞ (logFirstFiberWarp m) := hP.log (fun z => (hpos z).1.ne')
  have hlQ : ContDiff ℝ ∞ (logSecondFiberWarp m) := hQ.log (fun z => (hpos z).2.ne')
  have hlL : ContDiff ℝ ∞ (logConformalWarpProduct m) :=
    hσ.add ((hP.mul hQ).log (fun z => (mul_pos (hpos z).1 (hpos z).2).ne'))
  have hph : ContDiff ℝ ∞ (spinorField c) := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hc
  have hfst : ∀ i, ContDiff ℝ ∞ (fun z => (c z).fst i) := fun i =>
    (contDiff_piLp (p := 2)).1 ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hc) i
  have ha1 : ContDiff ℝ ∞ (firstFiberPotential c) := hfst 1
  have ha3 : ContDiff ℝ ∞ (secondFiberPotential c) := hfst 3
  have hAt : ContDiff ℝ ∞ (potentialRe m c) := hσ.exp.smul (hfst 0)
  have hAh : ContDiff ℝ ∞ (potentialIm m c) := hσ.exp.smul (hfst 2)
  obtain ⟨hdph, hhph⟩ := contDiff_derivAlongReal_and_derivAlongImag hph
  obtain ⟨hda1, hha1⟩ := contDiff_derivAlongReal_and_derivAlongImag ha1
  obtain ⟨hda3, hha3⟩ := contDiff_derivAlongReal_and_derivAlongImag ha3
  obtain ⟨hdAt, hhAt⟩ := contDiff_derivAlongReal_and_derivAlongImag hAt
  obtain ⟨hdAh, hhAh⟩ := contDiff_derivAlongReal_and_derivAlongImag hAh
  obtain ⟨hdlP, hhlP⟩ := contDiff_derivAlongReal_and_derivAlongImag hlP
  obtain ⟨hdlQ, hhlQ⟩ := contDiff_derivAlongReal_and_derivAlongImag hlQ
  obtain ⟨hdlL, hhlL⟩ := contDiff_derivAlongReal_and_derivAlongImag hlL
  have hinv : ∀ (k : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : X) (z : ℂ),
      Real.exp (k * m.logConformalFactor z) • a = b → a = Real.exp (-(k * m.logConformalFactor z)) • b := by
    intro k X _ _ a b z h
    rw [← h, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hsnd : ContDiff ℝ ∞ (fun z => (fieldEquations t m c z).snd) := by
    have e : (fun z => (fieldEquations t m c z).snd) = fun z => Real.exp (-(1 * m.logConformalFactor z)) • scaledChiralOperator m c (spinorField c) z := by
      funext z; exact hinv 1 _ _ _ z (by rw [one_mul]; exact (hF z).1)
    rw [e]
    simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm]
    fun_prop
  have hf0 : ContDiff ℝ ∞ (fun z => (fieldEquations t m c z).fst 0) := by
    have e : (fun z => (fieldEquations t m c z).fst 0) = fun z => Real.exp (-(1 * m.logConformalFactor z)) •
        (curvatureReFirstFiber m c z + curvatureImSecondFiber m c z - Real.exp (m.logConformalFactor z) • scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 0) := by
      funext z; exact hinv 1 _ _ _ z (by rw [one_mul]; exact (hF z).2.1)
    rw [e]
    simp only [curvatureReFirstFiber, curvatureImSecondFiber, adjointCovDerivRe, adjointCovDerivIm, scaledPolarizedMomentMap]
    fun_prop
  have hf1 : ContDiff ℝ ∞ (fun z => (fieldEquations t m c z).fst 1) := by
    have e : (fun z => (fieldEquations t m c z).fst 1) = fun z => Real.exp (-(2 * m.logConformalFactor z)) •
        (curvatureReIm m c z + Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) - scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 1)) := by
      funext z; exact hinv 2 _ _ _ z (hF z).2.2.1
    rw [e]
    simp only [curvatureReIm, scaledPolarizedMomentMap]
    fun_prop
  have hf2 : ContDiff ℝ ∞ (fun z => (fieldEquations t m c z).fst 2) := by
    have e : (fun z => (fieldEquations t m c z).fst 2) = fun z => Real.exp (-(1 * m.logConformalFactor z)) •
        (curvatureReSecondFiber m c z - curvatureImFirstFiber m c z - Real.exp (m.logConformalFactor z) • scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 2) := by
      funext z; exact hinv 1 _ _ _ z (by rw [one_mul]; exact (hF z).2.2.2.1)
    rw [e]
    simp only [curvatureReSecondFiber, curvatureImFirstFiber, adjointCovDerivRe, adjointCovDerivIm, scaledPolarizedMomentMap]
    fun_prop
  have hfst' : ContDiff ℝ ∞ (fun z => (fieldEquations t m c z).fst) := by
    refine (contDiff_piLp (p := 2)).2 fun a => ?_
    fin_cases a
    · exact hf0
    · exact hf1
    · exact hf2
  have e : fieldEquations t m c = fun z =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (SelfDualTensor GaugeAlgebra) MatterSpace).symm ((fieldEquations t m c z).fst, (fieldEquations t m c z).snd) := rfl
  rw [e]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (SelfDualTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp (hfst'.prodMk hsnd)

theorem toBranchedFrame_snd (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (u : ℂ) :
    (toBranchedFrame y c u).snd = bifundamentalDoubletFirstRep.positiveAction (branchedFrameChange y u) (c (threeHalvesPow u)).snd := by
  simp [toBranchedFrame, toBranchedFrameVariation, fieldSymmetryAction_snd]

theorem norm_toBranchedFrame_snd [Fact FrameChangeActionProperties] (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (u : ℂ) :
    ‖(toBranchedFrame y c u).snd‖ = ‖(c (threeHalvesPow u)).snd‖ := by
  rw [toBranchedFrame_snd]
  exact norm_positiveAction_of_mem_unitary (rotationLift_mem_unitary _ (torusExp_mem_unitary _ _)) _

end BranchedCoverPerturbedEquations
end MonopoleEquations
