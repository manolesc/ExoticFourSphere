import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FieldEquationExpansion
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {U : Set RealFourSpace}
theorem contDiffOn_toLp_prod {f : RealFourSpace → W} {g : RealFourSpace → W'} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => (WithLp.toLp 2 (f x, g x) : WithLp 2 (W × W'))) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.contDiff.comp_contDiffOn (hf.prodMk hg)
end

variable {e : Frame} {U : Set RealFourSpace} {A : GaugePotential 2 2} {Φ : RealFourSpace → MatterSpace}

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  have hAi : ∀ i, ContDiffOn ℝ ∞ (fun y => A y i) U := fun i => contDiffOn_piLp_iff.1 hA i
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (hAi j) i).sub (he.contDiffOn_directionalDeriv (hAi i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hAi i)).clm_apply (hAi j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (hAi k))

theorem contDiffOn_scaledMomentMap (t : GaugeFactor 2 2 → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun x => bifundamentalDoubletFirstRep.scaledMomentMap t (Φ x) (Φ x)) U := by
  unfold QuaternionicRepresentation.scaledMomentMap
  exact contDiffOn_toLp fun a => (InfinitesimalGaugeAlgebra.couplingScale t).contDiff.comp_contDiffOn
    (((bifundamentalDoubletFirstRep.polarizedMomentMap a).contDiff.comp_contDiffOn hΦ).clm_apply hΦ)

theorem contDiffOn_positiveSpinorConnection (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) U := by
  have hAi : ∀ i, ContDiffOn ℝ ∞ (fun y => A y i) U := fun i => contDiffOn_piLp_iff.1 hA i
  unfold QuaternionicRepresentation.positiveSpinorConnection
  exact contDiffOn_pi.2 fun i => (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm i)).add
    (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn (hAi i))

theorem contDiffOn_chiralOperator (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.chiralOperator e A Φ) U :=
  contDiffOn_firstOrderOperator_of_frame he (contDiffOn_positiveSpinorConnection he hA) hΦ bifundamentalDoubletFirstRep.symbol

@[fun_prop] theorem contDiff_ofLp_apply {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → MatterSpace}
    (hf : ContDiff ℝ ∞ f) (j : BifundamentalIndex ⊕ Fin 2) : ContDiff ℝ ∞ (fun x => (f x).ofLp j) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : BifundamentalIndex ⊕ Fin 2 => ℍ) j : MatterSpace →L[ℝ] ℍ).contDiff.comp hf

@[fun_prop] theorem contDiff_inner_quaternion {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℍ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fun x => ⟪f x, g x⟫) :=
  hf.inner ℝ hg

theorem contDiff_doubletFirstDefect : ContDiff ℝ ∞ (doubletFirstDefect 1 3) := by
  unfold doubletFirstDefect doubletFirstSumOfSquares vectorEntriesSqSum normSqSum bifundamentalRowNormSq bifundamentalRowInner bifundamentalCrossInner bifundamentalRightMomentCircle bifundamentalMomentCircle doubletMomentCircle
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

theorem contDiffOn_fieldEquations {c : RealFourSpace → FieldSpace} (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (periodicFieldEquations e c) U := by
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hΦ : ContDiffOn ℝ ∞ (spinorPart c) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  unfold periodicFieldEquations QuaternionicRepresentation.curvatureResidual selfDualFieldStrength
  exact contDiffOn_toLp_prod (((selfDualComponents GaugeAlgebra).contDiff.comp_contDiffOn (contDiffOn_fieldStrength he hA)).sub (contDiffOn_scaledMomentMap firstRepCouplings hΦ))
    (contDiffOn_chiralOperator he hA hΦ)

theorem contDiffOn_defectDensity {c : RealFourSpace → FieldSpace} (he : e.IsSmoothOn U) (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (frameDefectDensity e c) U := by
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hΦ : ContDiffOn ℝ ∞ (spinorPart c) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  unfold frameDefectDensity antiSelfDualFieldStrength
  have h1 := (contDiff_norm_sq ℝ).comp_contDiffOn (contDiffOn_covariantDeriv he (contDiffOn_positiveSpinorConnection he hA) hΦ)
  have h2 := (contDiff_norm_sq ℝ).comp_contDiffOn ((antiSelfDualComponents GaugeAlgebra).contDiff.comp_contDiffOn (contDiffOn_fieldStrength he hA))
  have h3 := contDiff_doubletFirstDefect.comp_contDiffOn hΦ
  have h4 := (((contDiff_norm_sq ℝ).comp_contDiffOn hΦ).sub (contDiffOn_const (c := (3 : ℝ)))).pow 2
  exact ((h1.add h2).add h3).add h4

end FieldEquationExpansion
end MonopoleEquations
