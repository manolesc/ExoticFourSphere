import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace ParallelSpinorGauge
open PlanarFieldEquations

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

section
variable (a b c d : ℝ)
@[simp] theorem quaternionMk_re : (quaternionMk a b c d).re = a := rfl
@[simp] theorem quaternionMk_imI : (quaternionMk a b c d).imI = b := rfl
@[simp] theorem quaternionMk_imJ : (quaternionMk a b c d).imJ = c := rfl
@[simp] theorem quaternionMk_imK : (quaternionMk a b c d).imK = d := rfl
end

theorem quaternionExpJ_eq_cos_add_sin (θ : ℝ) : quaternionExpJ θ = Real.cos θ • (1 : ℍ) + Real.sin θ • imaginaryUnits 1 := by
  ext <;> simp [quaternionExpJ, imaginaryUnits]

theorem quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ]

theorem quaternionExpJ_mul_quaternionExpJ (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp [quaternionExpJ, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Real.cos_add, Real.sin_add] <;> ring

theorem quaternionMul_quaternionExpJ (θ : ℝ) (v : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) v = Real.cos θ • v + Real.sin θ • imaginaryUnitAction 1 v := by
  rw [quaternionExpJ_eq_cos_add_sin, map_add, map_smul, map_smul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
  simp [imaginaryUnitAction]

theorem imaginaryUnitAction_imaginaryUnitAction (v : MatterSpace) : imaginaryUnitAction 1 (imaginaryUnitAction 1 v) = -v := by
  simp only [imaginaryUnitAction]
  rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, imaginaryUnits_mul_self, map_neg, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
  simp

theorem gaugeAction_quaternionMul (ξ : GaugeAlgebra) (a : ℍ) (v : MatterSpace) : infinitesimalRepresentation ξ (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (infinitesimalRepresentation ξ v) :=
  QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary ξ a v

theorem groupAction_quaternionMul (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a)
  simpa using this

theorem quaternionMul_quaternionExpJ_cancel (θ : ℝ) {v v' : MatterSpace} (h : bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) v = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) v') : v = v' := by
  have k : ∀ u : MatterSpace, bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ θ) u) = u := fun u => by
    rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, quaternionExpJ_mul_quaternionExpJ, neg_add_cancel, quaternionExpJ_zero, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl
  rw [← k v, h, k]

theorem doubletCouplings_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (i : GaugeFactor 2 2) : 0 ≤ doubletCouplings t₀ t' i := by
  rcases i with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem couplingWeightedNormSq_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (η : SelfDualTensor GaugeAlgebra) : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') η :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (doubletCouplings_nonneg h0 h1 _)

theorem spinorCovariantDeriv_eq_zero_of_defectDensity_eq_zero {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (m : WarpedMetric) (d : ℂ → FieldSpace) (z : ℂ)
    (h : planarDefectDensity t₀ t' m d z = 0) : spinorCovariantDeriv m d (spinorField d) z = 0 := by
  haveI : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
  have hq := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (d z).snd).2 h0 h1.le
  have hn := couplingWeightedNormSq_nonneg h0 h1 (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential d) (complexEmbedding z))
  have hs : 0 ≤ (‖(d z).snd‖ ^ 2 + 3 / 4 * m.scalarCurvature z) ^ 2 / 3 := by positivity
  have e : spinorCovariantDeriv m d (spinorField d) z = covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential d)) (liftedSpinor d) (complexEmbedding z) := rfl
  have h2 : ‖spinorCovariantDeriv m d (spinorField d) z‖ ^ 2 = 0 := by
    unfold planarDefectDensity at h
    rw [e]
    nlinarith [sq_nonneg ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential d)) (liftedSpinor d) (complexEmbedding z)‖]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem warpedMetric_one_eq_hyperbolicPlaneProductMetric [Fact InterpolatedMetricFamilyProperties] : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1

theorem cylinderMetric_one_isSmoothPositiveOn_univ [Fact CylinderChartProperties] : (cylinderMetric 1).IsSmoothPositiveOn Set.univ :=
  ((Fact.out : CylinderChartProperties).1 1 ⟨zero_le_one, le_rfl⟩).1.isSmoothPositiveOn_source

theorem cylinderMetric_one_logConformalFactor [Fact InterpolatedMetricFamilyProperties] : (cylinderMetric 1).logConformalFactor = fun w => w.re := by
  funext w
  simp [cylinderMetric, warpedMetric_one_eq_hyperbolicPlaneProductMetric, hyperbolicPlaneProductMetric]

theorem derivAlong_logConformalFactor_cylinderMetric_one [Fact InterpolatedMetricFamilyProperties] (w : ℂ) : derivAlongReal (cylinderMetric 1).logConformalFactor w = 1 ∧ derivAlongImag (cylinderMetric 1).logConformalFactor w = 0 := by
  have e : (cylinderMetric 1).logConformalFactor = Complex.reCLM := by rw [cylinderMetric_one_logConformalFactor]; funext z; simp
  rw [e]
  simp [derivAlongReal, derivAlongImag, ContinuousLinearMap.fderiv]

theorem contDiff_fst_apply {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) (i : Fin 4) : ContDiff ℝ ∞ (fun z => (d z).fst i) :=
  (contDiff_piLp (p := 2)).1 ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hd) i

theorem contDiff_spinorField {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (spinorField d) :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp hd

theorem contDiff_potentialRe_and_potentialIm [Fact InterpolatedMetricFamilyProperties] {d : ℂ → FieldSpace} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (potentialRe (cylinderMetric 1) d) ∧ ContDiff ℝ ∞ (potentialIm (cylinderMetric 1) d) := by
  haveI : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul
  have e1 : potentialRe (cylinderMetric 1) d = fun z => Real.exp (Complex.reCLM z) • (d z).fst 0 := by
    funext z; simp [potentialRe, cylinderMetric_one_logConformalFactor]
  have e2 : potentialIm (cylinderMetric 1) d = fun z => Real.exp (Complex.reCLM z) • (d z).fst 2 := by
    funext z; simp [potentialIm, cylinderMetric_one_logConformalFactor]
  rw [e1, e2]
  exact ⟨(Real.contDiff_exp.comp Complex.reCLM.contDiff).smul (contDiff_fst_apply hd 0),
    (Real.contDiff_exp.comp Complex.reCLM.contDiff).smul (contDiff_fst_apply hd 2)⟩

end ParallelSpinorGauge
end MonopoleEquations
