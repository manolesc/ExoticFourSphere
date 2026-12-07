import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.GaugeRepresentations.CoupledMomentMapBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DefectDensityLowerBound

lemma bifundamentalDoubletFirstRep_bracketIdentities [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : bifundamentalDoubletFirstRep.BracketIdentities :=
  (Fact.out : RepresentationBracketIdentities) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

lemma star_imaginaryUnits (k : Fin 3) : star (imaginaryUnits k) = -imaginaryUnits k := by
  fin_cases k <;> ext <;> simp [imaginaryUnits]

lemma inner_imaginaryUnitAction_eq_neg [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (k : Fin 3) (v w : MatterSpace) : ⟪imaginaryUnitAction k v, w⟫ = -⟪v, imaginaryUnitAction k w⟫ := by
  have h := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary).inner_quaternionMul_left (imaginaryUnits k) v w
  rw [star_imaginaryUnits, map_neg] at h
  simpa [imaginaryUnitAction] using h

lemma imaginaryUnitAction_gaugeAction_comm [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (k : Fin 3) (ξ : GaugeAlgebra) (v : MatterSpace) :
    imaginaryUnitAction k (infinitesimalRepresentation ξ v) = infinitesimalRepresentation ξ (imaginaryUnitAction k v) := by
  have h := congrArg (fun f : MatterSpace →L[ℝ] MatterSpace => f v) ((bifundamentalDoubletFirstRep_bracketIdentities).infinitesimalAction_commute_quaternionMul ξ (imaginaryUnits k))
  simpa [imaginaryUnitAction] using h.symm

lemma gaugeAction_gaugeAction_eq_add_bracket [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (a η : GaugeAlgebra) (v : MatterSpace) :
    infinitesimalRepresentation a (infinitesimalRepresentation η v) = infinitesimalRepresentation η (infinitesimalRepresentation a v) + infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket a η) v := by
  have h := congrArg (fun f : MatterSpace →L[ℝ] MatterSpace => f v) ((bifundamentalDoubletFirstRep_bracketIdentities).infinitesimalAction_bracket a η)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at h
  rw [h]; abel

lemma inner_gaugeAction_add_imaginaryUnitAction_eq_zero [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (a : GaugeAlgebra) (r r' : ℝ) (ψ : MatterSpace)
    (hL : infinitesimalRepresentation a basePointSpinor + r • imaginaryUnitAction 0 basePointSpinor + r' • imaginaryUnitAction 2 basePointSpinor = 0) (hψ : ∀ ξ, ⟪ψ, infinitesimalRepresentation ξ basePointSpinor⟫ = 0) (η : GaugeAlgebra) :
    ⟪infinitesimalRepresentation a ψ + r • imaginaryUnitAction 0 ψ + r' • imaginaryUnitAction 2 ψ, infinitesimalRepresentation η basePointSpinor⟫ = 0 := by
  have e : infinitesimalRepresentation a (infinitesimalRepresentation η basePointSpinor) + r • imaginaryUnitAction 0 (infinitesimalRepresentation η basePointSpinor) + r' • imaginaryUnitAction 2 (infinitesimalRepresentation η basePointSpinor) = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket a η) basePointSpinor := by
    rw [gaugeAction_gaugeAction_eq_add_bracket, imaginaryUnitAction_gaugeAction_comm, imaginaryUnitAction_gaugeAction_comm]
    have h := congrArg (infinitesimalRepresentation η) hL
    simp only [map_add, map_smul, map_zero] at h
    calc infinitesimalRepresentation η (infinitesimalRepresentation a basePointSpinor) + infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket a η) basePointSpinor + r • infinitesimalRepresentation η (imaginaryUnitAction 0 basePointSpinor) + r' • infinitesimalRepresentation η (imaginaryUnitAction 2 basePointSpinor)
        = (infinitesimalRepresentation η (infinitesimalRepresentation a basePointSpinor) + r • infinitesimalRepresentation η (imaginaryUnitAction 0 basePointSpinor) + r' • infinitesimalRepresentation η (imaginaryUnitAction 2 basePointSpinor)) + infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket a η) basePointSpinor := by abel
      _ = infinitesimalRepresentation (InfinitesimalGaugeAlgebra.bracket a η) basePointSpinor := by rw [h, zero_add]
  have key : ⟪infinitesimalRepresentation a ψ + r • imaginaryUnitAction 0 ψ + r' • imaginaryUnitAction 2 ψ, infinitesimalRepresentation η basePointSpinor⟫ =
      -⟪ψ, infinitesimalRepresentation a (infinitesimalRepresentation η basePointSpinor) + r • imaginaryUnitAction 0 (infinitesimalRepresentation η basePointSpinor) + r' • imaginaryUnitAction 2 (infinitesimalRepresentation η basePointSpinor)⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      (bifundamentalDoubletFirstRep_bracketIdentities).inner_infinitesimalAction_eq_neg, inner_imaginaryUnitAction_eq_neg]
    ring
  rw [key, e, hψ, neg_zero]

lemma inner_fderiv_gaugeAction_basePointSpinor_eq_zero {U : Set ℂ} (hU : IsOpen U) {f : ℂ → MatterSpace} {z : ℂ} (hz : z ∈ U)
    (hf : DifferentiableAt ℝ f z) (h : ∀ x ∈ U, ∀ ξ, ⟪f x - basePointSpinor, infinitesimalRepresentation ξ basePointSpinor⟫ = 0) (u : ℂ) (ξ : GaugeAlgebra) :
    ⟪fderiv ℝ f z u, infinitesimalRepresentation ξ basePointSpinor⟫ = 0 := by
  set w := infinitesimalRepresentation ξ basePointSpinor
  have h1 : HasFDerivAt (fun x => ⟪w, f x⟫) ((innerSL ℝ w).comp (fderiv ℝ f z)) z :=
    (innerSL ℝ w).hasFDerivAt.comp z hf.hasFDerivAt
  have heq : (fun x => ⟪w, f x⟫) =ᶠ[𝓝 z] fun _ => ⟪w, basePointSpinor⟫ := by
    filter_upwards [hU.mem_nhds hz] with x hx
    have := h x hx ξ
    rw [inner_sub_left] at this
    rw [real_inner_comm]; linarith [real_inner_comm w basePointSpinor]
  have h2 : HasFDerivAt (fun x => ⟪w, f x⟫) (0 : ℂ →L[ℝ] ℝ) z :=
    (hasFDerivAt_const _ z).congr_of_eventuallyEq heq
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.zero_apply] at this
  rw [real_inner_comm]; exact this

lemma differentiableAt_spinorField {u : ℂ → FieldSpace} {w : ℂ} (hd : DifferentiableAt ℝ u w) : DifferentiableAt ℝ (spinorField u) w :=
  ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt).comp w hd

lemma doubletCouplings_pos {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (f : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' f := by
  rcases f with f | f <;> fin_cases f <;> simp [doubletCouplings] <;> linarith

lemma couplingWeightedNormSq_doubletCouplings_nonneg {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (η : SelfDualTensor GaugeAlgebra) : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') η :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun α _ =>
    div_nonneg (sq_nonneg _) (doubletCouplings_pos h0 h1 α.factor).le

lemma two_mul_norm_spinorCovariantDeriv_sq_le_defectDensity {t₀ t' : ℝ} (h0 : 1 ≤ t₀) (h1 : 2 < t') (c : ℂ → FieldSpace) (z : ℂ) :
    2 * ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ ^ 2 ≤ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z := by
  have e : covariantDeriv hyperbolicPlaneProductMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z) = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z := rfl
  unfold planarDefectDensity
  rw [e]
  have := couplingWeightedNormSq_doubletCouplings_nonneg h0 h1 (antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z))
  have := DoubletCouplingMomentMapNorm.doubletFirstDefect_nonneg h0 h1.le (c z).snd
  have : 0 ≤ (‖(c z).snd‖ ^ 2 + 3 / 4 * hyperbolicPlaneProductMetric.scalarCurvature z) ^ 2 / 3 := by positivity
  linarith

lemma eq_deviation_add_gaugeAction_sub [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (a b : GaugeAlgebra) (Φ n : MatterSpace) (e p q : ℝ)
    (hn : n = infinitesimalRepresentation a Φ + e • (p • imaginaryUnitAction 0 Φ + q • imaginaryUnitAction 2 Φ)) (hs : 0 = infinitesimalRepresentation b basePointSpinor + e • (p • imaginaryUnitAction 0 basePointSpinor + q • imaginaryUnitAction 2 basePointSpinor)) :
    n = (infinitesimalRepresentation b (Φ - basePointSpinor) + (e * p) • imaginaryUnitAction 0 (Φ - basePointSpinor) + (e * q) • imaginaryUnitAction 2 (Φ - basePointSpinor)) + infinitesimalRepresentation (a - b) Φ := by
  have hs' : infinitesimalRepresentation b basePointSpinor = -(e • (p • imaginaryUnitAction 0 basePointSpinor + q • imaginaryUnitAction 2 basePointSpinor)) := eq_neg_of_add_eq_zero_left hs.symm
  rw [hn]
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  rw [hs']
  module

lemma gaugeAction_add_smul_imaginaryUnitAction_eq_zero (b : GaugeAlgebra) (e p q : ℝ) (hs : 0 = infinitesimalRepresentation b basePointSpinor + e • (p • imaginaryUnitAction 0 basePointSpinor + q • imaginaryUnitAction 2 basePointSpinor)) :
    infinitesimalRepresentation b basePointSpinor + (e * p) • imaginaryUnitAction 0 basePointSpinor + (e * q) • imaginaryUnitAction 2 basePointSpinor = 0 := by
  rw [hs]; module

lemma sq_mul_add_sq_le_sq_of_mul_add_le {κ x d n : ℝ} (hκ : 0 < κ) (hx : 0 ≤ x) (hd : 0 ≤ d) (h : κ * (x + d) ≤ n) :
    κ ^ 2 * (x ^ 2 + d ^ 2) ≤ n ^ 2 := by
  have h1 : 0 ≤ κ * (x + d) := by positivity
  have h2 := pow_le_pow_left₀ h1 h 2
  have h3 : 0 ≤ κ ^ 2 * (x * d) := by positivity
  nlinarith
end DefectDensityLowerBound
open DefectDensityLowerBound

theorem deviationLeDefectDensityInSlice_holds [Fact DefectZeroSetEstimates] [Fact FieldEquationsCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact RepresentationBracketIdentities]
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : DeviationLeDefectDensityInSlice := by
  intro t₀ t' h0 h1
  obtain ⟨κ, hκ, δ, hδ, hN⟩ := ((Fact.out : DefectZeroSetEstimates) t₀ t' h0 h1).2.2
  refine ⟨δ, hδ, 1 / κ ^ 2, fun U c hU hc hS z hz => ?_⟩
  have hH : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  have hcz : DifferentiableAt ℝ c z := (hc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hph := differentiableAt_spinorField hcz
  have hsd : DifferentiableAt ℝ hyperbolicProductSeed z := ((Fact.out : SeedReferenceProperties).1.differentiable (by simp)) z
  have hphs := differentiableAt_spinorField hsd
  obtain ⟨-, -, -, -, -, -, -, H8⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH 1 c z trivial hcz
  obtain ⟨-, N0, N2, N1, N3⟩ := H8 (spinorField c) hph
  obtain ⟨-, -, -, -, -, -, -, S8⟩ := (Fact.out : FieldEquationsCoordFormulas) hyperbolicPlaneProductMetric Set.univ hH 1 hyperbolicProductSeed z trivial hsd
  obtain ⟨-, -, -, S1, S3⟩ := S8 (spinorField hyperbolicProductSeed) hphs
  obtain ⟨-, -, hns, -⟩ := (Fact.out : SeedReferenceProperties).2.2.2.2.1 t₀ t' z
  have hps : spinorField hyperbolicProductSeed z = basePointSpinor := rfl
  have hσ : hyperbolicPlaneProductMetric.logConformalFactor z = 0 := rfl
  have hdσ : derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor z = 0 ∧ derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor z = 0 := by simp [derivAlongReal, derivAlongImag, hyperbolicPlaneProductMetric]
  rw [hns, hps, PiLp.zero_apply] at S1 S3
  have hsl := hS z hz
  have hψ : ∀ ξ, ⟪spinorField c z - basePointSpinor, infinitesimalRepresentation ξ basePointSpinor⟫ = 0 := hsl.2
  have horth : ∀ x ∈ U, ∀ ξ, ⟪spinorField c x - basePointSpinor, infinitesimalRepresentation ξ basePointSpinor⟫ = 0 := fun x hx => (hS x hx).2
  have E0 : spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 0 = derivAlongReal (spinorField c) z + infinitesimalRepresentation ((c z).fst 0) (spinorField c z) := by
    simpa [hσ, hdσ.2, matterCovDerivRe, potentialRe] using N0
  have E2 : spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z 2 = derivAlongImag (spinorField c) z + infinitesimalRepresentation ((c z).fst 2) (spinorField c z) := by
    simpa [hσ, hdσ.1, matterCovDerivIm, potentialIm] using N2
  rw [sub_eq_add_neg, ← neg_smul] at N1 S1
  have E1 := eq_deviation_add_gaugeAction_sub _ _ _ _ _ _ _ N1 S1
  have E3 := eq_deviation_add_gaugeAction_sub _ _ _ _ _ _ _ N3 S3
  have i0 := hN (spinorField c z) hsl ((c z).fst 0) (derivAlongReal (spinorField c) z) (fun η => inner_fderiv_gaugeAction_basePointSpinor_eq_zero hU hz hph horth 1 η)
  have i2 := hN (spinorField c z) hsl ((c z).fst 2) (derivAlongImag (spinorField c) z) (fun η => inner_fderiv_gaugeAction_basePointSpinor_eq_zero hU hz hph horth Complex.I η)
  have i1 := hN (spinorField c z) hsl (firstFiberPotential c z - firstFiberPotential hyperbolicProductSeed z) _ (inner_gaugeAction_add_imaginaryUnitAction_eq_zero _ _ _ _ (gaugeAction_add_smul_imaginaryUnitAction_eq_zero _ _ _ _ S1) hψ)
  have i3 := hN (spinorField c z) hsl (secondFiberPotential c z - secondFiberPotential hyperbolicProductSeed z) _ (inner_gaugeAction_add_imaginaryUnitAction_eq_zero _ _ _ _ (gaugeAction_add_smul_imaginaryUnitAction_eq_zero _ _ _ _ S3) hψ)
  rw [← E0] at i0
  rw [← E2] at i2
  rw [← E1] at i1
  rw [← E3] at i3
  have hf0 : (c z - hyperbolicProductSeed z).fst 0 = (c z).fst 0 := by simp [hyperbolicProductSeed]
  have hf2 : (c z - hyperbolicProductSeed z).fst 2 = (c z).fst 2 := by simp [hyperbolicProductSeed]
  have hf1 : (c z - hyperbolicProductSeed z).fst 1 = firstFiberPotential c z - firstFiberPotential hyperbolicProductSeed z := by simp [firstFiberPotential]
  have hf3 : (c z - hyperbolicProductSeed z).fst 3 = secondFiberPotential c z - secondFiberPotential hyperbolicProductSeed z := by simp [secondFiberPotential]
  have hd := two_mul_norm_spinorCovariantDeriv_sq_le_defectDensity h0 h1 c z
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four] at hd
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  have s0 := sq_mul_add_sq_le_sq_of_mul_add_le hκ (norm_nonneg _) (norm_nonneg _) i0
  have s2 := sq_mul_add_sq_le_sq_of_mul_add_le hκ (norm_nonneg _) (norm_nonneg _) i2
  have s1 := sq_mul_add_sq_le_sq_of_mul_add_le hκ (norm_nonneg _) (norm_nonneg _) i1
  have s3 := sq_mul_add_sq_le_sq_of_mul_add_le hκ (norm_nonneg _) (norm_nonneg _) i3
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖infinitesimalRepresentation (firstFiberPotential hyperbolicProductSeed z) (spinorField c z - basePointSpinor) + (Real.exp (-hyperbolicPlaneProductMetric.logConformalFactor z) / 2 * derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z) • imaginaryUnitAction 0 (spinorField c z - basePointSpinor) +
      (Real.exp (-hyperbolicPlaneProductMetric.logConformalFactor z) / 2 * -derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z) • imaginaryUnitAction 2 (spinorField c z - basePointSpinor)‖, sq_nonneg κ]

instance instFactDeviationLeDefectDensityInSlice
    [Fact DefectZeroSetEstimates] [Fact FieldEquationsCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact RepresentationBracketIdentities] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] :
    Fact DeviationLeDefectDensityInSlice := ⟨deviationLeDefectDensityInSlice_holds⟩

end MonopoleEquations
