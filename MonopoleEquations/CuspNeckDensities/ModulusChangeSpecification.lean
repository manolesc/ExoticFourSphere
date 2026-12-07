import MonopoleEquations.CuspNeckDensities.LengthIndependentData
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing

def largeModulusPairs : Set (ℝ × ℝ) := {p | 10 < p.1 ∧ 10 < p.2}
namespace LengthIndependentData
variable (P : LengthIndependentData)
def admissibleParams : Set (ℝ × ℝ) := {p | P.baseBound - 1 < p.2}
def IsOccurringParam (τ B : ℝ) : Prop := P.baseBound ≤ B ∧ (τ < 6 → B = P.baseBound)
def InScaleRange (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ scaleOfModulus P.constants P.baseModulus
def radialTwistMap (a : ℝ) (v : ℂ) : ℂ := v * exp ((a * P.twists.radialTwist (logNorm v) : ℝ) * I)

structure ModulusChangeSpec : Prop where
  isSmoothDiffeomorphFamily : IsSmoothDiffeomorphFamily largeModulusPairs (fun p => P.modulusChange p.1 p.2) fun p => P.modulusChange p.2 p.1
  modulusChange_comp : ∀ l l' l'', 10 < l → 10 < l' → 10 < l'' → ∀ z, P.modulusChange l' l'' (P.modulusChange l l' z) = P.modulusChange l l'' z ∧ P.modulusChange l l z = z
  map_add_latticePoint : ∀ l l', 10 < l → 10 < l' → ∀ z j k, P.modulusChange l l' (z + rectangularLatticePoint l j k) = P.modulusChange l l' z + rectangularLatticePoint l' j k
  map_near_latticePoint : ∀ l l', 10 < l → 10 < l' → ∀ z j k, (‖z - rectangularLatticePoint l j k‖ < 1 ↔ ‖P.modulusChange l l' z - rectangularLatticePoint l' j k‖ < 1) ∧
    (‖z - rectangularLatticePoint l j k‖ < 1 → P.modulusChange l l' z = rectangularLatticePoint l' j k + twoArtanhHalf (radialNeckMap P.profile P.profileInv l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k)))) ∧
      localCoordAtOne (exp (P.modulusChange l l' z - rectangularLatticePoint l' j k)) = radialNeckMap P.profile P.profileInv l l' (localCoordAtOne (exp (z - rectangularLatticePoint l j k))))
  eq_stripNeckRescale_of_far : ∀ l l', 10 < l → 10 < l' → ∀ z, 1 / 10 ≤ ‖latticeReduce l z‖ → P.modulusChange l l' z = stripNeckRescale P.profile P.profileInv l l' z ∧
    1 / 10 ≤ ‖latticeReduce l' (P.modulusChange l l' z)‖
  map_latticeIndex : ∀ l l', 10 < l → 10 < l' → ∀ z, realLatticeIndex l' (P.modulusChange l l' z) = realLatticeIndex l z ∧ imagLatticeIndex (P.modulusChange l l' z) = imagLatticeIndex z ∧
    latticeReduce l' (P.modulusChange l l' z) = P.modulusChange l l' (latticeReduce l z) ∧ (OnBubbleSide l' (P.modulusChange l l' z) ↔ OnBubbleSide l z) ∧
    (P.modulusChange l l' z ∈ offPunctures l' ↔ z ∈ offPunctures l)
  map_neg_conj_and_neg : ∀ l l', 10 < l → 10 < l' → ∀ z, P.modulusChange l l' (-conj z) = -conj (P.modulusChange l l' z) ∧
    P.modulusChange l l' (-z) = -P.modulusChange l l' z
  twistCoordOfLog_map_of_deep : ∀ l l', 10 < l → 10 < l' → ∀ z, ‖z‖ < 1 → ‖localCoordAtOne (exp z)‖ ≤ Real.exp (-(2 * l) + min l l' / 2) →
    twistCoordOfLog l' (P.modulusChange l l' z) = twistCoordOfLog l z
  eq_self_of_shallow : ∀ l l', 10 < l → 10 < l' → ∀ z, |z.re| ≤ min l l' / 4 → |z.im| ≤ π →
    (‖z‖ < 1 → Real.exp (-(min l l' / 2)) ≤ ‖localCoordAtOne (exp z)‖) → P.modulusChange l l' z = z

structure PunctureCoordSpec (l : ℝ) : Prop where
  puncturePos_bounds : Real.exp (-(2 * l)) / 4 ≤ puncturePos l ∧ puncturePos l ≤ Real.exp (-(2 * l))
  localCoordAtOne_exp_puncturePos : localCoordAtOne (exp (puncturePos l)) = (Real.exp (-(2 * l)) / 2 : ℝ) ∧ localCoordAtOne (exp (-puncturePos l)) = -(Real.exp (-(2 * l)) / 2 : ℝ)
  analyticAt_twistCoordOfLog : ∀ W : ℂ, ‖W‖ < 2 → W ≠ -puncturePos l → AnalyticAt ℂ (twistCoordOfLog l) W ∧ deriv (twistCoordOfLog l) W ≠ 0 ∧ twistCoordOfLog l W ≠ 1 ∧
    (twistCoordOfLog l W = 0 ↔ W = puncturePos l) ∧ (W ≠ 0 → localCoordAtOne (twistCoordOfLog l W) * localCoordAtOne (exp W) = -(Real.exp (-(2 * l)) : ℝ))
  twistCoordOfLog_injOn : InjOn (twistCoordOfLog l) {W | ‖W‖ < 2 ∧ W ≠ -puncturePos l}
  twistCoordOfLog_neg_and_conj : ∀ W : ℂ, ‖W‖ < 2 → W ≠ puncturePos l → W ≠ -puncturePos l → twistCoordOfLog l (-W) = (twistCoordOfLog l W)⁻¹ ∧ twistCoordOfLog l (conj W) = conj (twistCoordOfLog l W)
  abs_logNorm_le_two_of_between : ∀ W : ℂ, ‖W‖ < 2 → (|W.re| ≤ puncturePos l / 2 ∨ 3 * Real.exp (-(2 * l)) ≤ ‖localCoordAtOne (exp W)‖) → |logNorm (twistCoordOfLog l W)| ≤ 2
  abs_logNorm_sub_le_three : ∀ W : ℂ, ‖W‖ < 2 → W ≠ puncturePos l → W ≠ -puncturePos l → (logNorm (twistCoordOfLog l W) ≤ -1 → |logNorm (twistCoordOfLog l W) - (logNorm (W - puncturePos l) + 2 * l)| ≤ 3) ∧
    (1 ≤ logNorm (twistCoordOfLog l W) → |logNorm (twistCoordOfLog l W) + (logNorm (W + puncturePos l) + 2 * l)| ≤ 3)
  exists_twistCoordOfLog_eq : ∀ v : ℂ, 2 * Real.exp (-(2 * l)) < ‖localCoordAtOne v‖ ∨ v = -1 → v ≠ 1 → ∃ W : ℂ, ‖W‖ < 1 ∧ W ≠ -puncturePos l ∧ twistCoordOfLog l W = v
  isOpen_offPunctures_and_invariant : IsOpen (offPunctures l) ∧ ∀ z j k, (z + rectangularLatticePoint l j k ∈ offPunctures l ↔ z ∈ offPunctures l) ∧ (-conj z ∈ offPunctures l ↔ z ∈ offPunctures l) ∧
    (z ∈ offPunctures l ↔ ∀ j k, z ≠ rectangularLatticePoint l j k + puncturePos l ∧ z ≠ rectangularLatticePoint l j k - puncturePos l)

structure CoordinateFamilySpec : Prop where
  isSmoothDiffeoFamily_twistedCoordinate : IsSmoothDiffeoFamily {p : ℝ × ℝ | 10 < p.1} fun p => P.twistedCoordinate p.1 p.2
  isSmoothDiffeoFamily_shearedCoordinate : IsSmoothDiffeoFamily {p : ℝ × ℝ | 10 < p.1} fun p => P.shearedCoordinate p.1 p.2
  isSmoothDiffeoFamily_deformedCoordinate : IsSmoothDiffeoFamily P.admissibleParams (fun p => P.deformedCoordinate p.1 p.2) ∧ IsSmoothDiffeoFamily P.admissibleParams (fun p => P.deformedCoordinateAtBaseModulus p.1 p.2) ∧ IsSmoothDiffeoFamily P.admissibleParams fun p => P.complexCoordinate p.1 p.2
  contDiff_rampedModulus : ContDiff ℝ ∞ P.rampedModulus ∧ ∀ τ, P.baseModulus ≤ P.rampedModulus τ ∧ (0 ≤ τ → P.rampedModulus τ = P.baseModulus) ∧
    (τ ≤ -2 → P.rampedModulus τ = P.baseModulus * Real.exp (-τ - 1)) ∧ ∀ τ', |τ' - τ| ≤ 1 → P.rampedModulus τ' ≤ 3 * P.rampedModulus τ
  twistedCoordinate_map_add_latticePoint : ∀ l a, 10 < l → ∀ x j k, P.twistedCoordinate l a (x + rectangularLatticePoint P.baseModulus j k) = P.twistedCoordinate l a x + rectangularLatticePoint l j k ∧
    realLatticeIndex l (P.twistedCoordinate l a x) = realLatticeIndex P.baseModulus x ∧ imagLatticeIndex (P.twistedCoordinate l a x) = imagLatticeIndex x ∧ latticeReduce l (P.twistedCoordinate l a x) = P.twistedCoordinate l a (latticeReduce P.baseModulus x) ∧
    (OnBubbleSide l (P.twistedCoordinate l a x) ↔ OnBubbleSide P.baseModulus x) ∧ (P.twistedCoordinate l a x ∈ offPunctures l ↔ x ∈ offPunctures P.baseModulus) ∧
    (‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 ↔ ‖P.twistedCoordinate l a x - rectangularLatticePoint l j k‖ < 1)
  twistCoordOfLog_twistedCoordinate : ∀ l a, 10 < l → ∀ x, (‖x‖ < 1 → twistCoordOfLog l (P.twistedCoordinate l a x) = P.radialTwistMap a (twistCoordOfLog l (P.modulusChange P.baseModulus l x))) ∧
    ((‖latticeReduce l (P.modulusChange P.baseModulus l x)‖ < 1 → |logNorm (twistCoordOfLog l (latticeReduce l (P.modulusChange P.baseModulus l x)))| ≤ 1) → P.twistedCoordinate l a x = P.modulusChange P.baseModulus l x) ∧
    cuspDepth P.constants l (P.twistedCoordinate l a x) = P.cuspDepthOfData x
  twistedCoordinate_baseModulus_zero : ∀ x, P.twistedCoordinate P.baseModulus 0 x = x
  complexCoordinate_eq_of_small_time : ∀ τ B, P.baseBound - 1 < B → ∀ x, (τ ≤ 2 → P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) 1 x) ∧
    (0 ≤ τ → P.deformedCoordinate τ B x = P.deformedCoordinateAtBaseModulus τ B x) ∧ (τ ≤ 5 → P.complexCoordinate τ B x = P.deformedCoordinate τ B x)
  shearedCoordinate_eq_add_angularTwist : ∀ τ, 3 ≤ τ → ∀ x, P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x = x + (P.baseModulus / 2 * P.twists.angularTwist x.im : ℝ)
  complexCoordinate_map_add_latticePoint : ∀ τ B, P.baseBound - 1 < B → ∀ x j k, P.complexCoordinate τ B (x + rectangularLatticePoint P.baseModulus j k) = P.complexCoordinate τ B x + P.periodLatticePoint τ B j k ∧
    P.deformedCoordinateAtBaseModulus τ B (x + rectangularLatticePoint P.baseModulus j k) = P.deformedCoordinateAtBaseModulus τ B x + latticePoint (P.firstPeriod τ B) (P.secondPeriod τ B) (j, k)
  eq_translate_near_punctures : ∀ τ B, P.baseBound - 1 < B → ∀ x, ‖x‖ < 1 → 2 < |logNorm (twistCoordOfLog P.baseModulus x)| ∨ x = P.basePuncture ∨ x = -P.basePuncture →
    (0 < x.re → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x + (smoothStep (τ - 4) * B / 2 : ℝ)) ∧
    (x.re ≤ 0 → P.deformedCoordinateAtBaseModulus τ B x = P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) ∧
      P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x - (smoothStep (τ - 4) * B / 2 : ℝ) + rotationAngle τ * I)
  mem_offPunctures_iff_mem_latticeBumpSumDomain : ∀ τ B, P.baseBound - 1 < B → ∀ x, x ∈ offPunctures P.baseModulus ↔ (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, P.deformedCoordinateAtBaseModulus τ B x) ∈ latticeBumpSumDomain
  reflection_involutive : ∀ x, P.reflection (P.reflection x) = x ∧ (P.reflection x ∈ offPunctures P.baseModulus ↔ x ∈ offPunctures P.baseModulus) ∧ P.cuspDepthOfData (P.reflection x) = P.cuspDepthOfData x ∧
    ∀ τ B, 3 ≤ τ → P.baseBound - 1 < B → P.deformedCoordinateAtBaseModulus τ B (P.reflection x) = -conj (P.deformedCoordinateAtBaseModulus τ B x)

structure CuspDepthProperties : Prop where
  contDiffOn_cuspDepth : ContDiffOn ℝ ∞ P.cuspDepthOfData (offPunctures P.baseModulus)
  cuspDepth_add_latticePoint : ∀ x j k, P.cuspDepthOfData (x + rectangularLatticePoint P.baseModulus j k) = P.cuspDepthOfData x
  cuspDepth_eq_triangularEndDepthSum_of_near : ∀ x j k, ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 → P.cuspDepthOfData x = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)))
  cuspDepth_nonneg : ∀ x, 0 ≤ P.cuspDepthOfData x
  norm_latticeReduce_le_of_cuspDepth_ne_zero : ∀ x ∈ offPunctures P.baseModulus, P.cuspDepthOfData x ≠ 0 → ‖latticeReduce P.baseModulus x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus)) ∧ OnBubbleSide P.baseModulus x ∧
    P.constants.initialDepth / 2 < |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))|
  cuspDepth_le_two_mul_abs_logNorm : ∀ x, ‖latticeReduce P.baseModulus x‖ < 1 → P.cuspDepthOfData x ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| ∧
    (P.constants.initialDepth + 1 ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| ∨ P.constants.initialDepth + 1 ≤ P.cuspDepthOfData x →
      P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))|)
  isCompact_cuspDepth_sublevel : ∀ b, IsCompact {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b}

structure InitialDensityProperties : Prop where
  contDiffOn_initialDensity : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℂ => initialDensity P.constants q.1 q.2.1 q.2.2)
    {q | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧ |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1}
  isOpen_initialDensity_domain : IsOpen {q : ℝ × ℝ × ℂ | P.baseModulus / 2 < q.1 ∧ q.2.2 ∈ offPunctures q.1 ∧ |q.2.1| * (P.constants.lengthOffset + cuspDepth P.constants q.1 q.2.2) < 1}
  initialDensity_add_latticePoint : ∀ l t, P.baseModulus / 2 < l → ∀ W j k, initialDensity P.constants l t (W + rectangularLatticePoint l j k) = initialDensity P.constants l t W
  initialDensity_eq_basePotential_add_two_mul_re : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, |W.re| < 3 / 4 * l → exp W ≠ 1 → -(3 / 2 * l) < logNorm (localCoordAtOne (exp W)) →
    initialDensity P.constants l t W = P.constants.basePotential (scaleOfModulus P.constants l) .horizontalDeck (exp W) + 2 * W.re
  initialDensity_eq_basePotentialNeck_of_near_zero : ∀ l t, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, ‖W‖ < 1 → -(3 / 2 * l) < logNorm (localCoordAtOne (twistCoordOfLog l W)) → l / 2 < -logNorm (localCoordAtOne (exp W)) ∨ W = 0 →
    initialDensity P.constants l t W = basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj (twistCoordOfLog l W)) + 2 * logNorm (deriv (twistCoordOfLog l) W)
  lt_neg_logNorm_or_eq_zero_of_near_zero : ∀ l, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, ‖W‖ < 1 → -(6 / 5 * l) < logNorm (localCoordAtOne (twistCoordOfLog l W)) →
    l / 2 < -logNorm (localCoordAtOne (exp W)) ∨ W = 0
  initialDensity_eq_neckProfile_of_re : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, P.constants.terminalDepth + 1 ≤ 2 * W.re → 2 * W.re ≤ 2 * l - (P.constants.terminalDepth + 1) →
    initialDensity P.constants l t W = selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * W.re) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * W.re)
  initialDensity_eq_neckProfile_of_near_zero : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, ‖W‖ < 1 → W ≠ 0 → P.constants.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp W)) →
    -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (P.constants.terminalDepth + 1) →
    initialDensity P.constants l t W = selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (localCoordAtOne (exp W))) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (localCoordAtOne (exp W))) +
      2 * logNorm (deriv (fun y => localCoordAtOne (exp y)) W / localCoordAtOne (exp W))
  initialDensity_eq_cuspDensity_of_deep : ∀ l t, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, P.constants.terminalDepth + 1 ≤ cuspDepth P.constants l W → initialDensity P.constants l t W = cuspDensity P.constants l t (latticeReduce l W)

def densityDomain (t : ℝ) : Set ℂ := {x ∈ offPunctures P.baseModulus | |t| * (P.constants.lengthOffset + P.cuspDepthOfData x) < 1}
def densityInComplexCoordinate (t τ B : ℝ) : ℂ → ℝ := P.density t τ B ∘ Function.invFun (P.complexCoordinate τ B)

structure DensityProperties : Prop where
  isOpen_density_domain : IsOpen {q : (ℝ × ℝ × ℝ) × ℂ | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1}
  contDiffOn_density : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × ℂ => P.density q.1.1 q.1.2.1 q.1.2.2 q.2)
    {q | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1}
  density_add_latticePoint : ∀ t τ B, P.baseBound - 1 < B → ∀ x j k, P.density t τ B (x + rectangularLatticePoint P.baseModulus j k) = P.density t τ B x
  density_reflection : ∀ t τ B, 3 ≤ τ → P.baseBound - 1 < B → ∀ x ∈ offPunctures P.baseModulus, P.density t τ B (P.reflection x) = P.density t τ B x
  exists_density_eq_cuspDensity_of_deep : ∃ b2, P.constants.terminalDepth + 20 ≤ b2 ∧ ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
    P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x))
  density_eq_twoLogCosecantProfile_of_collar : ∀ t B, P.baseBound ≤ B → ∀ τ, 6 ≤ τ → ∀ x, |(P.complexCoordinate τ B x).re| ≤ P.collarLength B / 2 - P.collarMargin + 1 → x ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData x = 0 ∧
    P.density t τ B x = twoLogCosecantProfile (P.collarLength B)⁻¹ (P.collarLength B / 2 - |(P.complexCoordinate τ B x).re|) + P.massConst
def TraceSecondDerivDensityPos : Prop := ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, 0 < traceSecondDeriv (P.densityInComplexCoordinate t τ B) (P.complexCoordinate τ B x)
def TraceSecondDerivInitialDensityPos : Prop := ∀ t l, P.InScaleRange t → P.baseModulus ≤ l → ∀ W ∈ offPunctures l, t * (P.constants.lengthOffset + cuspDepth P.constants l W) < 1 → 0 < traceSecondDeriv (initialDensity P.constants l t) W
def TraceSecondDerivLatticeNeckDensityPos : Prop := ∀ τ B, P.IsOccurringParam τ B → ∀ X, (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, X) ∈ latticeBumpSumDomain → 0 < traceSecondDeriv (P.latticeNeckDensity τ B) X

structure PhaseFormProperties : Prop where
  contDiffOn_latticePhaseForm : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P.latticePhaseForm q.1 q.2) ({l | P.baseModulus / 2 < l} ×ˢ offPunctures P.baseModulus)
  latticePhaseForm_eq_logDerivative_horizontalDeck : ∀ l (j : ℤ), P.baseModulus / 2 < l → ∀ x : ℂ, |x.re - j * P.baseModulus| < 3 / 4 * P.baseModulus → exp (P.twistedCoordinate l 1 x - j * l) ≠ 1 →
    -(3 / 2 * l) < logNorm (localCoordAtOne (exp (P.twistedCoordinate l 1 x - j * l))) → IsSmoothNear (P.fibreFactorHorizontalDeck l j) x ∧ P.fibreFactorHorizontalDeck l j x ≠ 0 ∧
    P.latticePhaseForm l x = logDerivative (P.fibreFactorHorizontalDeck l j) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x
  latticePhaseForm_eq_logDerivative_horizontalNeg : ∀ l (j k : ℤ), P.baseModulus / 2 < l → ∀ x ∈ offPunctures P.baseModulus, ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 / 400 → IsSmoothNear (P.fibreFactorHorizontalNeg j k) x ∧ P.fibreFactorHorizontalNeg j k x ≠ 0 ∧
    P.latticePhaseForm l x = logDerivative (P.fibreFactorHorizontalNeg j k) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x
  latticePhaseForm_add_latticePoint : ∀ l, P.baseModulus / 2 < l → ∀ x ∈ offPunctures P.baseModulus, ∀ j k,
    P.latticePhaseForm l (x + rectangularLatticePoint P.baseModulus j k) = P.latticePhaseForm l x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x
  contDiffOn_phaseForm : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => P.phaseForm q.1 q.2) (univ ×ˢ offPunctures P.baseModulus)
  phaseForm_locally_exact : ∀ τ, ∀ x ∈ offPunctures P.baseModulus, ∃ ph : ℂ → ℂ, IsSmoothNear ph x ∧ ∀ᶠ y in 𝓝 x, P.phaseForm τ y = fderiv ℝ ph y
  carriesHolomorphicallyAt_add_latticePoint : ∀ t τ B, P.baseBound - 1 < B → ∀ x ∈ offPunctures P.baseModulus, ∀ j k,
    CarriesHolomorphicallyAt (P.fibreData t τ B) (P.fibreData t τ B) (fun y => y + rectangularLatticePoint P.baseModulus j k) x
end LengthIndependentData

def ModulusTransitionPropertiesHold : Prop := ∀ P : LengthIndependentData, P.IsAdmissible → P.ModulusChangeSpec
def PunctureEstimatesHold : Prop := ∀ l : ℝ, 10 < l → LengthIndependentData.PunctureCoordSpec l
def CoordinateRegularityHolds : Prop := ∀ P : LengthIndependentData, P.IsAdmissible → P.CoordinateFamilySpec
def CuspDepthPropertiesHold : Prop := ∀ P : LengthIndependentData, P.IsAdmissible → P.CuspDepthProperties
def PotentialAreaRegularOfAdmissible : Prop := ∀ P : LengthIndependentData, P.IsAdmissible → P.InitialDensityProperties
def EventuallyPotentialSmooth : Prop := EventuallyInChoiceOrder LengthIndependentData.DensityProperties
def EventuallyPotentialAreaPos : Prop := EventuallyInChoiceOrder LengthIndependentData.TraceSecondDerivInitialDensityPos
def EventuallyPotentialGradientPos : Prop := EventuallyInChoiceOrder LengthIndependentData.TraceSecondDerivLatticeNeckDensityPos
def EventuallyPotentialPos : Prop := EventuallyInChoiceOrder LengthIndependentData.TraceSecondDerivDensityPos
def AngleRegularOfPotentialRegular : Prop := ∀ P : LengthIndependentData, P.IsAdmissible → P.DensityProperties → P.PhaseFormProperties

end MonopoleEquations.SurfaceDegenerationHypotheses
