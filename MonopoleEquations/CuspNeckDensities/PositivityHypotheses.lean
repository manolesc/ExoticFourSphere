import MonopoleEquations.CuspNeckDensities.ArctanSinhCollarBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def CollarStretchProperties (s₀ P₀ s B₁ : ℝ) : Prop := 0 < B₁ ∧
  IsSmoothDiffeoFamily {p : ℝ × ℝ | B₁ < p.2} (fun p => periodicCollarStretch s₀ P₀ s (smoothStep p.1) p.2) ∧ ContDiff ℝ ∞ (quasiPeriodicStep s₀ P₀) ∧
  (∀ u, (∀ j : ℤ, quasiPeriodicStep s₀ P₀ (u + j * P₀) = quasiPeriodicStep s₀ P₀ u + j) ∧ quasiPeriodicStep s₀ P₀ (-u) = 1 - quasiPeriodicStep s₀ P₀ u ∧
    (|u| ≤ P₀ / 2 → quasiPeriodicStep s₀ P₀ u = smoothStep ((48 * u / s₀ + 1) / 2)) ∧
    ∀ j : ℤ, j * P₀ + s₀ / 48 ≤ u → u ≤ (j + 1) * P₀ - s₀ / 48 → quasiPeriodicStep s₀ P₀ u = j + 1) ∧
  ∀ b B, 0 ≤ b → b ≤ 1 → B₁ < B → ∀ u, 0 < deriv (periodicCollarStretch s₀ P₀ s b B) u ∧ periodicCollarStretch s₀ P₀ s 0 B u = u ∧
    periodicCollarStretch s₀ P₀ s b B (-u) = -periodicCollarStretch s₀ P₀ s b B u ∧
    (∀ j : ℤ, periodicCollarStretch s₀ P₀ s b B (u + j * P₀) = periodicCollarStretch s₀ P₀ s b B u + j * (P₀ + b * B)) ∧
    (∀ j : ℤ, j * P₀ + s₀ / 2 ≤ u → u ≤ (j + 1) * P₀ - s₀ / 2 →
      periodicCollarStretch s₀ P₀ s b B u = u + b * B * (j + 1 / 2)) ∧
    (|u| ≤ s₀ / 4 → periodicCollarStretch s₀ P₀ s 1 B u = (P₀ + B + 2 * s) / π * TubeModelGeometry.arctanSinh (48 * u / s₀))

structure PositivityHypotheses (P : LengthIndependentData) : Prop where
  isAdmissible : P.IsAdmissible
  coordinateFamilySpec : P.CoordinateFamilySpec
  depthProperties : P.CuspDepthProperties
  initialDensityProperties : P.InitialDensityProperties
  densityProperties : P.DensityProperties
  traceSecondDerivInitialDensityPos : P.TraceSecondDerivInitialDensityPos
  gluedDensityPos : P.TraceSecondDerivLatticeNeckDensityPos
  punctureProperties : PunctureEstimatesHold
  sumSecondDerivProperties : TraceSecondDerivRules
  regularizedMaxSecondDerivSumGeMin : RegularizedMaxSecondDerivSumGeMin
  latticeBumpSumProperties : LatticeBumpSumProperties
  periodicCosecantProfileProperties : PeriodicCosecantProfileProperties
  smoothDiffeoFamilyClosure : SmoothDiffeoFamilyClosure
  profileFunctionProperties : ProfileFunctionProperties
  exists_bodyEstimate_lt_threshold : ∃ B₁ : ℝ, B₁ < P.baseBound ∧ CollarStretchProperties P.basePuncture P.halfBaseModulus P.sliceParam B₁

variable {P : LengthIndependentData}

theorem PositivityHypotheses.le_baseModulus (H : PositivityHypotheses P) : 2300 ≤ P.baseModulus := by
  have := H.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := H.isAdmissible.one_le_lengthOffset; have := H.isAdmissible.initialDepth_add_two_le_terminalDepth; have := H.isAdmissible.twenty_le_initialDepth; nlinarith

theorem PositivityHypotheses.basePuncture_pos_and_le_exp (H : PositivityHypotheses P) : 0 < P.basePuncture ∧ P.basePuncture ≤ Real.exp (-(2 * P.baseModulus)) := by
  have hp := (H.punctureProperties P.baseModulus (by linarith [H.le_baseModulus])).puncturePos_bounds
  have : 0 < Real.exp (-(2 * P.baseModulus)) / 4 := by positivity
  exact ⟨by unfold LengthIndependentData.basePuncture; linarith, hp.2⟩

theorem PositivityHypotheses.basePuncture_le (H : PositivityHypotheses P) : P.basePuncture ≤ 1 / 1000 := by
  have h := H.basePuncture_pos_and_le_exp.2
  have h3 : Real.exp (-(2 * P.baseModulus)) ≤ 1 / 1000 := by
    have : Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-7) := Real.exp_le_exp.2 (by linarith [H.le_baseModulus])
    have h7 : Real.exp (-7) ≤ 1 / 1000 := by
      have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.exp_one_gt_d9
      have h3 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
      have h4 : (1000 : ℝ) ≤ Real.exp 7 := by rw [h2]; norm_num at h3 ⊢; linarith
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
    linarith
  linarith

theorem PositivityHypotheses.le_halfBaseModulus (H : PositivityHypotheses P) : 1000 ≤ P.halfBaseModulus := by unfold LengthIndependentData.halfBaseModulus; linarith [H.le_baseModulus]

theorem PositivityHypotheses.bumpRadius_pos (H : PositivityHypotheses P) : 0 < P.bumpRadius := by unfold LengthIndependentData.bumpRadius; linarith [H.le_baseModulus]

theorem PositivityHypotheses.scaleOfModulus_pos (H : PositivityHypotheses P) : 0 < scaleOfModulus P.constants P.baseModulus := by
  unfold scaleOfModulus; have := H.isAdmissible.one_le_lengthOffset; have := H.le_baseModulus; positivity

theorem isOpen_admissibleParams (P : LengthIndependentData) : IsOpen P.admissibleParams := isOpen_lt continuous_const continuous_snd

def complexCoordinateInv (P : LengthIndependentData) (τ B : ℝ) : ℂ → ℂ := Function.invFun (P.complexCoordinate τ B)

theorem PositivityHypotheses.complexCoordinateInv_inverse_and_contDiff (H : PositivityHypotheses P) {τ B : ℝ} (hB : P.baseBound - 1 < B) :
    (∀ z, P.complexCoordinate τ B (complexCoordinateInv P τ B z) = z) ∧ (∀ x, complexCoordinateInv P τ B (P.complexCoordinate τ B x) = x) ∧ ContDiff ℝ ∞ (complexCoordinateInv P τ B) ∧
      ContDiff ℝ ∞ (P.complexCoordinate τ B) := by
  obtain ⟨g, hg⟩ := H.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
  have hp : ((τ, B) : ℝ × ℝ) ∈ P.admissibleParams := hB
  have d1 := (H.smoothDiffeoFamilyClosure (E' := ℝ) P.admissibleParams (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g).2.2.2
    (isOpen_admissibleParams P) hg (τ, B) hp
  have hg' := (H.smoothDiffeoFamilyClosure (E' := ℝ) P.admissibleParams (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g).2.1 hg
  have d2 := (H.smoothDiffeoFamilyClosure (E' := ℝ) P.admissibleParams g (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2) g (fun p : ℝ × ℝ => P.complexCoordinate p.1 p.2)).2.2.2
    (isOpen_admissibleParams P) hg' (τ, B) hp
  have he : g (τ, B) = complexCoordinateInv P τ B := d1.2.2.2
  refine ⟨fun z => ?_, fun x => ?_, he ▸ d2.1, d1.1⟩
  · rw [← he]; exact hg.right_inv _ hp z
  · rw [← he]; exact hg.left_inv _ hp x

theorem PositivityHypotheses.isSmoothNear_density (H : PositivityHypotheses P) {t τ B : ℝ} (ht : P.InScaleRange t) (hB : P.baseBound - 1 < B) {x : ℂ} (hx : x ∈ P.densityDomain t) :
    IsSmoothNear (P.density t τ B) x := by
  have hq : (((t, τ, B), x) : (ℝ × ℝ × ℝ) × ℂ) ∈
      {q : (ℝ × ℝ × ℝ) × ℂ | P.baseBound - 1 < q.1.2.2 ∧ |q.1.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ q.2 ∈ P.densityDomain q.1.1} := by
    refine ⟨hB, ?_, hx⟩
    rw [abs_of_nonneg ht.1]; linarith [ht.2, H.scaleOfModulus_pos]
  have h1 := isSmoothNear_of_contDiffOn H.densityProperties.isOpen_density_domain H.densityProperties.contDiffOn_density hq
  have h2 : IsSmoothNear (fun y : ℂ => (((t, τ, B), y) : (ℝ × ℝ × ℝ) × ℂ)) x :=
    Eventually.of_forall fun _ => by fun_prop
  have h3 := SmoothAt.comp (f := fun q : (ℝ × ℝ × ℝ) × ℂ => P.density q.1.1 q.1.2.1 q.1.2.2 q.2)
    (u := fun y : ℂ => (((t, τ, B), y) : (ℝ × ℝ × ℝ) × ℂ)) h1 h2
  exact h3

theorem PositivityHypotheses.four_lt_neckPeriod (H : PositivityHypotheses P) {τ B : ℝ} (hD : P.IsOccurringParam τ B) : 4 < P.neckPeriod τ B := by
  have hb := Real.smoothTransition.nonneg (τ - 4)
  have hB : 0 ≤ B := by have := hD.1; have := H.isAdmissible.ten_mul_radius_le_stretchThreshold; have := H.bumpRadius_pos; linarith
  unfold LengthIndependentData.neckPeriod; have := H.le_halfBaseModulus; nlinarith

theorem PositivityHypotheses.isSmoothNear_latticeNeckDensity (H : PositivityHypotheses P) {τ B : ℝ} (hD : P.IsOccurringParam τ B) {X : ℂ}
    (hX : (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, X) ∈ latticeBumpSumDomain) : IsSmoothNear (P.latticeNeckDensity τ B) X := by
  have hU := H.latticeBumpSumProperties P.transition P.bumpRadius H.isAdmissible.isSmoothConvexRamp H.bumpRadius_pos
  have h1 := isSmoothNear_of_contDiffOn hU.1 hU.2.1 hX
  have h1' : IsSmoothNear (fun y : ℂ => latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) y) X :=
    SmoothAt.comp (u := fun y : ℂ => (P.firstPeriod τ B, P.secondPeriod τ B, P.polePosition τ B, y)) h1
      (Eventually.of_forall fun _ => by fun_prop)
  obtain ⟨C, -, hK⟩ := H.periodicCosecantProfileProperties P.smoothing H.isAdmissible.isSmoothAbs
  have hk := (hK P.sliceParam H.isAdmissible.one_le_neckShift).1
  have hmem : ((P.neckPeriod τ B, X.re - P.neckPeriod τ B / 2) : ℝ × ℝ) ∈ {q : ℝ × ℝ | 4 < q.1} := H.four_lt_neckPeriod hD
  have h2 := isSmoothNear_of_contDiffOn (isOpen_lt continuous_const continuous_fst) hk hmem
  have h2' : IsSmoothNear (fun y : ℂ => periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (y.re - P.neckPeriod τ B / 2)) X :=
    SmoothAt.comp (u := fun y : ℂ => ((P.neckPeriod τ B, y.re - P.neckPeriod τ B / 2) : ℝ × ℝ)) h2
      (Eventually.of_forall fun _ => by
        have : ContDiff ℝ ∞ (fun y : ℂ => y.re) := Complex.reCLM.contDiff
        exact (contDiff_const.prodMk (this.sub contDiff_const)).contDiffAt)
  have := SmoothAt.add (SmoothAt.add h1' (SmoothAt.mul (isSmoothNear_const (smoothStep (τ - 3)) X) h2')) (isSmoothNear_const P.massConst X)
  exact this

def verticalShift (P : LengthIndependentData) (τ : ℝ) (y : ℂ) : ℝ := LengthIndependentData.rotationAngle τ * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) y).re)

theorem PositivityHypotheses.complexCoordinate_eq_add_verticalShift (H : PositivityHypotheses P) {τ B : ℝ} (hτ : 0 ≤ τ) (hB : P.baseBound - 1 < B) (y : ℂ) :
    P.complexCoordinate τ B y = P.deformedCoordinateAtBaseModulus τ B y + (verticalShift P τ y : ℂ) * I := by
  have := (H.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB y).2.1 hτ
  simp only [LengthIndependentData.complexCoordinate, verticalShift, this]

theorem PositivityHypotheses.eventually_deformedCoordinateAtBaseModulus_inv_eq_sub (H : PositivityHypotheses P) {τ B : ℝ} (hτ : 0 ≤ τ) (hB : P.baseBound - 1 < B) {x : ℂ}
    (hph : ∀ᶠ y in 𝓝 x, verticalShift P τ y = verticalShift P τ x) :
    ∀ᶠ z in 𝓝 (P.complexCoordinate τ B x), P.deformedCoordinateAtBaseModulus τ B (complexCoordinateInv P τ B z) = z - (verticalShift P τ x : ℂ) * I := by
  obtain ⟨h1, h2, h3, -⟩ := H.complexCoordinateInv_inverse_and_contDiff (τ := τ) hB
  have hc : Tendsto (complexCoordinateInv P τ B) (𝓝 (P.complexCoordinate τ B x)) (𝓝 x) := by
    have := h3.continuous.tendsto (P.complexCoordinate τ B x); rwa [h2] at this
  filter_upwards [hc.eventually hph] with z hz
  have := H.complexCoordinate_eq_add_verticalShift hτ hB (complexCoordinateInv P τ B z)
  rw [h1, hz] at this
  rw [eq_sub_iff_add_eq]; exact this.symm

theorem verticalShift_eq_zero_of_le {τ : ℝ} (hτ : τ ≤ 5) (y : ℂ) : verticalShift P τ y = 0 := by
  simp [verticalShift, LengthIndependentData.rotationAngle, Real.smoothTransition.zero_of_nonpos (by linarith : τ - 5 ≤ 0)]

end MonopoleEquations.DensityPositivity
