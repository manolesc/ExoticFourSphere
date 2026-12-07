import MonopoleEquations.CollarDepthCharts.GluedFrameData
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal Manifold
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry

abbrev smoothStep : ℝ → ℝ := Real.smoothTransition
abbrev frameChange (e e' : Frame) (φ : RealFourSpace → RealFourSpace) (u : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := e'.coframe (φ u) ∘L fderiv ℝ φ u ∘L e u
def invTubeRadius : ℝ := 1 / 1000
def evenCoordsToComplex (x : RealFourSpace) : ℂ := ⟨x 0, x 2⟩
def complexToEvenCoords (z : ℂ) : RealFourSpace := WithLp.toLp 2 ![z.re, 0, z.im, 0]
def radialCutoff (z : ℂ) : ℝ := smoothStep (2 - 2 * ‖z‖)
def logConformalFactor (z : ℂ) : ℝ := -(1 / 3) * radialCutoff z * Real.log ‖z‖
def coshReWeight (z : ℂ) : ℝ := 1 + (1 - radialCutoff z) * (Real.cosh z.re - 1)
def coshImWeight (z : ℂ) : ℝ := 1 + (1 - radialCutoff z) * (Real.cosh z.im - 1)
def cubeRootOfUnity : ℂ := Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
def radialFactor (z : ℂ) : ℝ := Real.exp ((1 - smoothStep ((64 * ‖z‖ ^ 2 - 1) / 3)) * Real.log (8 * ‖z‖ ^ 2))
def modelCoordinate (z : ℂ) : ℂ := radialFactor z • z
def argStep (n : ℝ) : ℝ := π * smoothStep ((1 - n) / 2)
def argSubStep (z : ℂ) : ℝ := Complex.arg z - if 0 ≤ z.im then argStep z.re else -argStep z.re
def cutoffArgSubStep (z : ℂ) : ℝ := smoothStep ((‖z‖ ^ 2 - 4) / 5) * argSubStep z
def argOneForm (x : RealFourSpace) : RealFourSpace →L[ℝ] ℝ :=
  (‖evenCoordsToComplex x‖ ^ 2)⁻¹ • (x 0 • piLpProj ℝ 2 - x 2 • piLpProj ℝ 0) - fderiv ℝ (fun y => cutoffArgSubStep (evenCoordsToComplex y)) x
def modelCoord (k : ℤ) (z₀ : ℂ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2
  ![(modelCoordinate (evenCoordsToComplex x)).re, x 1 - 2 * k / 3 * (Complex.arg (evenCoordsToComplex x / z₀) - cutoffArgSubStep (evenCoordsToComplex x)), (modelCoordinate (evenCoordsToComplex x)).im, x 3]
def modelCoordDeriv (k : ℤ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM
  ![fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) x, piLpProj ℝ 1 - (2 * k / 3 : ℝ) • argOneForm x,
    fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) x, piLpProj ℝ 3]
def scaledModelFrame (l ε : ℝ) : Frame := fun x => piLpCLM fun i => ![Real.exp (-logConformalFactor (evenCoordsToComplex x)), (l * coshReWeight (evenCoordsToComplex x))⁻¹,
  Real.exp (-logConformalFactor (evenCoordsToComplex x)), (ε * coshImWeight (evenCoordsToComplex x))⁻¹] i • piLpProj ℝ i
def adaptedFrame (k : ℤ) (l ε : ℝ) : Frame := fun x => (modelCoordDeriv k x).inverse ∘L (scaledModelFrame l ε) (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x)))
def fillingFrame (l ε : ℝ) : Frame := fun _ => piLpCLM fun i => ![2 / 3, l⁻¹, 2 / 3, ε⁻¹] i • piLpProj ℝ i
def adaptedDomain : Set RealFourSpace := {x | evenCoordsToComplex x ≠ 0}
def fillingDomain : Set RealFourSpace := {y | ‖evenCoordsToComplex y‖ < invTubeRadius ^ 2}
def negPlaneInvolution (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![-x 0, x 1, -x 2, x 3]
def angleShift (a b : ℝ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![x 0, x 1 + a, x 2, x 3 + b]
def gluingMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, k; -k, 3]
def adaptedChartMap (x : RealFourSpace) : CircleProdCircle × ℂ := ((Circle.exp (x 3), Circle.exp (x 1)), evenCoordsToComplex x / invTubeRadius)
def branchedCoverMap (x : RealFourSpace) : CircleProdCircle × ℂ := ((adaptedChartMap x).1, (adaptedChartMap x).2 ^ 2)
def fillingChartMap (k : ℤ) (y : RealFourSpace) : CircleProdCircle × ℂ :=
  ((Circle.exp (y 3), Circle.exp (3 * y 1)), evenCoordsToComplex y * Complex.exp (k * y 1 * Complex.I) / (4 * invTubeRadius ^ 2 : ℝ))
def fillingDeckTransformation (k a b : ℤ) (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2
  ![(cubeRootOfUnity ^ a * evenCoordsToComplex y).re, y 1 - a * (2 * π * k / 3), (cubeRootOfUnity ^ a * evenCoordsToComplex y).im, y 3 + b * (2 * π)]
def arctanSinh (n : ℝ) : ℝ := Real.arctan (Real.sinh n)
def logCosPotential (l ε : ℝ) (w : RealFourSpace) : ℝ :=
  2 * Real.log (l / Real.cos (l * w 0)) + 2 * Real.log (ε / Real.cos (ε * w 2))
def potentialDomain (l ε : ℝ) : Set RealFourSpace := {w | |l * w 0| < π / 2 ∧ |ε * w 2| < π / 2}
def holomorphicCoord (l ε : ℝ) (c : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace :=
  WithLp.toLp 2 ![arctanSinh (x 0) / l, x 1 - c x, arctanSinh (x 2) / ε, x 3]
def volumeDensity (z : ℂ) : ℝ := Real.exp (2 * logConformalFactor (modelCoordinate z)) * (coshReWeight (modelCoordinate z) * coshImWeight (modelCoordinate z)) * |(fderiv ℝ modelCoordinate z).det|
def adaptedFundamentalDomain (R : ℝ) : Set RealFourSpace :=
  {x | evenCoordsToComplex x ≠ 0 ∧ ‖evenCoordsToComplex x‖ ≤ R ∧ x 1 ∈ Ico 0 (2 * π) ∧ x 3 ∈ Ico 0 (2 * π)}
def innerCutoff (z : ℂ) : ℝ := smoothStep ((‖z‖ ^ 2 - 121 / 100) / (12 / 5))
def outerCutoff (z : ℂ) : ℝ := smoothStep ((‖z‖ ^ 2 - 256 / 25) / (144 / 25))
def HasBoundedDerivs (K : ℝ) (g : ℂ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ ∀ z,
  ∀ j, 1 ≤ j → j ≤ 12 → ‖iteratedFDeriv ℝ j g z‖ ≤ K
def fillingFundamentalDomain : Set RealFourSpace := {y | ‖evenCoordsToComplex y‖ < invTubeRadius ^ 2 ∧ y 1 ∈ Ico 0 (2 * π) ∧ y 3 ∈ Ico 0 (2 * π)}
end TubeModelGeometry

def HasBoundedChartWithMultiplicity {κ Y : Type} (p : RealFourSpace → Y) (U : Set RealFourSpace) (e : Frame) (f : RealFourSpace → ℝ) (Λ : κ → RealFourSpace → ℝ) (nj : Prop)
    (u : RealFourSpace) (C ε m : ℝ) : Prop :=
  ∃ (φ : RealFourSpace → RealFourSpace) (e' : Frame), φ 0 = u ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) U ∧
    e'.IsSmoothOn (ball 0 1) ∧ (∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (TubeModelGeometry.frameChange e' e φ x) nj) ∧
    FrameBoundedOn e' (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (f ∘ φ) (ball 0 1) 12 C ∧ e'.IsApproxParallelComplexStructureAt (f ∘ φ) ε 0 ∧
    (∃ n : ℕ, MultiplicityLe (p ∘ φ) (ball 0 1) n ∧ (n : ℝ) ≤ m) ∧
    ∀ a, ContDiffOn ℝ ∞ (Λ a ∘ φ) (ball 0 1) ∧ IteratedFDerivBoundedOn (fun x => Λ a (φ x) - Λ a u) (ball 0 1) 12 C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (Λ a ∘ φ) x‖ ≤ 1 / 1000

namespace TubeModelGeometry
structure IsRadialChange : Prop where
  smooth_of_ne_zero : ∀ z, z ≠ 0 → IsSmoothNear radialFactor z ∧ IsSmoothNear modelCoordinate z ∧ 0 < radialFactor z ∧ radialFactor z ≤ 1 ∧ modelCoordinate z ≠ 0 ∧ 0 < (fderiv ℝ modelCoordinate z).det
  neg_eq : ∀ z, modelCoordinate (-z) = -modelCoordinate z ∧ radialFactor (-z) = radialFactor z
  radialFactor_eq_of_norm_le : ∀ z, z ≠ 0 → ‖z‖ ≤ 1 / 8 → radialFactor z = 8 * ‖z‖ ^ 2
  eq_self_of_le_norm : ∀ z, 1 / 4 ≤ ‖z‖ → modelCoordinate z = z
  norm_lt_iff : ∀ z w, z ≠ 0 → w ≠ 0 → (‖modelCoordinate z‖ < ‖modelCoordinate w‖ ↔ ‖z‖ < ‖w‖)
  bijOn_compl_zero : BijOn modelCoordinate {0}ᶜ {0}ᶜ
  exists_smooth_inverse : ∃ zi : ℂ → ℂ, (∀ z, z ≠ 0 → zi (modelCoordinate z) = z ∧ modelCoordinate (zi z) = z ∧ zi z ≠ 0 ∧ IsSmoothNear zi z) ∧
    ∀ z, zi (-z) = -zi z
  bounded_iteratedFDeriv_sub_id : ∀ j : ℕ, ∃ C, ∀ z, invTubeRadius / 10 ≤ ‖z‖ → ‖iteratedFDeriv ℝ j (fun w => modelCoordinate w - w) z‖ ≤ C
  exists_lower_bound : ∃ c > 0, ∀ z, invTubeRadius / 10 ≤ ‖z‖ → c ≤ ‖modelCoordinate z‖ ∧ ∀ v, c * ‖v‖ ≤ ‖fderiv ℝ modelCoordinate z v‖

structure IsModelMetric : Prop where
  contDiff : ContDiff ℝ ∞ radialCutoff ∧ ContDiff ℝ ∞ coshReWeight ∧ ContDiff ℝ ∞ coshImWeight ∧ ContDiffOn ℝ ∞ logConformalFactor {0}ᶜ
  even : ∀ z, logConformalFactor (-z) = logConformalFactor z ∧ coshReWeight (-z) = coshReWeight z ∧ coshImWeight (-z) = coshImWeight z
  eq_of_norm_le_half : ∀ z, ‖z‖ ≤ 1 / 2 → coshReWeight z = 1 ∧ coshImWeight z = 1 ∧ logConformalFactor z = -(1 / 3) * Real.log ‖z‖
  eq_of_one_le_norm : ∀ z, 1 ≤ ‖z‖ → logConformalFactor z = 0 ∧ coshReWeight z = Real.cosh z.re ∧ coshImWeight z = Real.cosh z.im
  cosh_bounds : ∀ z, 1 ≤ coshReWeight z ∧ coshReWeight z ≤ Real.cosh z.re ∧ Real.cosh z.re ≤ 2 * coshReWeight z ∧
    1 ≤ coshImWeight z ∧ coshImWeight z ≤ Real.cosh z.im ∧ Real.cosh z.im ≤ 2 * coshImWeight z ∧ 0 ≤ logConformalFactor z
  norm_iteratedFDeriv_le_of_le_norm : ∀ (c : ℝ) (j : ℕ), 0 < c → ∃ C, ∀ z, c ≤ ‖z‖ → ‖iteratedFDeriv ℝ j logConformalFactor z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ j (fun w => Real.log (coshReWeight w) - Real.log (Real.cosh w.re)) z‖ ≤ C ∧
    ‖iteratedFDeriv ℝ j (fun w => Real.log (coshImWeight w) - Real.log (Real.cosh w.im)) z‖ ≤ C
  exists_clm_eq_projection : ∃ L : RealFourSpace →L[ℝ] ℂ, (∀ x, L x = evenCoordsToComplex x) ∧ ‖L‖ ≤ 1 ∧ ∀ z, evenCoordsToComplex (complexToEvenCoords z) = z

structure ArgumentFormProperties : Prop where
  contDiff : ContDiff ℝ ∞ cutoffArgSubStep ∧ ContDiff ℝ ∞ argStep
  correction_neg : ∀ z, cutoffArgSubStep (-z) = cutoffArgSubStep z
  correction_eq_zero_of_norm_le_two : ∀ z, ‖z‖ ≤ 2 → cutoffArgSubStep z = 0
  angleStep_values : ∀ n, (1 ≤ n → argStep n = 0) ∧ (n ≤ -1 → argStep n = π) ∧ argStep (-n) = π - argStep n
  form_contDiffOn : ContDiffOn ℝ ∞ argOneForm adaptedDomain
  form_comp_reflection : ∀ x v, argOneForm (negPlaneInvolution x) (negPlaneInvolution v) = argOneForm x v
  form_comp_shift : ∀ a b x, argOneForm (angleShift a b x) = argOneForm x
  form_apply_single_eq_zero : ∀ x, argOneForm x (EuclideanSpace.single 1 1) = 0 ∧ argOneForm x (EuclideanSpace.single 3 1) = 0
  fderiv_arg_sub_correction_eq_form : ∀ z₀ x, evenCoordsToComplex x / z₀ ∈ Complex.slitPlane →
    IsSmoothNear (fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)) x ∧
    fderiv ℝ (fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)) x = argOneForm x
  form_eq_fderiv_step_of_three_lt_norm : ∀ x, 3 < ‖evenCoordsToComplex x‖ → (0 < x 2 → argOneForm x = fderiv ℝ (fun y : RealFourSpace => argStep (y 0)) x) ∧
    (x 2 < 0 → argOneForm x = -fderiv ℝ (fun y : RealFourSpace => argStep (y 0)) x) ∧ (1 < |x 0| → argOneForm x = 0)
  exists_bound_iteratedFDeriv_argOneForm : ∀ j : ℕ, ∃ C, ∀ x, invTubeRadius / 10 ≤ ‖evenCoordsToComplex x‖ → ‖iteratedFDeriv ℝ j argOneForm x‖ ≤ C

def AdaptedChartFrameProperties : Prop := ∀ k : ℤ,
  (∀ x ∈ adaptedDomain, (modelCoordDeriv k x).IsInvertible ∧ (modelCoordDeriv k x).det = (fderiv ℝ modelCoordinate (evenCoordsToComplex x)).det ∧
    ∀ z₀, evenCoordsToComplex x / z₀ ∈ Complex.slitPlane → IsSmoothNear (modelCoord k z₀) x ∧ fderiv ℝ (modelCoord k z₀) x = modelCoordDeriv k x) ∧
  ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => adaptedFrame k z.1.1 z.1.2 z.2) ((Ioi 0 ×ˢ Ioi 0) ×ˢ adaptedDomain) ∧
  ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × RealFourSpace => fillingFrame z.1.1 z.1.2 z.2) ((Ioi 0 ×ˢ Ioi 0) ×ˢ univ) ∧ IsOpen adaptedDomain ∧ IsOpen fillingDomain ∧
  ∀ l ε : ℝ, 0 < l → 0 < ε → (adaptedFrame k l ε).IsSmoothOn adaptedDomain ∧ (fillingFrame l ε).IsSmoothOn univ ∧ (scaledModelFrame l ε).IsSmoothOn adaptedDomain ∧
    (∀ y, (fillingFrame l ε).volumeDensity y = 9 / 4 * l * ε) ∧ ∀ x ∈ adaptedDomain, (adaptedFrame k l ε).volumeDensity x = l * ε * volumeDensity (evenCoordsToComplex x) ∧
    (∀ z₀, evenCoordsToComplex x / z₀ ∈ Complex.slitPlane → CarriesFrameFunctionAt (adaptedFrame k l ε) (scaledModelFrame l ε) 0 0 (modelCoord k z₀) 1 x ∧
      TubeModelGeometry.frameChange (adaptedFrame k l ε) (scaledModelFrame l ε) (modelCoord k z₀) x = 1) ∧
    CarriesFrameFunctionAt (adaptedFrame k l ε) (adaptedFrame k l ε) 0 0 negPlaneInvolution (-1) x ∧ ∀ a b, CarriesFrameFunctionAt (adaptedFrame k l ε) (adaptedFrame k l ε) 0 0 (angleShift a b) 1 x

def FarZonePotentialFrame : Prop := ∀ (k : ℤ) (l ε : ℝ), 0 < l → 0 < ε →
  (IsOpen (potentialDomain l ε) ∧ ContDiffOn ℝ ∞ (logCosPotential l ε) (potentialDomain l ε) ∧ ∀ w ∈ potentialDomain l ε, complexSecondDeriv (logCosPotential l ε) w ∈ posDefComplexLinearOperators ∧
    potentialLogVolume (logCosPotential l ε) w = 0 ∧ ∀ v i, potentialFrame (logCosPotential l ε) w v i =
      ![Real.cos (l * w 0) / l, Real.cos (l * w 0) / l, Real.cos (ε * w 2) / ε, Real.cos (ε * w 2) / ε] i * v i) ∧
  (∀ c x, holomorphicCoord l ε c x ∈ potentialDomain l ε) ∧
  ∀ x, 1 < ‖evenCoordsToComplex x‖ → volumeDensity (evenCoordsToComplex x) = Real.cosh (x 0) * Real.cosh (x 2) ∧ (adaptedFrame k l ε).IsApproxParallelComplexStructureAt 0 0 x ∧
    (∀ c : RealFourSpace → ℝ, IsSmoothNear c x → (∀ᶠ y in 𝓝 x, fderiv ℝ c y = (2 * k / 3 : ℝ) • argOneForm y) →
      CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε)) (holomorphicCoord l ε c) 1 x) ∧
    (3 < ‖evenCoordsToComplex x‖ → (0 < x 2 → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε))
        (holomorphicCoord l ε fun y => 2 * k / 3 * argStep (y 0)) 1 x) ∧
      (x 2 < 0 → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε))
        (holomorphicCoord l ε fun y => -(2 * k / 3 * argStep (y 0))) 1 x) ∧
      (1 < |x 0| → CarriesFrameFunctionAt (adaptedFrame k l ε) (potentialFrame (logCosPotential l ε)) 0 (potentialLogVolume (logCosPotential l ε)) (holomorphicCoord l ε 0) 1 x))

def TubeAndFillingCharts : Prop :=
  (∀ x, IsLocalDiffeomorphAt (𝓡 4) modelWithCornersTorusComplex ∞ adaptedChartMap x) ∧
  (∀ p : CircleProdCircle × ℂ, ∃ x, adaptedChartMap x = p ∧ x 1 ∈ Ico 0 (2 * π) ∧ x 3 ∈ Ico 0 (2 * π)) ∧
  (∀ x, adaptedChartMap (negPlaneInvolution x) = ((adaptedChartMap x).1, -(adaptedChartMap x).2) ∧ branchedCoverMap (negPlaneInvolution x) = branchedCoverMap x ∧ ‖(adaptedChartMap x).2‖ = ‖evenCoordsToComplex x‖ / invTubeRadius) ∧
  (∀ x x', adaptedChartMap x = adaptedChartMap x' ↔ ∃ a b : ℤ, x' = angleShift (a * (2 * π)) (b * (2 * π)) x) ∧
  (∀ x x', branchedCoverMap x = branchedCoverMap x' ↔ adaptedChartMap x' = adaptedChartMap x ∨ adaptedChartMap x' = adaptedChartMap (negPlaneInvolution x)) ∧
  ∀ k : ℤ, k = 1 ∨ k = -1 → (gluingMatrix k).det = 1 ∧ (∀ y, IsLocalDiffeomorphAt (𝓡 4) modelWithCornersTorusComplex ∞ (fillingChartMap k) y) ∧
    (∀ p : CircleProdCircle × ℂ, ∃ y, fillingChartMap k y = p ∧ y 1 ∈ Ico 0 (2 * π) ∧ y 3 ∈ Ico 0 (2 * π)) ∧
    (∀ y, ‖(fillingChartMap k y).2‖ = ‖evenCoordsToComplex y‖ / (4 * invTubeRadius ^ 2)) ∧
    (∀ y y', fillingChartMap k y = fillingChartMap k y' ↔ ∃ a b : ℤ, y' = fillingDeckTransformation k a b y) ∧
    (∀ l ε, 0 < l → 0 < ε → ∀ a b y, IsSmoothNear (fillingDeckTransformation k a b) y ∧ IsOrientedOrthogonalNormalizingIf (TubeModelGeometry.frameChange (fillingFrame l ε) (fillingFrame l ε) (fillingDeckTransformation k a b) y) False) ∧
    ∀ y, evenCoordsToComplex y ≠ 0 → ∃ x ∈ adaptedDomain, fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x ∧ 4 * ‖evenCoordsToComplex x‖ ^ 2 = ‖evenCoordsToComplex y‖

def FillingChartIsometricToAdaptedChart : Prop := ∀ k : ℤ, k = 1 ∨ k = -1 → ∀ y, evenCoordsToComplex y ≠ 0 → ‖evenCoordsToComplex y‖ < 1 / 16 → ∀ x,
  fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x → ∃ φ : RealFourSpace → RealFourSpace, φ y = x ∧ IsSmoothNear φ y ∧
    (∀ᶠ y' in 𝓝 y, fillingGluingMap (gluingMatrix k) (fillingChartMap k y') = branchedCoverMap (φ y')) ∧
    ∀ l ε, 0 < l → 0 < ε → ∀ᶠ y' in 𝓝 y, IsOrientedOrthogonalNormalizingIf (TubeModelGeometry.frameChange (fillingFrame l ε) (adaptedFrame k l ε) φ y') False

def AdaptedChartQuasiCharts : Prop := ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℤ) (l ε : ℝ), k = 1 ∨ k = -1 → 0 < l → 0 < ε →
  ∀ {κ : Type} (g : κ → ℂ → ℝ), (∀ a, HasBoundedDerivs K (g a)) →
  ∀ x, invTubeRadius / 4 ≤ ‖evenCoordsToComplex x‖ → HasBoundedChartWithMultiplicity branchedCoverMap {y | evenCoordsToComplex y ≠ 0 ∧ ‖evenCoordsToComplex y - evenCoordsToComplex x‖ < invTubeRadius / 10} (adaptedFrame k l ε) 0
    (fun a y => g a (evenCoordsToComplex y)) True x C (if 1 < ‖evenCoordsToComplex x‖ then 0 else C)
    ((1 + (l * Real.cosh (x 0))⁻¹) * (1 + (ε * Real.cosh (x 2))⁻¹))
def FillingChartQuasiCharts : Prop := ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℤ) (l ε : ℝ), k = 1 ∨ k = -1 → 0 < l → 0 < ε →
  ∀ {κ : Type} (g : κ → ℂ → ℝ), (∀ a, HasBoundedDerivs K (g a)) →
  ∀ y, HasBoundedChartWithMultiplicity (fillingChartMap k) {y' | ‖evenCoordsToComplex y' - evenCoordsToComplex y‖ < invTubeRadius ^ 2 / 10} (fillingFrame l ε) 0
    (fun a y => g a (evenCoordsToComplex y)) False y C 1 ((1 + l⁻¹) * (1 + ε⁻¹))
def CutoffCoordinateBounds : Prop := (∃ K, HasBoundedDerivs K innerCutoff ∧ HasBoundedDerivs K outerCutoff ∧ HasBoundedDerivs K Complex.re ∧ HasBoundedDerivs K Complex.im) ∧
  (∀ z, innerCutoff (-z) = innerCutoff z ∧ outerCutoff (-z) = outerCutoff z ∧ 0 ≤ innerCutoff z ∧ innerCutoff z ≤ 1 ∧ 0 ≤ outerCutoff z ∧ outerCutoff z ≤ 1 ∧
    (‖z‖ ≤ 11 / 10 → innerCutoff z = 0) ∧ (19 / 10 ≤ ‖z‖ → innerCutoff z = 1) ∧
    (‖z‖ ≤ 16 / 5 → outerCutoff z = 0) ∧ (4 ≤ ‖z‖ → outerCutoff z = 1)) ∧
  (∀ T : ℝ → ℝ, ContDiff ℝ ∞ T → HasCompactSupport (deriv T) → (∀ r, r ≤ 1 → T r = T 0) →
    ∃ K, HasBoundedDerivs K fun z => T ‖z‖) ∧
  (∀ (k : ℤ) (l ε : ℝ) (g : ℂ → ℝ) (x : RealFourSpace), 0 < l → 0 < ε → 1 ≤ ‖evenCoordsToComplex x‖ → DifferentiableAt ℝ g (evenCoordsToComplex x) →
    ‖covariantDeriv (adaptedFrame k l ε) (0 : Connection ℝ) (fun y => g (evenCoordsToComplex y)) x‖ = ‖fderiv ℝ g (evenCoordsToComplex x)‖) ∧
  ∀ {κ Y : Type} (p : RealFourSpace → Y) U U' e f (Λ : κ → RealFourSpace → ℝ) nj u C ε m, U ⊆ U' → HasBoundedChartWithMultiplicity p U e f Λ nj u C ε m →
    HasBoundedChartWithMultiplicity p U' e f Λ nj u C ε m ∧ IsQuasiChart U' e f Λ nj u C ε m

def VolumeBounds : Prop := (∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ (∀ z, z ≠ 0 → ‖z‖ ≤ R → 0 ≤ volumeDensity z ∧ volumeDensity z ≤ C) ∧
    MeasurableSet (adaptedFundamentalDomain R) ∧ ∀ (k : ℤ) (l ε : ℝ), 0 < l → 0 < ε →
    ∫⁻ x in adaptedFundamentalDomain R, ENNReal.ofReal ((adaptedFrame k l ε).volumeDensity x) ≤ ENNReal.ofReal (C * l * ε)) ∧
  MeasurableSet fillingFundamentalDomain ∧ ∀ l ε : ℝ, 0 < l → 0 < ε →
    ∫⁻ y in fillingFundamentalDomain, ENNReal.ofReal ((fillingFrame l ε).volumeDensity y) ≤ ENNReal.ofReal (10 * l * ε)
end TubeModelGeometry
end MonopoleEquations
