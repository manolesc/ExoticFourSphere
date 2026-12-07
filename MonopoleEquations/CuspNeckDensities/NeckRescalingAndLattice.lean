import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
import MonopoleEquations.NeckMetricEstimates.HolomorphicAdaptedCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing

structure IsSmoothDiffeomorphFamily {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (W : Set E) (f g : E → A → A) : Prop where
  contDiffOn_map : ContDiffOn ℝ ∞ (fun q : E × A => f q.1 q.2) (W ×ˢ univ)
  contDiffOn_inv : ContDiffOn ℝ ∞ (fun q : E × A => g q.1 q.2) (W ×ˢ univ)
  left_inv : ∀ p ∈ W, ∀ x, g p (f p x) = x
  right_inv : ∀ p ∈ W, ∀ x, f p (g p x) = x
def positiveQuadrant : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}

section
variable (G Gi : ℝ → ℝ)
def lineNeckRescale (A A' x : ℝ) : ℝ := if x ≤ 0 then x else if A ≤ x then x - A + A' else neckRescale G Gi A A' x
def periodicNeckRescale (A A' s : ℝ) : ℝ := ⌊s / A⌋ * A' + lineNeckRescale G Gi A A' (s - ⌊s / A⌋ * A)
def radialNeckMap (l l' : ℝ) (ζ : ℂ) : ℂ := ζ * Real.exp (-logNorm ζ - lineNeckRescale G Gi (2 * l) (2 * l') (-logNorm ζ))
def stripNeckRescale (l l' : ℝ) (z : ℂ) : ℂ := periodicNeckRescale G Gi l l' z.re + z.im * I
end

def NeckRescalingFamilyProperties : Prop := ∀ G Gi, IsNeckCoordinate G Gi →
  IsSmoothDiffeomorphFamily positiveQuadrant (fun p => lineNeckRescale G Gi p.1 p.2) (fun p => lineNeckRescale G Gi p.2 p.1) ∧
  IsSmoothDiffeomorphFamily positiveQuadrant (fun p => periodicNeckRescale G Gi p.1 p.2) (fun p => periodicNeckRescale G Gi p.2 p.1) ∧
  IsSmoothDiffeomorphFamily positiveQuadrant (fun p => radialNeckMap G Gi p.1 p.2) (fun p => radialNeckMap G Gi p.2 p.1) ∧
  IsSmoothDiffeomorphFamily positiveQuadrant (fun p => stripNeckRescale G Gi p.1 p.2) (fun p => stripNeckRescale G Gi p.2 p.1) ∧
  ∀ A A', 0 < A → 0 < A' →
    (∀ A'', 0 < A'' → (∀ x, lineNeckRescale G Gi A' A'' (lineNeckRescale G Gi A A' x) = lineNeckRescale G Gi A A'' x ∧
      periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' x) = periodicNeckRescale G Gi A A'' x) ∧
      ∀ ζ, radialNeckMap G Gi A' A'' (radialNeckMap G Gi A A' ζ) = radialNeckMap G Gi A A'' ζ) ∧
    (∀ x, lineNeckRescale G Gi A A x = x ∧ periodicNeckRescale G Gi A A x = x ∧ 0 < deriv (lineNeckRescale G Gi A A') x ∧
      0 < deriv (periodicNeckRescale G Gi A A') x ∧ lineNeckRescale G Gi A A' (A - x) = A' - lineNeckRescale G Gi A A' x ∧
      periodicNeckRescale G Gi A A' (-x) = -periodicNeckRescale G Gi A A' x ∧ (∀ j : ℤ, periodicNeckRescale G Gi A A' (x + j * A) = periodicNeckRescale G Gi A A' x + j * A') ∧
      (x ≤ min A A' / 4 → lineNeckRescale G Gi A A' x = x) ∧ (A - min A A' / 4 ≤ x → lineNeckRescale G Gi A A' x = x - A + A') ∧
      (-(min A A' / 4) ≤ x → x ≤ A + min A A' / 4 → periodicNeckRescale G Gi A A' x = lineNeckRescale G Gi A A' x) ∧
      (A' ≤ A → 0 ≤ x → x ≤ A → |lineNeckRescale G Gi A A' x / A' - 1 / 2| ≤ |x / A - 1 / 2|)) ∧
    ∀ ζ, radialNeckMap G Gi A A ζ = ζ ∧ radialNeckMap G Gi A A' (-conj ζ) = -conj (radialNeckMap G Gi A A' ζ) ∧
      radialNeckMap G Gi A A' (-ζ) = -radialNeckMap G Gi A A' ζ ∧
      (ζ ≠ 0 → radialNeckMap G Gi A A' ζ ≠ 0 ∧ -logNorm (radialNeckMap G Gi A A' ζ) = lineNeckRescale G Gi (2 * A) (2 * A') (-logNorm ζ) ∧
        unitVector (radialNeckMap G Gi A A' ζ) = unitVector ζ) ∧
      (Real.exp (-(min A A' / 2)) ≤ ‖ζ‖ → radialNeckMap G Gi A A' ζ = ζ) ∧
      (‖ζ‖ ≤ Real.exp (-(2 * A) + min A A' / 2) → radialNeckMap G Gi A A' ζ = ζ * Real.exp (2 * A - 2 * A'))

def twistCoordinate (η : ℂ) : ℂ := (2 * η - 1) / (2 * η + 1)
def bubbleTwist (bt : ℝ → ℝ) (a : ℝ) (η : ℂ) : ℂ :=
  if 2 * η + 1 = 0 then η else
    (1 + twistCoordinate η * exp ((a * bt (logNorm (twistCoordinate η)) : ℝ) * I)) / (2 * (1 - twistCoordinate η * exp ((a * bt (logNorm (twistCoordinate η)) : ℝ) * I)))
def scaledBubbleTwist (bt : ℝ → ℝ) (l a : ℝ) (ζ : ℂ) : ℂ := Real.exp (-(2 * l)) * bubbleTwist bt a (Real.exp (2 * l) * ζ)

def BubbleTwistProperties : Prop := ∀ t : TwistFunctions, IsSmoothDiffeomorphFamily univ (bubbleTwist t.radialTwist) (fun a => bubbleTwist t.radialTwist (-a)) ∧
  IsSmoothDiffeomorphFamily univ (fun p : ℝ × ℝ => scaledBubbleTwist t.radialTwist p.1 p.2) (fun p => scaledBubbleTwist t.radialTwist p.1 (-p.2)) ∧
  ∀ a η, bubbleTwist t.radialTwist 0 η = η ∧ (|logNorm (twistCoordinate η)| ≤ 1 → bubbleTwist t.radialTwist a η = η) ∧ (3 ≤ ‖η‖ → bubbleTwist t.radialTwist a η = η) ∧
    (‖η‖ < 3 → ‖bubbleTwist t.radialTwist a η‖ < 3) ∧ (2 * bubbleTwist t.radialTwist a η + 1 = 0 ↔ 2 * η + 1 = 0) ∧
    (2 * bubbleTwist t.radialTwist a η - 1 = 0 ↔ 2 * η - 1 = 0) ∧
    twistCoordinate (bubbleTwist t.radialTwist a η) = twistCoordinate η * exp ((a * t.radialTwist (logNorm (twistCoordinate η)) : ℝ) * I)

def twoArtanhHalf (ζ : ℂ) : ℂ := Complex.log ((2 + ζ) / (2 - ζ))
def rectangularLatticePoint (l : ℝ) (j k : ℤ) : ℂ := j * l + k * (2 * π * I)
def realLatticeIndex (l : ℝ) (z : ℂ) : ℤ := round (z.re / l)
def imagLatticeIndex (z : ℂ) : ℤ := round (z.im / (2 * π))
def latticeReduce (l : ℝ) (z : ℂ) : ℂ := z - rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z)
def latticeTransplant (l : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if ‖latticeReduce l z‖ < 1 / 2 then rectangularLatticePoint l (realLatticeIndex l z) (imagLatticeIndex z) + twoArtanhHalf (f (localCoordAtOne (exp (latticeReduce l z)))) else z

structure TwoArtanhHalfProperties : Prop where
  twoArtanhHalf_localCoord_exp : ∀ z : ℂ, ‖z‖ < 3 → twoArtanhHalf (localCoordAtOne (exp z)) = z ∧ AnalyticAt ℂ (fun y => localCoordAtOne (exp y)) z ∧
    deriv (fun y => localCoordAtOne (exp y)) z ≠ 0
  localCoord_exp_twoArtanhHalf : ∀ ζ : ℂ, ‖ζ‖ < 2 → localCoordAtOne (exp (twoArtanhHalf ζ)) = ζ ∧ AnalyticAt ℂ twoArtanhHalf ζ ∧ deriv twoArtanhHalf ζ = 4 / (4 - ζ ^ 2)
  norm_localCoord_exp_bounds : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z‖ / 2 ≤ ‖localCoordAtOne (exp z)‖ ∧ ‖localCoordAtOne (exp z)‖ ≤ 3 / 2 * ‖z‖
  norm_twoArtanhHalf_bounds : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖ζ‖ / 2 ≤ ‖twoArtanhHalf ζ‖ ∧ ‖twoArtanhHalf ζ‖ ≤ 3 / 2 * ‖ζ‖
  localCoord_exp_neg_and_conj : ∀ z : ℂ, localCoordAtOne (exp (-z)) = -localCoordAtOne (exp z) ∧ localCoordAtOne (exp (conj z)) = conj (localCoordAtOne (exp z))
  map_neg_map_conj_re_pos_iff : ∀ ζ : ℂ, ‖ζ‖ < 2 → twoArtanhHalf (-ζ) = -twoArtanhHalf ζ ∧ twoArtanhHalf (conj ζ) = conj (twoArtanhHalf ζ) ∧ (0 < ζ.re ↔ 0 < (twoArtanhHalf ζ).re)
  exists_pos_le_norm_localCoordAtOne_exp : ∃ c > 0, ∀ z : ℂ, |z.im| ≤ π → 1 / 10 ≤ ‖z‖ → exp z ≠ -1 → c ≤ ‖localCoordAtOne (exp z)‖
  abs_re_le_abs_im_le_reduce : ∀ l : ℝ, 4 ≤ l → ∀ z : ℂ, |(latticeReduce l z).re| ≤ l / 2 ∧ |(latticeReduce l z).im| ≤ π ∧ ∀ j k : ℤ,
    realLatticeIndex l (z + rectangularLatticePoint l j k) = realLatticeIndex l z + j ∧ imagLatticeIndex (z + rectangularLatticePoint l j k) = imagLatticeIndex z + k ∧
    latticeReduce l (z + rectangularLatticePoint l j k) = SurfaceDegenerationHypotheses.latticeReduce l z ∧ (‖z - rectangularLatticePoint l j k‖ < 2 → realLatticeIndex l z = j ∧ imagLatticeIndex z = k)

def LatticeTransplantSmoothFamily : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E) (l : E → ℝ)
    (f g : E → ℂ → ℂ), IsOpen W → ContDiffOn ℝ ∞ l W → (∀ p ∈ W, 4 ≤ l p) → IsSmoothDiffeomorphFamily W f g →
    (∀ p ∈ W, ∀ ζ : ℂ, 1 / 20 ≤ ‖ζ‖ → f p ζ = ζ) →
  IsSmoothDiffeomorphFamily W (fun p => latticeTransplant (l p) (f p)) (fun p => latticeTransplant (l p) (g p)) ∧ ∀ p ∈ W, ∀ z,
    (∀ j k, latticeTransplant (l p) (f p) (z + rectangularLatticePoint (l p) j k) = latticeTransplant (l p) (f p) z + rectangularLatticePoint (l p) j k) ∧
    (∀ j k, ‖z - rectangularLatticePoint (l p) j k‖ < 1 → latticeTransplant (l p) (f p) z = rectangularLatticePoint (l p) j k + twoArtanhHalf (f p (localCoordAtOne (exp (z - rectangularLatticePoint (l p) j k)))) ∧
      ‖latticeTransplant (l p) (f p) z - rectangularLatticePoint (l p) j k‖ < 1) ∧
    (1 / 10 ≤ ‖latticeReduce (l p) z‖ → latticeTransplant (l p) (f p) z = z) ∧
    (‖latticeReduce (l p) z‖ < 1 / 10 → ‖latticeReduce (l p) (latticeTransplant (l p) (f p) z)‖ < 1 / 10)

def horizontalShear (gam : ℝ → ℝ) (a : ℝ) (z : ℂ) : ℂ := z + (a * gam z.im : ℝ)
def centeredRemainder (P₀ u : ℝ) : ℝ := u - P₀ * round (u / P₀)
def collarStretch (s₀ A B u : ℝ) : ℝ := (1 - smoothStep (4 * |u| / s₀ - 1)) * (A / π * TubeModelGeometry.arctanSinh (48 * u / s₀)) +
  smoothStep (4 * |u| / s₀ - 1) * (u + SignType.sign u * (B / 2))
def periodicCollarStretch (s₀ P₀ s b B u : ℝ) : ℝ := (1 - b) * u +
  b * (round (u / P₀) * (P₀ + B) + collarStretch s₀ (P₀ + B + 2 * s) B (centeredRemainder P₀ u))
def quasiPeriodicStep (s₀ P₀ u : ℝ) : ℝ := round (u / P₀) + smoothStep ((48 * centeredRemainder P₀ u / s₀ + 1) / 2)

def IsSmoothDiffeoFamily {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (W : Set E) (f : E → A → A) : Prop := ∃ g, IsSmoothDiffeomorphFamily W f g

def CollarStretchFamilyProperties : Prop := ∀ s₀ P₀ s : ℝ, 0 < s₀ → s₀ ≤ 1 → 4 ≤ P₀ → 0 < s → ∃ B₁ : ℝ, 0 < B₁ ∧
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

def SmoothDiffeoFamilyClosure : Prop := ∀ {E E' A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup A] [NormedSpace ℝ A] (W : Set E) (f g f' g' : E → A → A),
  (IsSmoothDiffeomorphFamily W f g → IsSmoothDiffeomorphFamily W f' g' → IsSmoothDiffeomorphFamily W (fun p => f' p ∘ f p) fun p => g p ∘ g' p) ∧ (IsSmoothDiffeomorphFamily W f g → IsSmoothDiffeomorphFamily W g f) ∧
  (∀ (W' : Set E') (c : E' → E), ContDiffOn ℝ ∞ c W' → MapsTo c W' W → IsSmoothDiffeomorphFamily W f g → IsSmoothDiffeomorphFamily W' (f ∘ c) (g ∘ c)) ∧
  (IsOpen W → IsSmoothDiffeomorphFamily W f g → ∀ p ∈ W, ContDiff ℝ ∞ (f p) ∧ Function.Bijective (f p) ∧
    (∀ x, IsSmoothNear (fun q : E × A => f q.1 q.2) (p, x) ∧ (fderiv ℝ (g p) (f p x)).comp (fderiv ℝ (f p) x) =
      ContinuousLinearMap.id ℝ A ∧ (fderiv ℝ (f p) x).comp (fderiv ℝ (g p) (f p x)) = ContinuousLinearMap.id ℝ A) ∧
    ([Nonempty A] → g p = Function.invFun (f p)))
def SmoothDiffeoFamilyOfRealCoord : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E),
  (∀ f : E → ℝ → ℝ, IsSmoothDiffeoFamily W f → IsSmoothDiffeoFamily W fun p (z : ℂ) => (f p z.re : ℂ) + z.im * I) ∧
  (∀ h : E → ℝ → ℝ, ContDiffOn ℝ ∞ (fun q : E × ℝ => h q.1 q.2) (W ×ˢ univ) →
    IsSmoothDiffeoFamily W (fun p (z : ℂ) => z + (h p z.im : ℝ)) ∧ IsSmoothDiffeoFamily W fun p (z : ℂ) => z + (h p z.re : ℝ) * I)

end MonopoleEquations.SurfaceDegenerationHypotheses
