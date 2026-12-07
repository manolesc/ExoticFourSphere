import MonopoleEquations.GaugeRepresentations.UnitChargeBlocks
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

def ObstructionMapPerturbationStable : Prop := ∀ t : Fin 3 → ℝ, (∀ i, 0 < t i) → ∀ R₀ : ℝ, ∃ R ε : ℝ, R₀ ≤ R ∧ 0 < ε ∧
  (∀ p : RealFourComplexThree, R ≤ ‖p‖ →
    ‖t 0 • ((fun i x => if i = x then (1 : ℝ) else 0) : Fin 3 → Fin 3 → ℝ)‖ + 1 <
      ‖((fun i _ => t i * ‖p‖ ^ 2) : Fin 3 → Fin 3 → ℝ)‖) ∧
  ∀ F : RealFourComplexThree → Fin 3 → Fin 3 → ℝ,
    (∀ p ∈ Metric.closedBall (0 : RealFourComplexThree) R, DifferentiableAt ℝ F p ∧
      ‖F p - ((fun i _ => t i * ‖p‖ ^ 2) : Fin 3 → Fin 3 → ℝ)‖ < ε ∧
      ‖fderiv ℝ F p - fderiv ℝ
        (fun q : RealFourComplexThree => ((fun i _ => t i * ‖q‖ ^ 2) : Fin 3 → Fin 3 → ℝ)) p‖ < ε ∧
      ∀ p' ∈ {q : RealFourComplexThree | ∃ (s : ℝ) (z : ℂ), IsSign s ∧ ‖z‖ = 1 ∧ q = (s • p.1, z • p.2)},
        F p' = F p) →
    ∃ p₁ p₂ : RealFourComplexThree, ‖p₁‖ < R ∧ ‖p₂‖ < R ∧ p₁.1 ≠ 0 ∧ p₁.2 ≠ 0 ∧ p₂.1 ≠ 0 ∧ p₂.2 ≠ 0 ∧
      p₂ ∉ {q : RealFourComplexThree | ∃ (s : ℝ) (z : ℂ), IsSign s ∧ ‖z‖ = 1 ∧ q = (s • p₁.1, z • p₁.2)} ∧
      (∀ p ∈ Metric.closedBall (0 : RealFourComplexThree) R,
        F p = t 0 • ((fun i x => if i = x then (1 : ℝ) else 0) : Fin 3 → Fin 3 → ℝ) ↔
        p ∈ {q : RealFourComplexThree | ∃ (s : ℝ) (z : ℂ), IsSign s ∧ ‖z‖ = 1 ∧ q = (s • p₁.1, z • p₁.2)} ∨
        p ∈ {q : RealFourComplexThree | ∃ (s : ℝ) (z : ℂ), IsSign s ∧ ‖z‖ = 1 ∧ q = (s • p₂.1, z • p₂.2)}) ∧
      Function.Bijective (((fderiv ℝ F p₁).prod
        (fderiv ℝ (fun p' : RealFourComplexThree => ∑ k, (p'.2 k * star (Complex.I * p₁.2 k)).re) p₁)
          : RealFourComplexThree →L[ℝ] MatrixThreeProdReal)) ∧
      Function.Bijective (((fderiv ℝ F p₂).prod
        (fderiv ℝ (fun p' : RealFourComplexThree => ∑ k, (p'.2 k * star (Complex.I * p₂.2 k)).re) p₂)
          : RealFourComplexThree →L[ℝ] MatrixThreeProdReal)) ∧
      ∃ T : RealFourComplexThree →L[ℝ] RealFourComplexThree,
        ((fderiv ℝ F p₂).prod
          (fderiv ℝ (fun p' : RealFourComplexThree => ∑ k, (p'.2 k * star (Complex.I * p₂.2 k)).re) p₂)
            : RealFourComplexThree →L[ℝ] MatrixThreeProdReal) =
        ((fderiv ℝ F p₁).prod
          (fderiv ℝ (fun p' : RealFourComplexThree => ∑ k, (p'.2 k * star (Complex.I * p₁.2 k)).re) p₁)
            : RealFourComplexThree →L[ℝ] MatrixThreeProdReal) ∘L T ∧ 0 < T.det

def bifundamentalWeightOperator : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) :=
  bifundamentalTrifundamentalRep.quaternionMul (imaginaryUnits 0) * bifundamentalTrifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inl (0, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (1, 0)) + InfinitesimalGaugeAlgebra.basisVector (.inl (2, 0)))

def rightMulStarMatrix (g : ℍ) : Matrix (Fin 2) (Fin 2) ℂ := !![star (quaternionComplexCoords g 0), star (quaternionComplexCoords g 1); -quaternionComplexCoords g 1, quaternionComplexCoords g 0]

def complexSymplecticMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def trifundamentalTensor (A : Fin 4 → ℍ) (a b c : Fin 2) : ℂ := ∑ m, quaternionComplexCoords (A m) a * (rightMulStarMatrix (quaternionBasis m) * complexSymplecticMatrix) b c

def ComplexCoordsEquivarianceIdentities : Prop :=
  (∀ c g : ℍ, quaternionComplexCoords (c * star g) = (rightMulStarMatrix g).mulVec (quaternionComplexCoords c)) ∧ (∀ g h, rightMulStarMatrix (g * h) = rightMulStarMatrix g * rightMulStarMatrix h) ∧
  (∀ g, rightMulStarMatrix (star g) = (rightMulStarMatrix g).conjTranspose ∧ (rightMulStarMatrix g).det = (‖g‖ ^ 2 : ℝ)) ∧
  (∀ c : ℍ, quaternionComplexCoords (imaginaryUnits 0 * c) = Complex.I • quaternionComplexCoords c ∧ quaternionComplexCoords (imaginaryUnits 1 * c) = -complexSymplecticMatrix.mulVec (star (quaternionComplexCoords c))) ∧
  (∀ g y y', complexSymmetricMoment ((rightMulStarMatrix g).mulVec y) ((rightMulStarMatrix g).mulVec y') = fun k => ∑ l, (conjImMatrix g k l : ℂ) * complexSymmetricMoment y y' l) ∧
  (∀ y y' w w', complexSymmetricMoment y y' ⬝ᵥ complexSymmetricMoment w w' = complexSymplecticForm y w * complexSymplecticForm y' w' + complexSymplecticForm y w' * complexSymplecticForm y' w) ∧
  (∀ n : Fin 3 → ℂ, n ⬝ᵥ n = 0 → ∃ y, n = complexSymmetricMoment y y) ∧
  (∀ (g₁ g₂ g₃ : ℍ) (A : QuaternionInnerProductSpace (Fin 4)) a b c, trifundamentalTensor (fun m => QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix g₁ g₂ g₃) A m) a b c =
    ∑ x, ∑ y, ∑ z, rightMulStarMatrix g₁ a x * rightMulStarMatrix g₂ b y * rightMulStarMatrix g₃ c z * trifundamentalTensor (fun m => A m) x y z) ∧
  (∀ (g₁ g₂ : ℍ) (z : ℂ) (R : QuaternionInnerProductSpace BifundamentalIndex) a k,
    bifundamentalPositiveCharge (fun i => QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix g₁ g₂ z) R i) a k = z * ∑ x, ∑ l, rightMulStarMatrix g₁ a x * conjImMatrix g₂ k l * bifundamentalPositiveCharge (fun i => R i) x l ∧
    bifundamentalNegativeCharge (fun i => QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix g₁ g₂ z) R i) a k =
      star z * ∑ x, ∑ l, rightMulStarMatrix g₁ a x * conjImMatrix g₂ k l * bifundamentalNegativeCharge (fun i => R i) x l)

end MonopoleEquations
