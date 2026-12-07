import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

def diagonalFrame (h : Fin 4 → RealFourSpace → ℝ) : Frame := fun y => piLpCLM fun i => h i y • piLpProj ℝ i

def polarCoordFrame (a : ℝ) (f G : ℝ → ℝ) : Frame :=
  diagonalFrame ![fun _ => a⁻¹, fun y => (f (y 1))⁻¹, fun _ => 1, fun y => (G (y 2))⁻¹]

def cartesianCoordFrame (a : ℝ) (f g : ℝ → ℝ) : Frame := fun y =>
  let ρ := y 2 ^ 2 + y 3 ^ 2
  let m := (1 - (g ρ)⁻¹) / ρ
  piLpCLM ![a⁻¹ • piLpProj ℝ 0, (f (y 1))⁻¹ • piLpProj ℝ 1,
    (g ρ)⁻¹ • piLpProj ℝ 2 + (m * y 2) • (y 2 • piLpProj ℝ 2 + y 3 • piLpProj ℝ 3),
    (g ρ)⁻¹ • piLpProj ℝ 3 + (m * y 3) • (y 2 • piLpProj ℝ 2 + y 3 • piLpProj ℝ 3)]

structure DiagonalFrameIdentities : Prop where
  isSmoothOn_diagonalFrame : ∀ {h : Fin 4 → RealFourSpace → ℝ} {U : Set RealFourSpace}, IsOpen U → (∀ i, ContDiffOn ℝ ∞ (h i) U) →
    (∀ i, ∀ x ∈ U, h i x ≠ 0) → (diagonalFrame h).IsSmoothOn U
  directionalDeriv_diagonalFrame : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (h : Fin 4 → RealFourSpace → ℝ) (u : RealFourSpace → A) x i,
    (diagonalFrame h).directionalDeriv i u x = h i x • fderiv ℝ u x (EuclideanSpace.single i 1)
  volumeDensity_diagonalFrame : ∀ (h : Fin 4 → RealFourSpace → ℝ) x, (diagonalFrame h).volumeDensity x = |∏ i, h i x|⁻¹
  structureCoeff_connectionCoeff_eq : ∀ {h : Fin 4 → RealFourSpace → ℝ} {x}, (∀ i, DifferentiableAt ℝ (h i) x) → (∀ i, h i x ≠ 0) → ∀ i j k,
    (diagonalFrame h).structureCoeff i j k x = (if j = k then (diagonalFrame h).directionalDeriv i (h j) x / h j x else 0) -
      (if i = k then (diagonalFrame h).directionalDeriv j (h i) x / h i x else 0) ∧
    (diagonalFrame h).connectionCoeff i j k x = (if i = j then (diagonalFrame h).directionalDeriv k (h i) x / h i x else 0) -
      if i = k then (diagonalFrame h).directionalDeriv j (h i) x / h i x else 0
  coeff_curvature_eq_zero_of_separated : ∀ {f : Fin 4 → ℝ → ℝ} {U : Set RealFourSpace}, IsOpen U →
    (∀ i, ∀ x ∈ U, DifferentiableAt ℝ (f i) (x i) ∧ f i (x i) ≠ 0) → ∀ x ∈ U,
    (∀ i j k, (diagonalFrame fun i y => f i (y i)).structureCoeff i j k x = 0 ∧
      (diagonalFrame fun i y => f i (y i)).connectionCoeff i j k x = 0) ∧
    (∀ i, (diagonalFrame fun i y => f i (y i)).selfDualConnectionForm x i = 0 ∧
      (diagonalFrame fun i y => f i (y i)).antiSelfDualConnectionForm x i = 0) ∧
    ∀ i j k l, (diagonalFrame fun i y => f i (y i)).curvatureTensor x i j k l = 0
  isTransition_of_constantFrameRotation : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {p q : ℍ}, e.IsSmoothOn U → ‖p‖ = 1 → ‖q‖ = 1 →
    IsTransition (r := r) (s := s) (fun y => e y ∘L leftRightMulCLM p q) U e U id fun _ => (star p, star q, 1)
  isTransition_of_linearIsometryTranslation : ∀ {r s : ℕ} {e : Frame} {U : Set RealFourSpace} (L : RealFourSpace ≃L[ℝ] RealFourSpace) (z : RealFourSpace), e.IsSmoothOn U →
    IsTransition (r := r) (s := s) (fun y => (L.symm : RealFourSpace →L[ℝ] RealFourSpace) ∘L e (z + L y))
      ((fun y => z + L y) ⁻¹' U) e U (fun y => z + L y) fun _ => 1

def selfDualPartWithIndex {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (m : Fin 4) (F : CotangentTensor (CotangentTensor W)) :
    SelfDualTensor W := WithLp.toLp 2 fun a => ∑ j, selfDualFormCoeff a m j • F m j

end MonopoleEquations
