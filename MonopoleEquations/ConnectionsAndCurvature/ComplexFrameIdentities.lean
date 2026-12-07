import MonopoleEquations.ConnectionsAndCurvature.WedgeProductComplexForms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations

def realFourSpaceComplexCoords (y : RealFourSpace) (m : Fin 2) : ℂ := ![⟨y 0, y 1⟩, ⟨y 2, y 3⟩] m

def complexDet (L : RealFourSpace →L[ℝ] RealFourSpace) : ℂ :=
  realFourSpaceComplexCoords (L (EuclideanSpace.single 0 1)) 0 * realFourSpaceComplexCoords (L (EuclideanSpace.single 2 1)) 1 -
    realFourSpaceComplexCoords (L (EuclideanSpace.single 0 1)) 1 * realFourSpaceComplexCoords (L (EuclideanSpace.single 2 1)) 0

def IsComplexLinear (L : RealFourSpace →L[ℝ] RealFourSpace) : Prop := ∀ v, L (complexStructure v) = complexStructure (L v)

def IsComplexAntilinear (L : RealFourSpace →L[ℝ] RealFourSpace) : Prop := ∀ v, L (complexStructure v) = -complexStructure (L v)

def complexLinearPartSecondDeriv (u : RealFourSpace → ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM fun j => (1 / 2 : ℝ) • ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1) +
    (fderiv ℝ (fderiv ℝ u) x).flip (complexStructure (EuclideanSpace.single j 1)) ∘L leftRightMulCLM (imaginaryUnits 0) 1)

def Frame.IsOrthonormalFor (e : Frame) (G : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∀ v w, ⟪G x (e x v), e x w⟫ = ⟪v, w⟫

structure ComplexFrameIdentities : Prop where
  algebraic_identities : (∀ L, IsComplexLinear L → L.det = Complex.normSq (complexDet L)) ∧
    (∀ L L', IsComplexLinear L → IsComplexLinear L' → complexDet (L ∘L L') = complexDet L * complexDet L') ∧ (∀ L, IsComplexAntilinear L → 0 ≤ L.det) ∧
    (∀ v, complexStructure (complexStructure v) = -v) ∧ (∀ v w, ⟪complexStructure v, w⟫ = -⟪v, complexStructure w⟫) ∧ (∀ v, ‖complexStructure v‖ = ‖v‖) ∧
    (∀ y m, realFourSpaceComplexCoords (complexStructure y) m = Complex.I * realFourSpaceComplexCoords y m) ∧
    ∀ p q : ℍ, ‖p‖ = 1 → ‖q‖ = 1 → (IsComplexLinear (leftRightMulCLM p q) ↔ p.imJ = 0 ∧ p.imK = 0) ∧
      (IsComplexAntilinear (leftRightMulCLM p q) ↔ p.re = 0 ∧ p.imI = 0) ∧
      (IsComplexLinear (leftRightMulCLM p q) → complexDet (leftRightMulCLM p q) = (⟨p.re, p.imI⟩ : ℂ) ^ 2)
  connectionFormJKPart_norm_sq_eq_divergence : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → (∀ x ∈ U, IsComplexLinear (e x)) → ∀ x ∈ U,
    e.connectionFormJKPart x 1 = imaginaryUnits 0 * e.connectionFormJKPart x 0 ∧ e.connectionFormJKPart x 3 = imaginaryUnits 0 * e.connectionFormJKPart x 2 ∧
    8 * ‖e.connectionFormJKPart x‖ ^ 2 = ‖divergence e (Connection.cotangentTensor (0 : Connection ℝ) e) (fun _ => standardSymplecticForm) x‖ ^ 2
  hasParallelComplexStructureOn_iff_isClosedTwoFormOn : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → (∀ x ∈ U, IsComplexLinear (e x)) →
    (e.HasParallelComplexStructureOn U ↔ IsClosedTwoFormOn e 0 U fun _ => standardSymplecticForm)
  cyclic_covariantDeriv_symplecticForm_eq : ∀ {e : Frame} {U : Set RealFourSpace} {G : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}, e.IsSmoothOn U → (∀ x ∈ U, IsComplexLinear (e x)) →
    ContDiffOn ℝ ∞ G U → e.IsOrthonormalFor G U → ∀ x ∈ U, (∀ i j k,
    covariantDeriv e ((Connection.cotangentTensor (0 : Connection ℝ) e).cotangentTensor e) (fun _ => standardSymplecticForm) x i j k +
      covariantDeriv e ((Connection.cotangentTensor (0 : Connection ℝ) e).cotangentTensor e) (fun _ => standardSymplecticForm) x j k i +
      covariantDeriv e ((Connection.cotangentTensor (0 : Connection ℝ) e).cotangentTensor e) (fun _ => standardSymplecticForm) x k i j =
    ⟪fderiv ℝ G x (e.basisVector i x) (complexStructure (e.basisVector j x)), e.basisVector k x⟫ +
      ⟪fderiv ℝ G x (e.basisVector j x) (complexStructure (e.basisVector k x)), e.basisVector i x⟫ +
      ⟪fderiv ℝ G x (e.basisVector k x) (complexStructure (e.basisVector i x)), e.basisVector j x⟫) ∧
    ∀ δ, (∀ i j k, |⟪fderiv ℝ G x (e.basisVector i x) (complexStructure (e.basisVector j x)), e.basisVector k x⟫ +
      ⟪fderiv ℝ G x (e.basisVector j x) (complexStructure (e.basisVector k x)), e.basisVector i x⟫ +
      ⟪fderiv ℝ G x (e.basisVector k x) (complexStructure (e.basisVector i x)), e.basisVector j x⟫| ≤ δ) → ‖e.connectionFormJKPart x‖ ≤ δ
  ddcForm_eq_of_isComplexLinear : ∀ {e : Frame} {U : Set RealFourSpace} {u : RealFourSpace → ℝ}, e.IsSmoothOn U → (∀ x ∈ U, IsComplexLinear (e x)) →
    ContDiffOn ℝ ∞ u U → ∀ x ∈ U, ∀ i j,
    ddcForm e u x i j = 2 * ⟪complexLinearPartSecondDeriv u x (complexStructure (e.basisVector i x)), e.basisVector j x⟫
  ddcForm_eq_of_isOrthonormalFor_secondDeriv : ∀ {u : RealFourSpace → ℝ} {x}, ContDiffAt ℝ 2 u x → IsComplexLinear (complexLinearPartSecondDeriv u x) ∧
    ∀ v w, ⟪complexLinearPartSecondDeriv u x v, w⟫ = ⟪v, complexLinearPartSecondDeriv u x w⟫ ∧ ⟪complexLinearPartSecondDeriv u x v, w⟫ =
      (fderiv ℝ (fderiv ℝ u) x v w + fderiv ℝ (fderiv ℝ u) x (complexStructure v) (complexStructure w)) / 2

end MonopoleEquations
