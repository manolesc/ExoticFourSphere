import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace EquationSymmetryCovariance
open PlanarFieldEquations

theorem continuousSMul_equationSpace : ContinuousSMul ℝ EquationSpace := IsBoundedSMul.continuousSMul
theorem continuousSMul_matterSpace : ContinuousSMul ℝ MatterSpace := IsBoundedSMul.continuousSMul
attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace

theorem rotationLift_one_mem_unitary (hA : FrameChangeActionProperties) (α : ℝ) : rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) :=
  hA.2.2.2.2.1 α 1 (one_mem _)

theorem rotationLift_one_mul (hA : FrameChangeActionProperties) (α β : ℝ) : rotationLift α 1 * rotationLift β 1 = rotationLift (α + β) 1 := by
  have h := hA.2.2.2.2.2.1 α β 1 1
  rw [mul_one] at h
  exact h.symm

theorem eval_conjugate_positiveAction (hA : FrameChangeActionProperties) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) (x : MatterSpace) :
    (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k x) = equationSymmetryAction k (e.eval x) :=
  (hA.1 k 1 hk (one_mem _)).2.2.2.2.2.1 e x

theorem conjugate_conjugate_rotationLift (hA : FrameChangeActionProperties) (e : BoundedPolynomialMap) (α β : ℝ) :
    (e.conjugate (rotationLift β 1)).conjugate (rotationLift α 1) = e.conjugate (rotationLift (α + β) 1) := by
  rw [← (hA.1 _ _ (rotationLift_one_mem_unitary hA α) (rotationLift_one_mem_unitary hA β)).2.2.1 e, rotationLift_one_mul hA]

theorem isEquivariant_conjugate (hA : FrameChangeActionProperties) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) (he : e.IsEquivariant) :
    (e.conjugate k).IsEquivariant :=
  ((hA.1 k 1 hk (one_mem _)).2.2.2.2.2.2.1 e he).1

theorem contDiff_eval (hA : FrameChangeActionProperties) : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -, -⟩ := hA
  exact h

theorem differentiableAt_eval (hA : FrameChangeActionProperties) (e : BoundedPolynomialMap) (x : MatterSpace) : DifferentiableAt ℝ e.eval x := by
  have h : ContDiff ℝ ∞ (fun v : MatterSpace => (e, v).1.eval (e, v).2) :=
    (contDiff_eval hA).comp (contDiff_const.prodMk contDiff_id)
  exact (h.differentiable (by simp)) x

theorem fderiv_eval_conjugate_positiveAction (hA : FrameChangeActionProperties) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) (x y : MatterSpace) :
    fderiv ℝ (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k x) (bifundamentalDoubletFirstRep.positiveAction k y) = equationSymmetryAction k (fderiv ℝ e.eval x y) := by
  have h1 : HasFDerivAt (fun v => (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v))
      ((fderiv ℝ (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k x)).comp (bifundamentalDoubletFirstRep.positiveAction k)) x :=
    (differentiableAt_eval hA _ _).hasFDerivAt.comp x (bifundamentalDoubletFirstRep.positiveAction k).hasFDerivAt
  have h2 : HasFDerivAt (fun v => equationSymmetryAction k (e.eval v)) ((equationSymmetryAction k).comp (fderiv ℝ e.eval x)) x :=
    (equationSymmetryAction k).hasFDerivAt.comp x (differentiableAt_eval hA e x).hasFDerivAt
  have hf : (fun v => (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v)) = fun v => equationSymmetryAction k (e.eval v) :=
    funext (eval_conjugate_positiveAction hA hk e)
  rw [hf] at h1
  have h3 := h1.unique h2
  have h4 := DFunLike.congr_fun h3 y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h4
  exact h4

theorem equations_fieldPullback_rotationLift_eq (hC : ConformalCoordChangeCovariance) (hA : FrameChangeActionProperties) {U : Set ℂ} {m : WarpedMetric} {U' : Set ℂ} {m' : WarpedMetric} {ψ : ℂ → ℂ}
    {α : ℂ → ℝ} (hch : ConformalCoordChange U m U' m' ψ α) (t₀ t' : ℝ) (e E : ℂ → BoundedPolynomialMap) (c v : ℂ → FieldSpace)
    (hc : ContDiffOn ℝ ∞ c U') (hv : ContDiffOn ℝ ∞ v U') {z : ℂ} (hz : z ∈ U)
    (hE : E z = (e (ψ z)).conjugate (rotationLift (α z) 1)) :
    perturbedEquations (doubletCouplings t₀ t') m E (fieldPullback ψ (fun z => rotationLift (α z) 1) c) z =
        equationSymmetryAction (rotationLift (α z) 1) (perturbedEquations (doubletCouplings t₀ t') m' e c (ψ z)) ∧
      perturbedLinearization (doubletCouplings t₀ t') m E (fieldPullback ψ (fun z => rotationLift (α z) 1) c) (fieldPullback ψ (fun z => rotationLift (α z) 1) v) z =
        equationSymmetryAction (rotationLift (α z) 1) (perturbedLinearization (doubletCouplings t₀ t') m' e c v (ψ z)) ∧
      gaugeFixingCondition (doubletCouplings t₀ t') m (fieldPullback ψ (fun z => rotationLift (α z) 1) c) (fieldPullback ψ (fun z => rotationLift (α z) 1) v) z =
        gaugeFixingCondition (doubletCouplings t₀ t') m' c v (ψ z) ∧
      planarDefectDensity t₀ t' m (fieldPullback ψ (fun z => rotationLift (α z) 1) c) z = planarDefectDensity t₀ t' m' c (ψ z) ∧
      m.volumeDensity z = m'.volumeDensity (ψ z) * ‖deriv ψ z‖ ^ 2 := by
  obtain ⟨-, H⟩ := hC U m U' m' ψ α hch 1 (one_mem _) c hc
  obtain ⟨hvol, -, heq, -, hlin⟩ := H z hz
  have hk := rotationLift_one_mem_unitary hA (α z)
  refine ⟨?_, ?_, ?_, (heq t₀ t').2, hvol⟩
  · unfold perturbedEquations
    rw [(heq t₀ t').1, hE, map_sub]
    congr 1
    exact eval_conjugate_positiveAction hA hk _ _
  · unfold perturbedLinearization
    rw [(hlin v hv t₀ t').1, hE, map_sub]
    congr 1
    exact fderiv_eval_conjugate_positiveAction hA hk _ _ _
  · rw [(hlin v hv t₀ t').2, InfinitesimalGaugeAlgebra.adjointAction_one]
    rfl

end EquationSymmetryCovariance
end MonopoleEquations
