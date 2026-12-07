import MonopoleEquations.BundlePairOrientation.FirstOrderOperatorRepresentation
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorRepresentation

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

def zeroOrderDeformationCLM (β1 : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s) (β2 : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s))
    (β3 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V) (Φ : V) :
    OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
  orthogonalSumProd (orthogonalSumProd (-(β1 Φ) ∘L orthogonalSumSnd _ _) (-(2 : ℝ) • (β2 Φ ∘L orthogonalSumSnd _ _))) (β3.flip Φ ∘L orthogonalSumFst _ _)

theorem zeroOrderDeformationCLM_apply {t : GaugeFactor r s → ℝ} {β1 : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s}
    {β2 : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {β3 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V}
    (h1 : ∀ v w, β1 v w = P.infinitesimalActionDual v w) (h2 : ∀ v w, β2 v w = P.scaledMomentMap t v w)
    (h3 : ∀ a v, β3 a v = ∑ i, P.symbol i (P.infinitesimalAction (a i) v)) (Φ : V) (u : OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) :
    zeroOrderDeformationCLM β1 β2 β3 Φ u = P.zerothOrderDeformation t Φ u := by
  simp [zeroOrderDeformationCLM, orthogonalSumProd, QuaternionicRepresentation.zerothOrderDeformation, h1, h2, h3, orthogonalSumFst, orthogonalSumSnd]

theorem contDiffOn_zeroOrderDeformationCLM {β1 : V →L[ℝ] V →L[ℝ] InfinitesimalGaugeAlgebra r s}
    {β2 : V →L[ℝ] V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {β3 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V →L[ℝ] V}
    {Φ : RealFourSpace → V} {U : Set RealFourSpace} (hΦ : ContDiffOn ℝ ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun x => zeroOrderDeformationCLM β1 β2 β3 (Φ x)) U := by
  rw [contDiffOn_clm_apply]
  intro u
  let L : V →L[ℝ] OrthogonalSum (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) V :=
    orthogonalSumProd (orthogonalSumProd (-(β1.flip u.snd)) (-(2 : ℝ) • β2.flip u.snd)) (β3 u.fst)
  have hL : ∀ v, zeroOrderDeformationCLM β1 β2 β3 v u = L v := by
    intro v
    simp [zeroOrderDeformationCLM, L, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]
  simp only [hL]
  exact L.contDiff.comp_contDiffOn hΦ
end

end FirstOrderOperatorRepresentation
end MonopoleEquations
