import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.DeformationComplexExpansion
open MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSum_ext {a b : OrthogonalSum W W'} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem fst_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W') : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst :=
  map_sum (orthogonalSumFst W W') f s

theorem snd_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W') : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd :=
  map_sum (orthogonalSumSnd W W') f s

theorem covariantDerivAlong_orthogonalSum {e : Frame} {Γ : Connection W} {Γ' : Connection W'} {u : RealFourSpace → OrthogonalSum W W'} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (i : Fin 4) :
    covariantDerivAlong e (Γ.orthogonalSum Γ') i u x =
      WithLp.toLp 2 (covariantDerivAlong e Γ i (fun y => (u y).fst) x, covariantDerivAlong e Γ' i (fun y => (u y).snd) x) := by
  have h1 := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumFst W W') hu i
  have h2 := Frame.directionalDeriv_continuousLinearMap (e := e) (orthogonalSumSnd W W') hu i
  simp only [orthogonalSumFst_apply, orthogonalSumSnd_apply] at h1 h2
  apply orthogonalSum_ext
  · simp only [covariantDerivAlong, WithLp.add_fst, Connection.orthogonalSum, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply,
      WithLp.toLp_fst, h1]
  · simp only [covariantDerivAlong, WithLp.add_snd, Connection.orthogonalSum, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply,
      WithLp.toLp_snd, h2]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem deformationOperator_eq_firstOrderOperator_add (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V}
    {u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) :
    P.deformationOperator t e A Φ u x = covariantFirstOrderOperator e (((adjointConnection A).cotangentTensor e).orthogonalSum (P.positiveSpinorConnection e A))
        (fun i => orthogonalSumProd (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s) i ∘L orthogonalSumFst _ _) (P.symbol i ∘L orthogonalSumSnd _ _)) u x +
      P.zerothOrderDeformation t (Φ x) (u x) := by
  unfold QuaternionicRepresentation.deformationOperator
  congr 1
  apply orthogonalSum_ext
  · simp only [WithLp.toLp_fst, covariantFirstOrderOperator, codiffSelfDualOperator, fst_sum, covariantDerivAlong_orthogonalSum hu, orthogonalSumProd_fst,
      ContinuousLinearMap.comp_apply, orthogonalSumFst_apply]
  · simp only [WithLp.toLp_snd, covariantFirstOrderOperator, QuaternionicRepresentation.chiralOperator, snd_sum, covariantDerivAlong_orthogonalSum hu, orthogonalSumProd_snd,
      ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply]

end MonopoleEquations.DeformationComplexExpansion
