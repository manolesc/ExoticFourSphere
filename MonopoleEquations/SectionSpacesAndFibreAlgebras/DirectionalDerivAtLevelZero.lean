import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelOperatorDerivative

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]
end

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem hasDirectionalDerivAtLevelZero_add {σ : InnerProductScale S'} {F G : S → S'} {u v : S} {F' G' : S'}
    (hF : σ.HasDirectionalDerivAtLevelZero F u v F') (hG : σ.HasDirectionalDerivAtLevelZero G u v G') : σ.HasDirectionalDerivAtLevelZero (fun w => F w + G w) u v (F' + G') := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  simp only [map_add]
  exact hF.add hG

theorem hasDirectionalDerivAtLevelZero_sub {σ : InnerProductScale S'} {F G : S → S'} {u v : S} {F' G' : S'}
    (hF : σ.HasDirectionalDerivAtLevelZero F u v F') (hG : σ.HasDirectionalDerivAtLevelZero G u v G') : σ.HasDirectionalDerivAtLevelZero (fun w => F w - G w) u v (F' - G') := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  simp only [map_sub]
  exact hF.sub hG

theorem hasDirectionalDerivAtLevelZero_const {σ : InnerProductScale S'} (c : S') (u v : S) : σ.HasDirectionalDerivAtLevelZero (fun _ => c) u v 0 := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero
  simp only [map_zero]
  exact hasDerivAt_const _ _

theorem hasDirectionalDerivAtLevelZero_smul {σ : InnerProductScale S'} {F : S → S'} {u v : S} {F' : S'} (c : ℝ)
    (hF : σ.HasDirectionalDerivAtLevelZero F u v F') : σ.HasDirectionalDerivAtLevelZero (fun w => c • F w) u v (c • F') := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  simp only [map_smul]
  exact hF.const_smul c

theorem hasDirectionalDerivAtLevelZero_sum {σ : InnerProductScale S'} {ι : Type} (s : Finset ι) {F : ι → S → S'} {u v : S} {F' : ι → S'}
    (hF : ∀ i ∈ s, σ.HasDirectionalDerivAtLevelZero (F i) u v (F' i)) :
    σ.HasDirectionalDerivAtLevelZero (fun w => ∑ i ∈ s, F i w) u v (∑ i ∈ s, F' i) := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  simp only [map_sum]
  exact HasDerivAt.fun_sum hF

theorem hasDirectionalDerivAtLevelZero_linearMap {σ : InnerProductScale S'} (L : S →ₗ[ℝ] S') (u v : S) : σ.HasDirectionalDerivAtLevelZero (fun w => L w) u v (L v) := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero
  simp only [map_add, map_smul]
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const (σ.toCompletedLevel 0 (L v)))
  simp only [id, one_smul] at h
  exact (hasDerivAt_const (0 : ℝ) (σ.toCompletedLevel 0 (L u))).add h |>.congr_deriv (by simp)

theorem hasDirectionalDerivAtLevelZero_linearMap_comp {σ : InnerProductScale S'} {σ' : InnerProductScale S''} (L : S' →ₗ[ℝ] S'')
    (hL : ∀ y, σ.continuousExtension σ' 0 0 L (σ.toCompletedLevel 0 y) = σ'.toCompletedLevel 0 (L y)) {F : S → S'} {u v : S} {F' : S'}
    (hF : σ.HasDirectionalDerivAtLevelZero F u v F') : σ'.HasDirectionalDerivAtLevelZero (fun w => L (F w)) u v (L F') := by
  unfold InnerProductScale.HasDirectionalDerivAtLevelZero at *
  have h := (σ.continuousExtension σ' 0 0 L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
  simp only [Function.comp_def, hL] at h
  exact h
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']
theorem orthogonalSum_fst_sum_smul {ι : Type} (s : Finset ι) (c : ι → ℝ) (w : ι → OrthogonalSum W W') :
    (∑ i ∈ s, c i • w i).fst = ∑ i ∈ s, c i • (w i).fst := by
  have h := map_sum (WithLp.fstₗ 2 ℝ W W') (fun i => c i • w i) s
  simp only [WithLp.fstₗ_apply, WithLp.smul_fst] at h
  exact h
theorem sum_smul_toLp {ι : Type} (s : Finset ι) (c : ι → ℝ) (w : ι → W) (w' : ι → W') :
    (∑ i ∈ s, c i • (WithLp.toLp 2 (w i, w' i) : OrthogonalSum W W')) =
      WithLp.toLp 2 (∑ i ∈ s, c i • w i, ∑ i ∈ s, c i • w' i) := by
  simp only [← WithLp.toLp_smul, ← WithLp.toLp_sum]
  congr 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem chiralOperatorAdjoint_add_potential (P : QuaternionicRepresentation r s V) (e : Frame) (A α : GaugePotential r s) (ψ : RealFourSpace → V) (x : RealFourSpace) :
    P.chiralOperatorAdjoint e (fun y => A y + α y) ψ x = P.chiralOperatorAdjoint e A ψ x - ∑ i, P.adjointSymbol i (P.infinitesimalAction (α x i) (ψ x)) := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, PiLp.add_apply, map_add,
    ContinuousLinearMap.add_apply, Finset.sum_add_distrib, Pi.neg_apply]
  abel
end

end KernelOperatorDerivative
end MonopoleEquations
