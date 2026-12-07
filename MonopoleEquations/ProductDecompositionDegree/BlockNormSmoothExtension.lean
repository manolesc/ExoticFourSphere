import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlockNormExtension

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def projSndCLM (π : V →L[ℝ] V) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V := orthogonalSumProd 0 (π ∘L orthogonalSumSnd _ _)
theorem projSndCLM_fst (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) : (projSndCLM π w).fst = 0 := by simp [projSndCLM, orthogonalSumProd]
theorem projSndCLM_snd (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) : (projSndCLM π w).snd = π w.snd := by simp [projSndCLM, orthogonalSumProd]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜)

theorem isEquivariantProjection_apply_q {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (p : ℍ) (v : V) : π (P.quaternionMul p v) = P.quaternionMul p (π v) := by
  rw [← ContinuousLinearMap.mul_apply, hπ.2.2.1, ContinuousLinearMap.mul_apply]
theorem isEquivariantProjection_apply_act {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (g : GaugeAmbientAlgebra r s) (v : V) :
    π (P.groupAction g v) = P.groupAction g (π v) := by
  rw [← ContinuousLinearMap.mul_apply, hπ.2.2.2, ContinuousLinearMap.mul_apply]
theorem isEquivariantProjection_apply_liftedAct {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (k : SpinGaugeMonoid r s) (v : V) :
    π (P.positiveAction k v) = P.positiveAction k (π v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, isEquivariantProjection_apply_q hπ, isEquivariantProjection_apply_act hπ]

theorem hom_projSndCLM_of_isEquivariantProjection {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) : B.configCocycle.IsConstantBundleMap B.configCocycle (projSndCLM π) := by
  intro a b x hx
  ext w : 1
  apply WithLp.ofLp_injective
  ext
  · simp [projSndCLM, orthogonalSumProd, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.cotangentTensorCocycle]
  · simp [projSndCLM, orthogonalSumProd, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.positiveActionCocycle, isEquivariantProjection_apply_liftedAct hπ]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem apply_eq_zero_of_notMem_chartTarget {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∉ 𝒜.chartTarget a) : u.1 a x = 0 := u.2.2 a x hx

theorem exists_linearMap_projSndCLM (hM : LocalOperatorsExist) (hX : B.configCocycle.IsOrthogonalCocycle) {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) :
    ∃ T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = projSndCLM π (u.1 a x) :=
  (hM X 𝒜 _ B.configCocycle hX _ B.configCocycle hX).2.2.2.1 (projSndCLM π) (hom_projSndCLM_of_isEquivariantProjection B hπ)

theorem extendsSmoothly_of_fibrewise_linear (hLA : SmoothLiftCalculus) (hCD : CoordinateScaleDifferentialBounds) (hX : B.configCocycle.IsOrthogonalCocycle) (σX σ' : InnerProductScale B.configCocycle.smoothSections) (cX : IsEquivalentToCoordinateNorm σX)
    (c' : IsEquivalentToCoordinateNorm σ') (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (L : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V)
    (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = L (u.1 a x)) : σX.ExtendsSmoothly σ' fun _ u => T u := by
  have hL := hLA _ σX _ σX _ σ' _ σ'
  have hp : σX.IsSmoothZerothOrderPath σ' fun _ => T := fun k =>
    ⟨fun _ => (hCD X 𝒜 _ B.configCocycle hX _ B.configCocycle hX σX σ' cX c' T k).2.1
      ⟨fun _ _ => L, fun _ => contDiffOn_const, hT⟩, contDiff_const⟩
  exact hL.2.2.2.2.1 (fun _ u => u) (fun _ => T) hL.2.1 hp

theorem extendsSmoothly_zerothOrderPath_comp (hLA : SmoothLiftCalculus) (σX σ' : InnerProductScale B.configCocycle.smoothSections) (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hw : σ'.IsSmoothZerothOrderPath σ' w) (hT : σX.ExtendsSmoothly σ' fun _ u => T u) :
    σX.ExtendsSmoothly σ' fun t u => w t (T u) :=
  (hLA _ σX _ σ' _ σ' _ σ').2.2.2.2.1 (fun _ u => T u) w hT hw

variable (𝒟 : DeformationPath B) (E : BlockWeightedExtension V)

def pathBlockSqNorms (t : ℝ) (u : B.configCocycle.smoothSections) : Fin E.numBlocks → ℝ := E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)

theorem blockNorm_eq_ip_zero (σ' : InnerProductScale B.configCocycle.smoothSections) (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (t : ℝ)
    (hw : ∀ ψ ψ', σ'.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) (β : Fin E.numBlocks)
    (T : B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hT : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = projSndCLM (E.blockProjection β) (u.1 a x))
    (u : B.configCocycle.smoothSections) : pathBlockSqNorms 𝒟 E t u β = σ'.innerForm 0 (w t (T u)) (T u) := by
  rw [hw]
  unfold pathBlockSqNorms BlockWeightedExtension.blockSqNorms CompatibleMetric.l2Inner
  congr 1
  funext a x
  show ‖E.blockProjection β (u.1 a x).snd‖ ^ 2 = _
  by_cases hx : x ∈ 𝒜.chartTarget a
  · rw [hT u a x hx, real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2, projSndCLM_fst, projSndCLM_snd]
    simp
  · rw [apply_eq_zero_of_notMem_chartTarget (T u) hx, apply_eq_zero_of_notMem_chartTarget u hx]
    simp

theorem extendsSmoothlyReal_blockNorm (hLA : SmoothLiftCalculus) (hLA2 : SmoothExtensionClosedUnderOperations) (σX σ' : InnerProductScale B.configCocycle.smoothSections)
    (T : Fin E.numBlocks → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections)
    (hT : ∀ β u a, ∀ x ∈ 𝒜.chartTarget a, (T β u).1 a x = projSndCLM (E.blockProjection β) (u.1 a x))
    (hTl : ∀ β, σX.ExtendsSmoothly σ' fun _ u => T β u)
    (w : ℝ → B.configCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (hw0 : σ'.IsSmoothZerothOrderPath σ' w)
    (hw : ∀ t ψ ψ', σ'.innerForm 0 (w t ψ) ψ' = (𝒟.metric t).l2Inner ψ.1 ψ'.1) :
    σX.HasSmoothExtensionsInto fun t u => pathBlockSqNorms 𝒟 E t u := by
  have h2 := hLA2 _ σX _ σ' ℝ ℝ
  have e : (fun t u => pathBlockSqNorms 𝒟 E t u) = fun t u β => σ'.innerForm 0 (w t (T β u)) (T β u) := by
    funext t u β
    exact blockNorm_eq_ip_zero 𝒟 E σ' w t (hw t) β (T β) (hT β) u
  rw [e]
  exact h2.2.1 E.numBlocks _ fun β => h2.2.2.2 _ _ (extendsSmoothly_zerothOrderPath_comp hLA σX σ' (T β) w hw0 (hTl β)) (hTl β)

theorem continuous_blockNorm_extension_and_eq [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact SmoothLiftCalculus] [Fact SmoothExtensionClosedUnderOperations]
    [Fact VolumeDensityRatioWeight] (hP : P.IsQuaternionicUnitary) (hE : E.IsAdmissible P) (σX : InnerProductScale B.configCocycle.smoothSections) (cX : IsEquivalentToCoordinateNorm σX) :
    (Continuous fun z : ℝ × σX.CompletedLevel 8 => σX.smoothExtensionInto 8 (fun t u => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) z.1 z.2) ∧
    ∀ t u, σX.smoothExtensionInto 8 (fun t u => E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1)) t (σX.toCompletedLevel 8 u) =
      E.blockSqNorms (𝒟.metric t) (𝒟.configuration t u.1) := by
  have hM : LocalOperatorsExist := Fact.out
  have hLA : SmoothLiftCalculus := Fact.out
  have hLA2 : SmoothExtensionClosedUnderOperations := Fact.out
  obtain ⟨hX, -, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  choose T hT using fun β => exists_linearMap_projSndCLM hM hX (hE.blocks.isEquivariantProjection β)
  obtain ⟨σ', c', l2⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.configCocycle hX).1 (𝒟.metric 0).frameGeometry
  obtain ⟨w, -, hw⟩ := (Fact.out : VolumeDensityRatioWeight) X 𝒜 r s V P hP B 𝒟 _ B.configCocycle hX
  obtain ⟨hw0, hw1⟩ := hw σ' c'
  have hTl : ∀ β, σX.ExtendsSmoothly σ' fun _ u => T β u := fun β =>
    extendsSmoothly_of_fibrewise_linear hLA Fact.out hX σX σ' cX c' (T β) _ (hT β)
  have hn := extendsSmoothlyReal_blockNorm 𝒟 E hLA hLA2 σX σ' T hT hTl w hw0 fun t => (hw1 l2 t).1
  have hL := (((hLA2 _ σX _ σX (Fin E.numBlocks → ℝ) ℝ).1 _ hn).1 8 le_rfl).1
  exact ⟨hL.1.continuous, hL.2⟩
end
end BlockNormExtension
end MonopoleEquations
