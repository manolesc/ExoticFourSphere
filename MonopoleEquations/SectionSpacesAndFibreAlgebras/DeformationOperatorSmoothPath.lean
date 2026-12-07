import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConnectionCoefficientsAlongPath
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorSymbol

theorem differentiableAt_smoothSections {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)

theorem firstOrderOp_add {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (A : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (B : RealFourSpace → W →L[ℝ] W') (f g : RealFourSpace → W)
    (x : RealFourSpace) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstOrderOp A B (f + g) x = firstOrderOp A B f x + firstOrderOp A B g x := by
  unfold firstOrderOp
  rw [fderiv_add hf hg]
  simp only [map_add, Pi.add_apply]
  abel

theorem firstOrderOp_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (A : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (B : RealFourSpace → W →L[ℝ] W') (c : ℝ) (f : RealFourSpace → W)
    (x : RealFourSpace) (hf : DifferentiableAt ℝ f x) : firstOrderOp A B (c • f) x = c • firstOrderOp A B f x := by
  unfold firstOrderOp
  rw [fderiv_const_smul hf]
  simp only [map_smul, Pi.smul_apply, smul_add]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W}
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'] {κ' : TransitionCocycle 𝒜 W'}
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''] {κ'' : TransitionCocycle 𝒜 W''}

theorem exists_isSmoothFirstOrderPath [Fact LocalOperatorsExist] [Fact ContDiffFamilyDifferentialOperator] [Fact CoordinateScaleDifferentialBounds] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle)
    (A0 : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')) (B0 : ℝ → 𝒜.LocalFamily (W →L[ℝ] W'))
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A0 z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hB : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B0 z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (f : ℝ → 𝒜.LocalFamily W → 𝒜.LocalFamily W')
    (hf : ∀ t (u : κ.smoothSections), 𝒜.EqOnTargets (f t u.1) (fun a => firstOrderOp (A0 t a) (B0 t a) (u.1 a)))
    (hsm : ∀ t (u : κ.smoothSections), κ'.IsSmoothSection (f t u.1)) :
    ∃ D0 : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections, (∀ t u, 𝒜.EqOnTargets (D0 t u).1 (f t u.1)) ∧
      ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → σ.IsSmoothFirstOrderPath σ' D0 := by
  have hMk := (Fact.out : LocalOperatorsExist) X 𝒜 W κ hκ W' κ' hκ'
  have key : ∀ t, ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 (f t u.1) := by
    intro t
    refine hMk.2.2.1 (f t) (hsm t) (fun u v a x hx => ?_) (fun c u a x hx => ?_)
    · rw [hf t (u + v) a hx, Pi.add_apply, Pi.add_apply, hf t u a hx, hf t v a hx]
      simp only [Submodule.coe_add, Pi.add_apply]
      exact firstOrderOp_add _ _ _ _ x (differentiableAt_smoothSections u a x hx) (differentiableAt_smoothSections v a x hx)
    · rw [hf t (c • u) a hx, Pi.smul_apply, Pi.smul_apply, hf t u a hx]
      simp only [Submodule.coe_smul]
      exact firstOrderOp_smul _ _ c _ x (differentiableAt_smoothSections u a x hx)
  choose D0 hD0 using key
  have hR : ∀ t, IsFirstOrderRepresentedBy (D0 t) (A0 t) (B0 t) := fun t u a x hx => (hD0 t u a hx).trans (hf t u a hx)
  have hD : ∀ t, IsFirstOrderDiffOp (D0 t) := fun t =>
    ⟨A0 t, B0 t, fun a => OperatorCoefficientsAlongPath.contDiffOn_slice (hA a) t, fun a => OperatorCoefficientsAlongPath.contDiffOn_slice (hB a) t, hR t⟩
  refine ⟨D0, hD0, fun σ σ' hσ hσ' k => ⟨fun t => ?_, ?_⟩⟩
  · exact ((Fact.out : CoordinateScaleDifferentialBounds) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' (D0 t) k).1 (hD t)
  · exact ((Fact.out : ContDiffFamilyDifferentialOperator) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' D0 A0 B0 hA hB hR k).1

theorem exists_isTameBilinear [Fact LocalOperatorsExist] [Fact CoordinateScaleBilinearBounds] (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (hκ'' : κ''.IsOrthogonalCocycle)
    (Bc : W →L[ℝ] W' →L[ℝ] W'')
    (hsm : ∀ (u : κ.smoothSections) (v : κ'.smoothSections), κ''.IsSmoothSection (fun a x => Bc (u.1 a x) (v.1 a x))) :
    ∃ β : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, IsPointwiseBilinearRepresentedBy β (fun _ _ => Bc) ∧
      ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (σ'' : InnerProductScale κ''.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → IsEquivalentToCoordinateNorm σ'' →
        σ.IsTameBilinear σ' σ'' β := by
  have hMk := (Fact.out : LocalOperatorsExist) X 𝒜 W' κ' hκ' W'' κ'' hκ''
  have key : ∀ u : κ.smoothSections, ∃ T : κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, ∀ v,
      𝒜.EqOnTargets (T v).1 (fun a x => Bc (u.1 a x) (v.1 a x)) := by
    intro u
    refine hMk.2.2.1 (fun v a x => Bc (u.1 a x) (v a x)) (hsm u) (fun v w a x _ => ?_)
      (fun c v a x _ => ?_)
    · simp [map_add]
    · simp [map_smul]
  choose T hT using key
  have huniq := ((Fact.out : LocalOperatorsExist) X 𝒜 W'' κ'' hκ'' W'' κ'' hκ'').1
  let β : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections :=
    { toFun := T
      map_add' := fun u u' => by
        refine LinearMap.ext fun v => huniq (T (u + u') v) ((T u + T u') v) fun a x hx => ?_
        rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, hT u v a hx,
          hT u' v a hx, hT (u + u') v a hx]
        simp [map_add]
      map_smul' := fun c u => by
        refine LinearMap.ext fun v => huniq (T (c • u) v) ((c • T u) v) fun a x hx => ?_
        rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
          hT u v a hx, hT (c • u) v a hx]
        simp [map_smul] }
  have hrep : IsPointwiseBilinearRepresentedBy β (fun _ _ => Bc) := fun u v a x hx => hT u v a hx
  refine ⟨β, hrep, fun σ σ' σ'' h h' h'' m j hm hj => ?_⟩
  exact (Fact.out : CoordinateScaleBilinearBounds) X 𝒜 W κ hκ W' κ' hκ' W'' κ'' hκ'' σ σ' σ'' h h' h'' β
    ⟨fun _ _ => Bc, fun _ => contDiffOn_const, hrep⟩ m j hm hj
end

end DeformationOperatorSymbol
end MonopoleEquations
