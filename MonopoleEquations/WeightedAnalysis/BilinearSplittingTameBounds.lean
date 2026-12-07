import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.BilinearCoefficientSplitting
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isScaledDerivBounded_clm_apply_add_const [Fact ScaledDerivBoundedCalculus] (Φ : E →L[ℝ] F) (c : F) (f : ℂ → E) (hf : IsScaledDerivBounded 0 f) :
    IsScaledDerivBounded 0 (fun z => Φ (f z) + c) := by
  have h1 : IsScaledDerivBounded 0 (fun z => Φ (f z)) := ((Fact.out : ScaledDerivBoundedCalculus) E F F).2.2.2.2.1 Φ 0 f hf
  have h2 : IsScaledDerivBounded 0 (fun _ : ℂ => c) := ((Fact.out : ScaledDerivBoundedCalculus) F F F).1 c
  exact h1.add h2

theorem isScaledDerivBounded_connectionWeight_smul [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] (Φ : F) : IsScaledDerivBounded 7 (fun z => connectionWeight z • Φ) := by
  have h0 : IsScaledDerivBounded 0 connectionWeight := (Fact.out : WeightProperties).2.2.2.1
  have h1 : IsScaledDerivBounded 0 (fun z => (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Φ) (connectionWeight z)) :=
    ((Fact.out : ScaledDerivBoundedCalculus) ℝ F F).2.2.2.2.1 _ 0 connectionWeight h0
  have h2 := ((Fact.out : ScaledDerivBoundedCalculus) F F F).2.1 0 7 _ (by norm_num) h1
  simpa using h2
end

variable {D : CouplingPath}

theorem fibreAlgebraFunction_inr (h : rapidEquivariantSubmodule fibreNegationSymmetry) (z : ℂ) :
    fibreAlgebraFunction (LinearMap.inr ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule fibreNegationSymmetry) h) z = connectionWeight z • h.1 z := by
  simp [fibreAlgebraFunction, scalarPart, limitValue, fibreAlgebraAngularTransport]

theorem scalarPart_inr (h : rapidEquivariantSubmodule fibreNegationSymmetry) : scalarPart (LinearMap.inr ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule fibreNegationSymmetry) h) = 0 := by
  simp [scalarPart]

theorem isTameBilinear_comp_inl_and_comp_inr [Fact StandardScaleOperatorBounds] [Fact StandardScaleBilinearBounds] [Fact InnerProductSpaceScaleLaws] [Fact ScaledDerivBoundedCalculus] [Fact TipParallelSectionProperties] [Fact WeightProperties]
    (hD : D.IsAdmissible) {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'} (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (hs : IsStandardScale s)
    (s' : InnerProductScale (rapidEquivariantSubmodule σ)) (hs' : IsStandardScale s') (s'' : InnerProductScale (rapidEquivariantSubmodule σ')) (hs'' : IsStandardScale s'')
    (Q : D.FibreAlgebraSectionSpace →ₗ[ℝ] rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (Φ : ModelFibreAlgebra →L[ℝ] W →L[ℝ] W') (Ψ : W →L[ℝ] W')
    (hQ : ∀ g u, ∀ z ∈ originComplement, (Q g u).1 z = Φ (fibreAlgebraFunction g z) (u.1 z) + scalarPart g • Ψ (u.1 z)) :
    (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).IsTameBilinear s' s'' (Q ∘ₗ LinearMap.inl ℝ _ _) ∧
      s.IsTameBilinear s' s'' (Q ∘ₗ LinearMap.inr ℝ _ _) := by
  constructor
  · have hF := ((Fact.out : InnerProductSpaceScaleLaws) (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).2.2 (rapidEquivariantSubmodule σ) s'
    refine (hF.2.2 (rapidEquivariantSubmodule σ') s'' (Q ∘ₗ LinearMap.inl ℝ _ _)).2 ?_
    intro x k
    have hO := (Fact.out : StandardScaleOperatorBounds) W σ s' hs' W' σ' s'' hs''
    set g : D.FibreAlgebraSectionSpace := LinearMap.inl ℝ (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (rapidEquivariantSubmodule fibreNegationSymmetry) x with hg
    have hT : IsScaledDerivBounded ((0 : ℕ) : ℝ) (fun z => Φ (fibreAlgebraFunction g z) + scalarPart g • Ψ) := by
      rw [Nat.cast_zero]
      exact isScaledDerivBounded_clm_apply_add_const Φ (scalarPart g • Ψ) (fibreAlgebraFunction g) (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1
    have hR : RepresentsMultiplication ((Q ∘ₗ LinearMap.inl ℝ _ _) x) (fun z => Φ (fibreAlgebraFunction g z) + scalarPart g • Ψ) := by
      intro u z hz
      simp only [LinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact hQ g u z hz
    simpa using hO.2.2.2.2.1 _ _ 0 hR hT k
  · have hB := (Fact.out : StandardScaleBilinearBounds) ModelFibreAlgebra fibreNegationSymmetry s hs W σ s' hs' W' σ' s'' hs'' (fun z => connectionWeight z • Φ)
    refine hB.2 _ ?_ (isScaledDerivBounded_connectionWeight_smul Φ)
    intro h u z hz
    simp only [LinearMap.comp_apply, ContinuousLinearMap.smul_apply]
    rw [hQ _ u z hz, fibreAlgebraFunction_inr, scalarPart_inr, zero_smul, add_zero, map_smul, ContinuousLinearMap.smul_apply]

end MonopoleEquations.BilinearCoefficientSplitting
