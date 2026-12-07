import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignSplittingIndex
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DeformationOrientationSign

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem isBoundedLinear_of_isBoundedBilinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'')
    (i j k : ℕ) (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (g : S) : σ'.IsBoundedLinear σ'' j k (Q g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C * σ.levelNorm i g, fun u => hC g u⟩

theorem continuousExtension_toCompletedLevel [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem continuousExtension_comp [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (j k l : ℕ)
    (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S'') (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P :=
  ((((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).1 P R hP hR).2

theorem continuousExtension_comp_of_eq [Fact ContinuousExtensionProperties] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (j k l : ℕ)
    (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S'') (C : S →ₗ[ℝ] S'') (hC : ∀ u, C u = R (P u))
    (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) :
    σ.continuousExtension σ'' j l C = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P := by
  have : C = R ∘ₗ P := LinearMap.ext hC
  rw [this]
  exact continuousExtension_comp σ σ' σ'' j k l P R hP hR
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem smoothSections_ext (κ : TransitionCocycle 𝒜 W) (u v : κ.smoothSections) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]
end

end DeformationOrientationSign
end MonopoleEquations
