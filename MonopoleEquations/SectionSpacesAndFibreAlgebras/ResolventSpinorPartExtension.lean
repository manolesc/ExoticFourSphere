import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompositeOperatorInverseExtension
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueSmoothExtension
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def ResolventExtendsSmoothly (𝒟 : DeformationPath B) (σX : InnerProductScale B.configCocycle.smoothSections) (σ0 : InnerProductScale B.positiveFieldCocycle.smoothSections) (m : ℝ) : Prop :=
  ∀ S : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections, σX.ExtendsSmoothly σ0 S → ∃ F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections, σX.ExtendsSmoothly σ0 F ∧
    ∀ t u (f : 𝒜.LocalFamily (DeformationDomainFiber r s V)), 𝒜.EqOnTargets (S t u).1 f → (F t u).1 = (𝒟.metric t).shiftedCompositeOperatorInverse m (𝒟.configuration t u.1).potential f

theorem smoothSections_isSmoothSection {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) :
    κ.IsSmoothSection u.1 := u.2.1

def spinorPartEmbedding (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ConfigurationFibre r s V →L[ℝ] DeformationDomainFiber r s V :=
  orthogonalSumProd (orthogonalSumSnd _ _) 0

theorem spinorPartEmbedding_apply (v : ConfigurationFibre r s V) : spinorPartEmbedding r s V v = orthogonalSumMk v.snd 0 := rfl

theorem spinorPartEmbedding_comm_cocycle (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (v : ConfigurationFibre r s V) :
    spinorPartEmbedding r s V (B.configCocycle a b x v) = B.positiveFieldCocycle a b x (spinorPartEmbedding r s V v) := by
  simp [spinorPartEmbedding_apply, LiftedPrincipalBundle.configCocycle, LiftedPrincipalBundle.positiveFieldCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, orthogonalSumMk]
  rfl

theorem exists_extendsSmoothly_wordValue_of_source (𝒟 : DeformationPath B) (σX : InnerProductScale B.configCocycle.smoothSections) (σ0 : InnerProductScale B.positiveFieldCocycle.smoothSections) (m : ℝ)
    (hres : ResolventExtendsSmoothly 𝒟 σX σ0 m) (w : OperatorWord 𝒜 r s V) (f : ℝ → B.configCocycle.smoothSections → 𝒜.LocalFamily (DeformationDomainFiber r s V))
    (S : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections) (hS : σX.ExtendsSmoothly σ0 S) (hE : ∀ t u, 𝒜.EqOnTargets (S t u).1 (f t u))
    (hval : ∀ t u, (𝒟.metric t).wordValue m (𝒟.configuration t u.1) w = (𝒟.metric t).shiftedCompositeOperatorInverse m (𝒟.configuration t u.1).potential (f t u)) :
    ∃ F : ℝ → B.configCocycle.smoothSections → B.positiveFieldCocycle.smoothSections,
      (∀ t u, 𝒜.EqOnTargets (F t u).1 ((𝒟.metric t).wordValue m (𝒟.configuration t u.1) w)) ∧ σX.ExtendsSmoothly σ0 F := by
  obtain ⟨F, hF, hG⟩ := hres S hS
  refine ⟨F, fun t u => ?_, hF⟩
  rw [hval t u, ← hG t u (f t u) (hE t u)]
  exact fun _ _ _ => rfl

end WordValueSmoothExtension
end MonopoleEquations
