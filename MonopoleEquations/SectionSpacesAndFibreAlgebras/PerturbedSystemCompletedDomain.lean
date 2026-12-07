import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbedDegree

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V))

theorem completedDomain_mono {O₁ O₂ : Set (ℝ × B.configCocycle.smoothSections)} (h : O₁ ⊆ O₂) : ℛ.completedDomain O₁ ⊆ ℛ.completedDomain O₂ := by
  rintro z ⟨ε, hε, hz⟩
  exact ⟨ε, hε, fun z' hz' => h (hz z' hz')⟩

theorem perturbedSystem_restrict_completedDomain {O O₁ : Set (ℝ × B.configCocycle.smoothSections)} (h : O₁ ⊆ O) :
    (ℛ.perturbedSystem N O).restrictDomain (ℛ.completedDomain O₁) = ℛ.perturbedSystem N O₁ := by
  have hd : ℛ.completedDomain O ∩ ℛ.completedDomain O₁ = ℛ.completedDomain O₁ := inter_eq_right.mpr (completedDomain_mono ℛ h)
  simp only [ParametrizedGaugeSystem.restrictDomain, OrientedCompletedRealization.perturbedSystem, ParametrizedGaugeSystem.withFieldEquation, inter_assoc, hd]

theorem perturbedSystem_T_eq (O O' : Set (ℝ × B.configCocycle.smoothSections)) : (ℛ.perturbedSystem N O).deformationOperator = (ℛ.perturbedSystem N O').deformationOperator := rfl

theorem perturbedSystem_action (O : Set (ℝ × B.configCocycle.smoothSections)) : (ℛ.perturbedSystem N O).action = ℛ.gaugeSystem.action := rfl

theorem disjoint_completedDomain {O₁ O₂ : Set (ℝ × B.configCocycle.smoothSections)} (h : Disjoint O₁ O₂) : Disjoint (ℛ.completedDomain O₁) (ℛ.completedDomain O₂) := by
  rw [Set.disjoint_left]
  rintro z ⟨ε₁, h₁, hz₁⟩ ⟨ε₂, h₂, hz₂⟩
  have hd : DenseRange (fun u : ℛ.scaledSystem.configScale.Level (7 + 1) => (u : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1))) :=
    UniformSpace.Completion.denseRange_coe (α := ℛ.scaledSystem.configScale.Level (7 + 1))
  obtain ⟨u, hy⟩ := hd.exists_mem_open (Metric.isOpen_ball (x := z.2) (ε := min ε₁ ε₂))
    ⟨z.2, Metric.mem_ball_self (lt_min h₁ h₂)⟩
  have hι : ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) u = (u : ℛ.scaledSystem.configScale.CompletedLevel (7 + 1)) := rfl
  have hdist : dist ((z.1, u).1, ℛ.scaledSystem.configScale.toCompletedLevel (7 + 1) (z.1, u).2) z < min ε₁ ε₂ := by
    rw [Prod.dist_eq]
    simp only [dist_self]
    rw [hι]
    exact max_lt (lt_min h₁ h₂) (Metric.mem_ball.mp hy)
  exact Set.disjoint_left.mp h (hz₁ _ (hdist.trans_le (min_le_left _ _)))
    (hz₂ _ (hdist.trans_le (min_le_right _ _)))

end PerturbedDegree
end MonopoleEquations
