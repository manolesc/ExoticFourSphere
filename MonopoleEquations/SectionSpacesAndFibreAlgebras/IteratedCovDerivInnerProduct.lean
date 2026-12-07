import MonopoleEquations.SectionSpacesAndFibreAlgebras.IteratedCovDerivIntegralLinearity
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace IteratedCovDerivInnerProduct

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {κ : TransitionCocycle 𝒜 W} (G : OrthonormalFrameMetric 𝒜) (Γ : Fin 𝒜.numCharts → Connection W)

theorem isSmoothSection_val (u : κ.smoothSections) : κ.IsSmoothSection u.1 := u.2.1

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem contDiffOn_iteratedCovariantDerivTensor [Fact CovariantJetNormEquivalent] (hΓ : κ.IsMetricConnection G Γ) (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor (G.frame a) (Γ a) j (u.1 a)) (𝒜.chartTarget a) := by
  obtain ⟨C, -, h⟩ := (Fact.out : CovariantJetNormEquivalent) W ∅ (𝒜.chartTarget a) 0 (G.frame a) (Γ a) isCompact_empty
    (Set.empty_subset _) (G.frame_isSmoothOn a) (hΓ.isMetricOn a).contDiffOn
  exact (h (u.1 a) ((isSmoothSection_val u).1 a)).1 j

def iteratedCovDerivInner (j : ℕ) (u v : κ.smoothSections) : 𝒜.LocalFamily ℝ := fun a x =>
  ⟪iteratedCovariantDerivTensor (G.frame a) (Γ a) j (u.1 a) x, iteratedCovariantDerivTensor (G.frame a) (Γ a) j (v.1 a) x⟫

theorem isCompatible_iteratedCovDerivInner [Fact InnerCovariantDerivIsCompatible] (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ) (j : ℕ) (u v : κ.smoothSections) :
    𝒜.IsCompatible (iteratedCovDerivInner G Γ j u v) :=
  (Fact.out : InnerCovariantDerivIsCompatible) X 𝒜 W κ hκ G Γ hΓ j u.1 v.1 (isSmoothSection_val u) (isSmoothSection_val v)

theorem continuousOn_iteratedCovDerivInner [Fact CovariantJetNormEquivalent] (hΓ : κ.IsMetricConnection G Γ) (j : ℕ) (u v : κ.smoothSections) (a : Fin 𝒜.numCharts) :
    ContinuousOn (iteratedCovDerivInner G Γ j u v a) (𝒜.chartTarget a) :=
  (contDiffOn_iteratedCovariantDerivTensor G Γ hΓ u a j).continuousOn.inner (contDiffOn_iteratedCovariantDerivTensor G Γ hΓ v a j).continuousOn

theorem integrable_globalize_iteratedCovDerivInner [Fact IntegralOfCompatibleFamily] [Fact InnerCovariantDerivIsCompatible] [Fact CovariantJetNormEquivalent] (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ)
    (j : ℕ) (u v : κ.smoothSections) : Integrable (𝒜.globalize (iteratedCovDerivInner G Γ j u v)) G.frameVolumeMeasure :=
  (((Fact.out : IntegralOfCompatibleFamily) X 𝒜 G).2.1 _ (isCompatible_iteratedCovDerivInner G Γ hκ hΓ j u v) (continuousOn_iteratedCovDerivInner G Γ hΓ j u v)).2.1

theorem iteratedCovDerivInner_comm (j : ℕ) (u v : κ.smoothSections) : iteratedCovDerivInner G Γ j u v = iteratedCovDerivInner G Γ j v u := by
  funext a x; exact real_inner_comm _ _

theorem iteratedCovDerivInner_add_left [Fact CovariantJetNormEquivalent] (hΓ : κ.IsMetricConnection G Γ) (j : ℕ) (u₁ u₂ v : κ.smoothSections) (a : Fin 𝒜.numCharts)
    (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    iteratedCovDerivInner G Γ j (u₁ + u₂) v a x = iteratedCovDerivInner G Γ j u₁ v a x + iteratedCovDerivInner G Γ j u₂ v a x := by
  have h : (u₁ + u₂ : κ.smoothSections).1 a = fun y => u₁.1 a y + u₂.1 a y := rfl
  simp only [iteratedCovDerivInner, h, iteratedCovariantDerivTensor_add (isOpen_chartTarget a) (contDiffOn_iteratedCovariantDerivTensor G Γ hΓ u₁ a) (contDiffOn_iteratedCovariantDerivTensor G Γ hΓ u₂ a) hx,
    inner_add_left]

theorem iteratedCovDerivInner_smul_left (j : ℕ) (c : ℝ) (u v : κ.smoothSections) :
    iteratedCovDerivInner G Γ j (c • u) v = fun a x => c * iteratedCovDerivInner G Γ j u v a x := by
  funext a x
  have h : (c • u : κ.smoothSections).1 a = fun y => c • u.1 a y := rfl
  simp only [iteratedCovDerivInner, h, iteratedCovariantDerivTensor_const_smul, real_inner_smul_left]

theorem integral_iteratedCovDerivInner_add_left [Fact IntegralOfCompatibleFamily] [Fact InnerCovariantDerivIsCompatible] [Fact CovariantJetNormEquivalent] (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ)
    (j : ℕ) (u₁ u₂ v : κ.smoothSections) :
    G.integral (iteratedCovDerivInner G Γ j (u₁ + u₂) v) = G.integral (iteratedCovDerivInner G Γ j u₁ v) + G.integral (iteratedCovDerivInner G Γ j u₂ v) := by
  rw [integral_congr G (g := fun a x => iteratedCovDerivInner G Γ j u₁ v a x + iteratedCovDerivInner G Γ j u₂ v a x)
    (fun a x hx => iteratedCovDerivInner_add_left G Γ hΓ j u₁ u₂ v a x hx)]
  exact integral_family_add G (integrable_globalize_iteratedCovDerivInner G Γ hκ hΓ j u₁ v) (integrable_globalize_iteratedCovDerivInner G Γ hκ hΓ j u₂ v)

theorem integral_iteratedCovDerivInner_smul_left (j : ℕ) (c : ℝ) (u v : κ.smoothSections) :
    G.integral (iteratedCovDerivInner G Γ j (c • u) v) = c * G.integral (iteratedCovDerivInner G Γ j u v) := by
  rw [iteratedCovDerivInner_smul_left]; exact integral_family_const_mul G c _

def iteratedCovDerivInnerForm [Fact IntegralOfCompatibleFamily] [Fact InnerCovariantDerivIsCompatible] [Fact CovariantJetNormEquivalent] (hκ : κ.IsOrthogonalCocycle) (hΓ : κ.IsMetricConnection G Γ) (j : ℕ) :
    κ.smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => G.integral (iteratedCovDerivInner G Γ j u v)) (integral_iteratedCovDerivInner_add_left G Γ hκ hΓ j) (integral_iteratedCovDerivInner_smul_left G Γ j)
    (fun u v₁ v₂ => by
      simp only [iteratedCovDerivInner_comm G Γ j u]
      exact integral_iteratedCovDerivInner_add_left G Γ hκ hΓ j v₁ v₂ u)
    (fun c u v => by
      simp only [iteratedCovDerivInner_comm G Γ j u, smul_eq_mul]
      exact integral_iteratedCovDerivInner_smul_left G Γ j c v u)

theorem bilinearForm_apply [Fact IntegralOfCompatibleFamily] [Fact InnerCovariantDerivIsCompatible] [Fact CovariantJetNormEquivalent] (hκ : κ.IsOrthogonalCocycle)
    (hΓ : κ.IsMetricConnection G Γ) (j : ℕ) (u v : κ.smoothSections) : iteratedCovDerivInnerForm G Γ hκ hΓ j u v = G.integral (iteratedCovDerivInner G Γ j u v) := rfl

end IteratedCovDerivInnerProduct
end MonopoleEquations
