import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRestriction

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem restrict_ofAmbientAlgebra (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (GaugeAmbientAlgebra.restrict σ g) := by
  ext (⟨a, k⟩ | b) <;> rfl

theorem restrict_adjoint (σ : Fin s₁ → Fin s) (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.restrict σ (InfinitesimalGaugeAlgebra.adjointAction g ξ) = InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g) (InfinitesimalGaugeAlgebra.restrict σ ξ) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, GaugeAlgebraBracketFormulas.adjointAction_def, restrict_ofAmbientAlgebra]; rfl

def restrictFactorsCLM (σ : Fin s₁ → Fin s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s₁ :=
  (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ)).prod
    ((ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) (σ b)) ∘L
      ContinuousLinearMap.snd ℝ (Fin r → ℍ) (Fin s → ℂ))

theorem potentialRestrict_apply (σ : Fin s₁ → Fin s) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    GaugePotential.restrict σ A x i = InfinitesimalGaugeAlgebra.restrict σ (A x i) := cotangentTensorMap_one_apply _ _ _

theorem potentialRestrict_gaugeTransform (σ : Fin s₁ → Fin s) (e : Frame) {g : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) :
    GaugePotential.restrict σ (gaugeTransform e g A) x = gaugeTransform e (fun y => GaugeAmbientAlgebra.restrict σ (g y)) (GaugePotential.restrict σ A) x := by
  refine PiLp.ext fun i => ?_
  have hd : e.directionalDeriv i (fun y => GaugeAmbientAlgebra.restrict σ (g y)) x = GaugeAmbientAlgebra.restrict σ (e.directionalDeriv i g x) := Frame.directionalDeriv_continuousLinearMap (restrictFactorsCLM σ) hg i
  simp only [potentialRestrict_apply, gaugeTransform, PiLp.toLp_apply]
  rw [map_sub, restrict_adjoint, restrict_ofAmbientAlgebra, hd]; rfl

theorem gaugeTransform_congr {e e' : Frame} (g : RealFourSpace → GaugeAmbientAlgebra r s) {A A' : GaugePotential r s} {x : RealFourSpace} (he : e x = e' x)
    (hA : A x = A' x) : gaugeTransform e g A x = gaugeTransform e' g A' x := by
  simp only [gaugeTransform, Frame.directionalDeriv, Frame.basisVector, he, hA]

theorem orthogonalSumMap_apply {W₁ W₂ W₃ W₄ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃]
    [NormedAddCommGroup W₄] [InnerProductSpace ℝ W₄] (f : W₁ →L[ℝ] W₂) (g : W₃ →L[ℝ] W₄) (a : W₁) (b : W₃) :
    orthogonalSumMap f g (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (f a, g b) := rfl

theorem selfDualTensorMap_one_apply {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] (κ : W₁ →L[ℝ] W₂) (w : SelfDualTensor W₁) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

section
variable {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s} {ι : V₁ →L[ℝ] V}
  {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}

theorem gaugeToFibreAlgebra_components [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g ∧ (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g ∧ (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  obtain ⟨-, h2, h3, h4⟩ := h15 g (InfinitesimalGaugeAlgebra.adjointAction g) (P.groupAction g) (P.groupAction g)
  exact ⟨h2, h3, h4⟩

theorem restrict_actOnConfig [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (g : GaugeAmbientAlgebra r s)
    (u : ConfigurationFibre r s V) :
    orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ)) ρ ((P.gaugeToFibreAlgebra g).actOnConfig u) = (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g)).actOnConfig (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ)) ρ u) := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨ha, hp, -⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  obtain ⟨ha₁, hp₁, -⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.2.1 (GaugeAmbientAlgebra.restrict σ g)
  simp only [FibreAlgebra.actOnConfig, ha, hp, ha₁, hp₁, orthogonalSumMap_apply]
  show WithLp.toLp 2 (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst), ρ (P.groupAction g u.snd)) =
    WithLp.toLp 2 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g)) (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) u.fst), P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ u.snd))
  congr 2
  · refine PiLp.ext fun i => ?_
    simp only [oneFormMap, cotangentTensorMap_one_apply, restrict_adjoint]
  · exact (h5 g _).1

theorem circleComponent_actOnConfig_of_mem_unitary [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u : ConfigurationFibre r s V) :
    oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ((P.gaugeToFibreAlgebra g).actOnConfig u).fst = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) u.fst := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨ha, -, -⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  simp only [FibreAlgebra.actOnConfig, ha]
  show oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst) = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) u.fst
  refine PiLp.ext fun i => ?_
  simp only [oneFormMap, cotangentTensorMap_one_apply, (h8 g hg _).2.1]

theorem passiveProjection_actOnConfig [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (g : GaugeAmbientAlgebra r s)
    (u : ConfigurationFibre r s V) : ρ' ((P.gaugeToFibreAlgebra g).actOnConfig u).snd = Q.groupAction g (ρ' u.snd) := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨-, hp, -⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  simp only [FibreAlgebra.actOnConfig, hp]
  exact (h5 g _).2

theorem restrict_actOnEquation [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (g : GaugeAmbientAlgebra r s)
    (y : EquationFibre r s V) :
    orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ)) ρ ((P.gaugeToFibreAlgebra g).actOnEquation y) =
      (P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g)).actOnEquation (orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ)) ρ y) := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨ha, -, hm⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  obtain ⟨ha₁, -, hm₁⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.2.1 (GaugeAmbientAlgebra.restrict σ g)
  simp only [FibreAlgebra.actOnEquation, ha, hm, ha₁, hm₁, orthogonalSumMap_apply]
  show WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst), ρ (P.groupAction g y.snd)) =
    WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (GaugeAmbientAlgebra.restrict σ g)) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) y.fst), P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ y.snd))
  congr 2
  · refine PiLp.ext fun i => ?_
    simp only [selfDualTensorMap_one_apply, restrict_adjoint]
  · exact (h5 g _).1

theorem circleComponent_actOnEquation_of_mem_unitary [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (y : EquationFibre r s V) :
    selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) ((P.gaugeToFibreAlgebra g).actOnEquation y).fst = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) y.fst := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨ha, -, -⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  simp only [FibreAlgebra.actOnEquation, ha]
  show selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst) = selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.circleFactorCoord b₀) y.fst
  refine PiLp.ext fun i => ?_
  simp only [selfDualTensorMap_one_apply, (h8 g hg _).2.1]

theorem passiveProjection_actOnEquation [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) (g : GaugeAmbientAlgebra r s)
    (y : EquationFibre r s V) : ρ' ((P.gaugeToFibreAlgebra g).actOnEquation y).snd = Q.groupAction g (ρ' y.snd) := by
  obtain ⟨-, -, -, -, h5, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  obtain ⟨-, -, hm⟩ := gaugeToFibreAlgebra_components hpas.isQuaternionicUnitary.1 g
  simp only [FibreAlgebra.actOnEquation, hm]
  exact (h5 g _).2

theorem restrict_gaugeToFibreAlgebra_of_mem_unitary [Fact PassiveBlockFibreAlgebra] (hpas : IsSplitWithCircleFactor P P₁ σ ι ρ Q ι' ρ' b₀) {g : GaugeAmbientAlgebra r s}
    (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : FibreAlgebra.restrict σ ι ρ (P.gaugeToFibreAlgebra g) = P₁.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict σ g) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hpas
  exact (h8 g hg 0).2.2
end

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.infinitesimalScale.CompletedLevel 7) G} {val : G → 𝒮.algebraScale.CompletedLevel (7 + 2)}

theorem bilinearExtension_toCompletedLevel [Fact ContinuousExtensionProperties] {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    [AddCommGroup S''] [Module ℝ S''] (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j k Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j k Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v) :=
  (((Fact.out : ContinuousExtensionProperties) S σ S' σ' i j).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' k).2.1 Q h u v

theorem denseRange_toCompletedLevel [Fact ContinuousExtensionProperties] {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) :
    DenseRange (σ.toCompletedLevel k) := ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

theorem injective_toCompletedLevel [Fact ContinuousExtensionProperties] {S : Type} [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S) (k : ℕ) :
    Function.Injective (σ.toCompletedLevel k) := ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

theorem action_eq_configAction_add_action_zero (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (γ : G) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    𝒢.action t γ x = 𝒢.configurationAction γ x + 𝒢.action t γ 0 := by
  rw [hR.action_eq, hR.action_eq, map_zero, zero_add]

theorem configAction_toCompletedLevel [Fact ContinuousExtensionProperties] (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {γ : G} {w : SA}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (7 + 2) w) (u : SX) :
    𝒢.configurationAction γ (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.configRep w u) := by
  rw [hR.configurationAction_eq, hγ]
  exact bilinearExtension_toCompletedLevel _ _ _ _ _ _ _ (hV.configRep_isTameBilinear (7 + 2) (7 + 1) (by norm_num) (by norm_num)).1 w u

theorem equationAction_toCompletedLevel [Fact ContinuousExtensionProperties] (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {γ : G} {w : SA}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (7 + 2) w) (y : SY) :
    𝒢.equationAction γ (𝒮.equationScale.toCompletedLevel 7 y) = 𝒮.equationScale.toCompletedLevel 7 (𝒮.equationRep w y) := by
  rw [hR.equationAction_eq, hγ]
  exact bilinearExtension_toCompletedLevel _ _ _ _ _ _ _ (hV.equationRep_isTameBilinear (7 + 2) 7 (by norm_num) (by norm_num)).1 w y

theorem action_zero_eq_toCompletedLevel [Fact LevelCompletionExtendsSmoothData] (hV : 𝒮.IsAdmissible) (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) {γ : G} {w : SA}
    (hγ : val γ = 𝒮.algebraScale.toCompletedLevel (7 + 2) w) (t : ℝ) :
    𝒢.action t γ 0 = 𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAction t w 0) := by
  obtain ⟨-, h2, -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have := (h2 w γ hγ).2.1 t 0
  rwa [map_zero] at this
end

theorem smoothSections_ext {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W₁ : Type}
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] {κ : TransitionCocycle 𝒜 W₁} {u v : κ.smoothSections}
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem exists_section_of_isPointwise {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W₁ W₂ : Type}
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
    {κ : TransitionCocycle 𝒜 W₁} {κ' : TransitionCocycle 𝒜 W₂} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {j k : ℕ} {L : W₁ → W₂}
    {T : σ.CompletedLevel j → σ'.CompletedLevel k} (h : ExtendsFibreMap σ σ' j k L T) (u : κ.smoothSections) :
    ∃ v : κ'.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = L (u.1 a x)) ∧ T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k v := by
  obtain ⟨v, hv, he⟩ := h u
  exact ⟨v, fun a x hx => hv a hx, he⟩

theorem snd_snd_map_eq_map_symm_snd_snd_of_pointwise {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W0 W1 W2 W3 : Type}
    [NormedAddCommGroup W0] [InnerProductSpace ℝ W0] [NormedAddCommGroup W1] [InnerProductSpace ℝ W1]
    [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [NormedAddCommGroup W3] [InnerProductSpace ℝ W3]
    {κ0 : TransitionCocycle 𝒜 W0} {κ1 : TransitionCocycle 𝒜 W1} {κ2 : TransitionCocycle 𝒜 W2} {κ3 : TransitionCocycle 𝒜 W3} {σ0 : InnerProductScale κ0.smoothSections}
    {σ1 : InnerProductScale κ1.smoothSections} {σ2 : InnerProductScale κ2.smoothSections} {σ3 : InnerProductScale κ3.smoothSections} {j : ℕ}
    (e : σ0.CompletedLevel j ≃L[ℝ] (σ1.CompletedLevel j × σ2.CompletedLevel j × σ3.CompletedLevel j)) {p : W0 → W3}
    (he : ExtendsFibreMap σ0 σ3 j j p fun z => (e z).2.2)
    (hs : ∀ u v w, ∃ z, e (σ0.toCompletedLevel j z) = (σ1.toCompletedLevel j u, σ2.toCompletedLevel j v, σ3.toCompletedLevel j w))
    (hinj : Function.Injective (σ3.toCompletedLevel j)) (A : σ0.CompletedLevel j → σ0.CompletedLevel j) (R : κ0.smoothSections → κ0.smoothSections)
    (hA : ∀ u, A (σ0.toCompletedLevel j u) = σ0.toCompletedLevel j (R u)) (q : Fin 𝒜.numCharts → RealFourSpace → W3 → W3)
    (hR : ∀ u a, ∀ x ∈ 𝒜.chartTarget a, p ((R u).1 a x) = q a x (p (u.1 a x))) (u : κ0.smoothSections) :
    (e (A (σ0.toCompletedLevel j u))).2.2 = (e (A (e.symm (0, 0, (e (σ0.toCompletedLevel j u)).2.2)))).2.2 := by
  obtain ⟨s₀, hs₀, hes₀⟩ := exists_section_of_isPointwise he u
  obtain ⟨z, hz⟩ := hs 0 0 s₀
  obtain ⟨s₂, hs₂, hes₂⟩ := exists_section_of_isPointwise he z
  obtain ⟨v, hv, hev⟩ := exists_section_of_isPointwise he (R u)
  obtain ⟨v', hv', hev'⟩ := exists_section_of_isPointwise he (R z)
  have h20 : s₂ = s₀ := by
    apply hinj
    rw [← hes₂, hz]
  have hsymm : e.symm (0, 0, σ3.toCompletedLevel j s₀) = σ0.toCompletedLevel j z := by
    rw [← e.symm_apply_apply (σ0.toCompletedLevel j z), hz, map_zero, map_zero]
  rw [hes₀, hsymm, hA, hA, hev, hev']
  congr 1
  apply smoothSections_ext
  intro a x hx
  rw [hv a x hx, hv' a x hx, hR u a x hx, hR z a x hx, ← hs₀ a x hx, ← hs₂ a x hx, h20]

theorem map_apply_comm_of_pointwise {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {W0 W1 : Type}
    [NormedAddCommGroup W0] [InnerProductSpace ℝ W0] [NormedAddCommGroup W1] [InnerProductSpace ℝ W1]
    {κ0 : TransitionCocycle 𝒜 W0} {κ1 : TransitionCocycle 𝒜 W1} {σ0 : InnerProductScale κ0.smoothSections} {σ1 : InnerProductScale κ1.smoothSections} {j : ℕ} {p : W0 → W1}
    {f : σ0.CompletedLevel j → σ1.CompletedLevel j} (hf : ExtendsFibreMap σ0 σ1 j j p f) (A : σ0.CompletedLevel j → σ0.CompletedLevel j) (R : κ0.smoothSections → κ0.smoothSections)
    (hA : ∀ u, A (σ0.toCompletedLevel j u) = σ0.toCompletedLevel j (R u)) (A₁ : σ1.CompletedLevel j → σ1.CompletedLevel j) (R₁ : κ1.smoothSections → κ1.smoothSections)
    (hA₁ : ∀ v, A₁ (σ1.toCompletedLevel j v) = σ1.toCompletedLevel j (R₁ v))
    (hR : ∀ u v, (∀ a, ∀ x ∈ 𝒜.chartTarget a, v.1 a x = p (u.1 a x)) → ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      p ((R u).1 a x) = (R₁ v).1 a x) (u : κ0.smoothSections) :
    f (A (σ0.toCompletedLevel j u)) = A₁ (f (σ0.toCompletedLevel j u)) := by
  obtain ⟨v₀, hv₀, he₀⟩ := exists_section_of_isPointwise hf u
  obtain ⟨v, hv, he⟩ := exists_section_of_isPointwise hf (R u)
  rw [hA, he, he₀, hA₁]
  congr 1
  apply smoothSections_ext
  intro a x hx
  rw [hv a x hx, hR u v₀ hv₀ a x hx]

theorem fibre_restriction_eq_of_gauge_restrict (σ : Fin s₁ → Fin s) (ρ : V →L[ℝ] V₁) {e e₁ : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) {A : GaugePotential r s} {A₁ : GaugePotential r s₁} (hA₁ : A₁ x = GaugePotential.restrict σ A x)
    (he : e₁ x = e x) {p : ConfigurationFibre r s V} {p₁ : ConfigurationFibre r s₁ V₁} (hp1 : A x + p.fst = gaugeTransform e g A x)
    (hp2 : p.snd = 0) (hq1 : A₁ x + p₁.fst = gaugeTransform e₁ (fun y => GaugeAmbientAlgebra.restrict σ (g y)) A₁ x)
    (hq2 : p₁.snd = 0) : orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict σ)) ρ p = p₁ := by
  have hpf : p.fst = gaugeTransform e g A x - A x := by rw [← hp1]; abel
  have hqf : p₁.fst = gaugeTransform e₁ (fun y => GaugeAmbientAlgebra.restrict σ (g y)) A₁ x - A₁ x := by rw [← hq1]; abel
  rw [show p = WithLp.toLp 2 (p.fst, p.snd) from rfl, orthogonalSumMap_apply]
  show _ = WithLp.toLp 2 (p₁.fst, p₁.snd)
  rw [hpf, hp2, hqf, hq2, map_zero, map_sub]
  congr 2
  have h1 : oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) (gaugeTransform e g A x) = GaugePotential.restrict σ (gaugeTransform e g A) x := rfl
  have h2 : oneFormMap (InfinitesimalGaugeAlgebra.restrict σ) (A x) = A₁ x := hA₁.symm
  rw [h1, h2, potentialRestrict_gaugeTransform σ e A hg, gaugeTransform_congr _ he.symm hA₁.symm]
end GaugeActionRestriction
end MonopoleEquations
