import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualTensorSections

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiffOn_cotangentTensorMap_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {O : E → (RealFourSpace →L[ℝ] RealFourSpace)} {v : E → CotangentTensor W} (hO : ContDiffOn ℝ ∞ O U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (O y) (ContinuousLinearMap.id ℝ W) (v y)) U := by
  rw [contDiffOn_piLp_iff]
  intro i
  simp only [cotangentTensorMap_apply, ContinuousLinearMap.id_apply]
  refine ContDiffOn.sum fun j _ => ContDiffOn.smul ?_ ?_
  · exact contDiffOn_piLp_iff.1 (hO.clm_apply contDiffOn_const) j
  · exact contDiffOn_piLp_iff.1 hv j

theorem changeFrame_self {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {U : Set RealFourSpace} (he : e.IsSmoothOn U) (A : RealFourSpace → CotangentTensor W) {x : RealFourSpace} (hx : x ∈ U) :
    changeFrame e e A x = A x := by
  have h1 : e.coframe x ∘L e x = 1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [he.coframe_apply_frame hx]
  unfold changeFrame
  rw [h1]
  refine PiLp.ext fun i => ?_
  rw [cotangentTensorMap_one_apply]
  rfl

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul, Finset.sum_ite_eq]

theorem selfDualTensorMap_congr {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (q : ℍ) {κ κ' : W →L[ℝ] W'} (w : SelfDualTensor W)
    (h : ∀ b, κ (w b) = κ' (w b)) : selfDualTensorMap q κ w = selfDualTensorMap q κ' w := by
  refine PiLp.ext fun a => ?_
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, h]

theorem adjointAction_apply_eq_of_selfDualTensorMap_eq {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} {g : GaugeAmbientAlgebra r s} (h : selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w = w) (c : Fin 3) :
    InfinitesimalGaugeAlgebra.adjointAction g (w c) = w c := by
  have := congrArg (fun z : SelfDualTensor (InfinitesimalGaugeAlgebra r s) => z c) h
  simp only [selfDualTensorMap_one_apply] at this
  exact this

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.1, congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h.2⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}

theorem isSmoothSection_of_hasSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') {w : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))}
    (hw : (B.selfDualCocycle B.adjointCocycle).IsSmoothSection w)
    (hc : ∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (w a x) = w a x) :
    (B'.selfDualCocycle B'.adjointCocycle).IsSmoothSection w := by
  refine ⟨hw.1, fun a b x hx => ?_⟩
  rw [hw.2 a b x hx]
  simp only [LiftedPrincipalBundle.selfDualCocycle, LiftedPrincipalBundle.adjointCocycle, (h a b x hx).1]
  apply selfDualTensorMap_congr
  intro c
  rw [adjointAction_apply_eq_of_selfDualTensorMap_eq (hc b (𝒜.transition a b x) (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (snd_snd_mem_unitary (B.liftedTransition_mem_unitary a b x hx))) c,
    adjointAction_apply_eq_of_selfDualTensorMap_eq (hc b (𝒜.transition a b x) (SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x) (snd_snd_mem_unitary (B'.liftedTransition_mem_unitary a b x hx))) c]

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V]

theorem mk [Fact TopologicalChargeIndepMetric] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} (N : ℝ → CompatibleMetric B) (hN : CompatibleMetric.IsSmoothFamily N)
    (c : ℝ → GaugeFactor r s → ℝ) (hc : ContDiff ℝ ∞ c) (η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (smη : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => η z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a))
    (secη : ∀ t, (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (η t))
    (cenη : ∀ t a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η t a x) = η t a x)
    (A₀ : Fin 𝒜.numCharts → GaugePotential r s) (hA₀ : (N 0).IsConnection A₀) :
    ∃ 𝒟 : DeformationPath B, 𝒟.metric = N ∧ 𝒟.coupling = c ∧ 𝒟.perturbation = η ∧ 𝒜.EqOnTargets (𝒟.referencePotential 0) A₀ ∧
      ∀ t f, (N t).topologicalCharge f (𝒟.referencePotential t) = (N 0).topologicalCharge f A₀ := by
  have hCW : TopologicalChargeIndepMetric := @Fact.out TopologicalChargeIndepMetric _
  have h1 := fun t => (hCW hP).1 (N 0) (N t) A₀ hA₀
  refine ⟨DeformationPath.mk N c η (fun t a => changeFrame ((N 0).frame a) ((N t).frame a) (A₀ a)) hN hc smη secη cenη
    ?_ (fun t => (h1 t).1), rfl, rfl, rfl, ?_, ?_⟩
  · intro a
    unfold changeFrame
    exact contDiffOn_cotangentTensorMap_id
      ((((N 0).frame_isSmoothOn a).contDiffOn_coframe.comp contDiffOn_snd (fun z hz => hz.2)).clm_comp (hN a))
      ((hA₀.smooth a).comp contDiffOn_snd (fun z hz => hz.2))
  · intro a x hx
    exact changeFrame_self ((N 0).frame_isSmoothOn a) (A₀ a) hx
  · intro t f
    exact (h1 t).2 (fun a x hx => (hCW hP).2 N hN 0 t a x hx) _ ((h1 t).1) f

end SelfDualTensorSections

theorem existsDeformationPath [Fact TopologicalChargeIndepMetric] [Fact ExistsConnection] : ExistsDeformationPath := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B N c hP hN hc
  have hCW : TopologicalChargeIndepMetric := @Fact.out TopologicalChargeIndepMetric _
  have z1 : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (0 : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) z.1 a z.2)
      (Set.univ ×ˢ 𝒜.chartTarget a) := fun a => by simp only [Pi.zero_apply]; exact contDiffOn_const
  have z2 : ∀ t, (B.selfDualCocycle B.adjointCocycle).IsSmoothSection ((0 : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) t) := fun t =>
    ⟨fun a => by simp only [Pi.zero_apply]; exact contDiffOn_const, fun a b x _ => by simp⟩
  have z3 : ∀ t a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s),
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) ((0 : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) t a x) = (0 : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) t a x :=
    fun t a x g _ => by simp
  refine ⟨fun A₀ hA₀ => ?_, ?_, ?_, ?_⟩
  · exact SelfDualTensorSections.mk hP N hN c hc 0 z1 z2 z3 A₀ hA₀
  · obtain ⟨A₀, hA₀⟩ := (@Fact.out ExistsConnection _) (N 0) hP
    obtain ⟨𝒟, h1, h2, h3, -⟩ := SelfDualTensorSections.mk hP N hN c hc 0 z1 z2 z3 A₀ hA₀
    exact ⟨𝒟, h1, h2, h3⟩
  · intro t t' A A' hA hA' f
    exact ((hCW hP).1 (N t') (N t) A' hA').2 (fun a x hx => (hCW hP).2 N hN t' t a x hx) A hA f
  · intro B' h
    have hsib : ∀ M : ℝ → CompatibleMetric B, CompatibleMetric.IsSmoothFamily M → CompatibleMetric.IsSmoothFamily (fun t => (M t).ofSameSpinTransitions h) :=
      fun M hM => hM
    refine ⟨hsib N hN, fun 𝒟 => ?_⟩
    obtain ⟨A₀, hA₀⟩ := (@Fact.out ExistsConnection _) ((𝒟.metric 0).ofSameSpinTransitions h) hP
    obtain ⟨𝒟', h1, h2, h3, -⟩ := SelfDualTensorSections.mk hP (fun t => (𝒟.metric t).ofSameSpinTransitions h) (hsib _ 𝒟.isSmoothFamily_metric) 𝒟.coupling
      𝒟.contDiff_coupling 𝒟.perturbation 𝒟.contDiffOn_perturbation (fun t => SelfDualTensorSections.isSmoothSection_of_hasSameSpinTransitions h (𝒟.isSmoothSection_perturbation t) (𝒟.adjointAction_perturbation_eq t)) 𝒟.adjointAction_perturbation_eq A₀ hA₀
    exact ⟨𝒟', fun t => by rw [h1], h2, h3⟩

instance instFactExistsDeformationPath [Fact TopologicalChargeIndepMetric] [Fact ExistsConnection] : Fact ExistsDeformationPath :=
  ⟨existsDeformationPath⟩

end MonopoleEquations
