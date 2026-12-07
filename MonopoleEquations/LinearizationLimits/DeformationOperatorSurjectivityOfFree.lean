import MonopoleEquations.LinearizationLimits.DeformationAdjointOrthogonalSum
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationAdjointSurjectivity

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
theorem fst_add (p q : OrthogonalSum W W') : (p + q).fst = p.fst + q.fst := map_add (orthogonalSumFst W W') p q
theorem snd_add (p q : OrthogonalSum W W') : (p + q).snd = p.snd + q.snd := map_add (orthogonalSumSnd W W') p q
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem eq_sum_smul_basisVector (ξ : InfinitesimalGaugeAlgebra r s) : ξ = ∑ α, ξ α • InfinitesimalGaugeAlgebra.basisVector α := by
  have := (EuclideanSpace.basisFun (GaugeAlgebraBasisIndex r s) ℝ).toBasis.sum_repr ξ
  simpa [InfinitesimalGaugeAlgebra.basisVector, -Fintype.sum_sum_type] using this.symm

theorem inner_infinitesimalActionDual (ξ : InfinitesimalGaugeAlgebra r s) (v w : V) : ⟪ξ, P.infinitesimalActionDual v w⟫ = ⟪P.infinitesimalAction ξ v, w⟫ := by
  conv_rhs => rw [eq_sum_smul_basisVector ξ]
  simp [QuaternionicRepresentation.infinitesimalActionDual, PiLp.inner_apply, map_sum, sum_inner, inner_smul_left, mul_comm, -Fintype.sum_sum_type]

theorem infinitesimalActionDual_zero_right (v : V) : P.infinitesimalActionDual v 0 = 0 := by ext α; simp [QuaternionicRepresentation.infinitesimalActionDual]
theorem infinitesimalActionDual_add_right (v w w' : V) : P.infinitesimalActionDual v (w + w') = P.infinitesimalActionDual v w + P.infinitesimalActionDual v w' := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_add_right]
theorem infinitesimalActionDual_smul_right (v w : V) (k : ℝ) : P.infinitesimalActionDual v (k • w) = k • P.infinitesimalActionDual v w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_smul_right]
theorem infinitesimalActionDual_neg_right (v w : V) : P.infinitesimalActionDual v (-w) = -P.infinitesimalActionDual v w := by
  ext α; simp [QuaternionicRepresentation.infinitesimalActionDual, inner_neg_right]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothSection_infinitesimalAction_matterField [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c)
    {ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)} (hξ : B.adjointCocycle.IsSmoothSection ξ) : B.positiveActionCocycle.IsSmoothSection fun a x => P.infinitesimalAction (ξ a x) (c.matterField a x) := by
  have hMet : M.HasSmoothGaugeOperations 0 := (@Fact.out HasSmoothOperations _) M 0 hP
  have hC1 := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) B.positiveActionCocycle
  have hC := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((B.adjointCocycle.cotangentTensor M.frameGeometry).orthogonalSum B.positiveActionCocycle) B.positiveActionCocycle
  have := hC.isSmoothSection_map hC1.hom_orthogonalSumSnd (hMet.isSmoothSection_infinitesimalGaugeAction hc hξ)
  simpa [QuaternionicRepresentation.infinitesimalGaugeAction, orthogonalSumSnd] using this

theorem l2Inner_deformationOperator_fst_eq_neg [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact IntegrationByPartsIdentities]
    [Fact CodiffSelfDualIdentities] [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c)
    (ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (hξ : B.adjointCocycle.IsSmoothSection ξ) (hu : B.configCocycle.IsSmoothSection u) :
    M.l2Inner ξ (fun a x => (P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.fst) =
      -M.l2Inner (fun a => P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a)) u := by
  have hMA : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hBA : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  have hMet : M.HasSmoothGaugeOperations 0 := (@Fact.out HasSmoothOperations _) M 0 hP
  have hconn := hMet.adjointConnection_isMetricConnection hc.isConnection
  have hCA := ((@Fact.out HasMetricConnectionCalculus _) M.frameGeometry).2.2 B.adjointCocycle (fun a => adjointConnection (c.potential a)) B.adjointCocycle
    (fun a => adjointConnection (c.potential a)) hBA.adjointCocycle_isOrthogonalCocycle hconn
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  have hX := (hD.2.2.2.2.2.2.1 u).1 hu
  have hw : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsSmoothSection (fun a x => (u a x).fst) := hX.1
  have hcov := hCA.isSmoothSection_covariantDeriv hξ
  have hdvg := hCA.isSmoothSection_divergence hw
  have hCAd := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.adjointCocycle B.adjointCocycle
  have hCT := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (B.adjointCocycle.cotangentTensor M.frameGeometry) (B.adjointCocycle.cotangentTensor M.frameGeometry)
  have hCP := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hTv : (B.adjointCocycle.cotangentTensor M.frameGeometry).IsOrthogonalCocycle := hCAd.cotangentTensor_isOrthogonalCocycle hBA.adjointCocycle_isOrthogonalCocycle
  have c1 : 𝒜.IsContinuous fun a x => ⟪covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (ξ a) x, (u a x).fst⟫ :=
    (hCT.isSmooth_inner hTv hcov hw).1
  have c2 : 𝒜.IsContinuous fun a x => ⟪ξ a x, divergence (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x⟫ :=
    (hCAd.isSmooth_inner hBA.adjointCocycle_isOrthogonalCocycle hξ hdvg).1
  have c3 : 𝒜.IsContinuous fun a x => ⟪P.infinitesimalAction (ξ a x) (c.matterField a x), (u a x).snd⟫ :=
    (hCP.isSmooth_inner hBA.positiveActionCocycle_isOrthogonalCocycle (isSmoothSection_infinitesimalAction_matterField M hP hc hξ) hX.2).1
  have ibp := ((@Fact.out IntegrationByPartsIdentities _) M.frameGeometry B.adjointCocycle (fun a => adjointConnection (c.potential a)) hBA.adjointCocycle_isOrthogonalCocycle hconn).1 ξ
    (fun a x => (u a x).fst) hξ hw
  have eL : ∀ a x, ⟪ξ a x, (P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.fst⟫ =
      (-1) * (⟪ξ a x, divergence (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x⟫ +
        ⟪P.infinitesimalAction (ξ a x) (c.matterField a x), (u a x).snd⟫) := by
    intro a x
    have h := ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x).1
    simp [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, h, inner_sub_right, inner_neg_right, inner_add_right, inner_infinitesimalActionDual]
    ring
  have eR : ∀ a x, ⟪P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x, u a x⟫ =
      ⟪P.infinitesimalAction (ξ a x) (c.matterField a x), (u a x).snd⟫ -
        ⟪covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (ξ a) x, (u a x).fst⟫ := by
    intro a x
    simp [QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.prod_inner_apply, inner_neg_left]
    ring
  unfold CompatibleMetric.l2Inner
  simp only [eL, eR]
  rw [hMA.integral_const_mul, hMA.integral_add c2 c3, hMA.integral_sub c3 c1]
  have ibp' : M.frameGeometry.integral (fun a x => ⟪covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (ξ a) x, (u a x).fst⟫) =
      -M.frameGeometry.integral (fun a x => ⟪ξ a x, divergence (M.frame a) (adjointConnection (c.potential a)) (fun y => (u a y).fst) x⟫) := ibp
  rw [ibp']
  ring

theorem divergence_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (x : RealFourSpace) :
    divergence e Γ (fun _ => (0 : CotangentTensor W)) x = 0 := by
  simp [divergence, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem exists_deformationOperator_fst_eq_of_free [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold]
    [Fact CodiffSelfDualIdentities] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (c : Configuration 𝒜 r s V) (hc : M.IsSmoothConfiguration c)
    (hfree : ∀ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0) → ξ = 0)
    (σ1 : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s)) (hσ1 : σ1 ∈ B.adjointCocycle.smoothSections) :
    ∃ u ∈ B.configCocycle.smoothSections, 𝒜.EqOnTargets σ1 fun a x => (P.deformationOperator 0 (M.frame a) (c.potential a) (c.matterField a) (u a) x).fst.fst := by
  obtain ⟨Dp, Dm, σ, hDp, hDm, hL2, hker, hE⟩ := exists_deformationLinearMaps_of_isConnection M hP c.potential hc.isConnection
  have hMet : M.HasSmoothGaugeOperations 0 := (@Fact.out HasSmoothOperations _) M 0 hP
  have hMA : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hD := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP
  let F : Submodule ℝ B.positiveFieldCocycle.smoothSections :=
    { carrier := {w | ∃ φ ∈ B.positiveActionCocycle.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, (w.1 a x).snd.fst = P.infinitesimalActionDual (c.matterField a x) (φ a x)}
      add_mem' := by
        rintro w w' ⟨φ, hφ, h⟩ ⟨φ', hφ', h'⟩
        exact ⟨φ + φ', B.positiveActionCocycle.smoothSections.add_mem hφ hφ', fun a x hx => by
          simp [h a x hx, h' a x hx, infinitesimalActionDual_add_right]⟩
      zero_mem' := ⟨0, B.positiveActionCocycle.smoothSections.zero_mem, fun a x _ => by simp [infinitesimalActionDual_zero_right]⟩
      smul_mem' := by
        rintro k w ⟨φ, hφ, h⟩
        exact ⟨k • φ, B.positiveActionCocycle.smoothSections.smul_mem k hφ, fun a x hx => by simp [h a x hx, infinitesimalActionDual_smul_right]⟩ }
  have hEt : LinearMap.range Dm ⊔ F = ⊤ := by
    refine hE _ le_sup_left fun y hy => ?_
    have hyc := isSmoothSection_components_of_mem_smoothSections M hP y.2
    let ξ : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s) := fun a x => (y.1 a x).snd.fst
    have hξ : ξ ∈ B.adjointCocycle.smoothSections := ⟨hyc.2.1, fun a x hx => by simp [ξ, y.2.2 a x hx]⟩
    let φ : 𝒜.LocalFamily V := fun a x => P.infinitesimalAction (ξ a x) (c.matterField a x)
    have hφs : B.positiveActionCocycle.IsSmoothSection φ := isSmoothSection_infinitesimalAction_matterField M hP hc hξ.1
    have hφz : ∀ a x, x ∉ 𝒜.chartTarget a → φ a x = 0 := fun a x hx => by simp [φ, hξ.2 a x hx]
    have hm : B.adjointCocycle.IsSmoothSection fun a x => P.infinitesimalActionDual (c.matterField a x) (φ a x) := hMet.isSmoothSection_infinitesimalActionDual hc.isSmoothSection hφs
    have hs := orthogonalSumMk_mem_smoothSections M hP hyc.1 hm hyc.2.2 (fun a x hx =>
      ⟨by simp [y.2.2 a x hx], by simp [hφz a x hx, infinitesimalActionDual_zero_right], by simp [y.2.2 a x hx]⟩)
    have hsF : (⟨_, hs⟩ : B.positiveFieldCocycle.smoothSections) ∈ F := ⟨φ, ⟨hφs, hφz⟩, fun a x _ => rfl⟩
    have h0 := hy _ (Submodule.mem_sup_right hsF)
    rw [hL2] at h0
    have hpt : ∀ a x, ⟪y.1 a x, orthogonalSumMk ((y.1 a x).fst) (orthogonalSumMk (P.infinitesimalActionDual (c.matterField a x) (φ a x)) (y.1 a x).snd.snd)⟫ =
        ‖(y.1 a x).fst‖ ^ 2 + ‖φ a x‖ ^ 2 + ‖(y.1 a x).snd.snd‖ ^ 2 := by
      intro a x
      simp only [inner_orthogonalSum, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_infinitesimalActionDual, real_inner_self_eq_norm_sq]
      have e : P.infinitesimalAction ((y.1 a x).snd.fst) (c.matterField a x) = φ a x := rfl
      rw [e, real_inner_self_eq_norm_sq]
      ring
    have hCW := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
    have hz := hMA.eq_zero_of_integral_nonpos (hCW.isSmooth_inner hD.1 y.2.1 hs.1).1 (fun a x _ => by
      rw [hpt]; positivity) (le_of_eq h0)
    have hy0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (y.1 a x).fst = 0 ∧ φ a x = 0 ∧ (y.1 a x).snd.snd = 0 := by
      intro a x hx
      have h := hz a x hx
      rw [hpt] at h
      have h1 := sq_nonneg ‖(y.1 a x).fst‖
      have h2 := sq_nonneg ‖φ a x‖
      have h3 := sq_nonneg ‖(y.1 a x).snd.snd‖
      refine ⟨?_, ?_, ?_⟩ <;> apply norm_eq_zero.1 <;> apply pow_eq_zero_iff (two_ne_zero) |>.1 <;> linarith
    have hyfst : ∀ a x, (y.1 a x).fst = 0 := fun a x => by
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact (hy0 a x hx).1
      · simp [y.2.2 a x hx]
    have hysnd : ∀ a x, (y.1 a x).snd.snd = 0 := fun a x => by
      by_cases hx : x ∈ 𝒜.chartTarget a
      · exact (hy0 a x hx).2.2
      · simp [y.2.2 a x hx]
    have h1 : Dp y = 0 := hker y fun χ => hy _ (Submodule.mem_sup_left ⟨χ, rfl⟩)
    have hcov : ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (ξ a) x = 0 := by
      intro a x hx
      have h2 := hDp y a hx
      rw [h1] at h2
      have h3 : P.unperturbedDeformationOperator (M.frame a) (c.potential a) (y.1 a) x = 0 := by simpa [CompatibleMetric.localDeformationOperator] using h2.symm
      have h4 : QuaternionicRepresentation.codiffSelfDualAdjoint (M.frame a) (c.potential a) (fun z => (y.1 a z).snd) x = 0 := by
        have := congrArg (orthogonalSumSnd _ _) h3
        simpa [QuaternionicRepresentation.unperturbedDeformationOperator, orthogonalSumSnd] using this
      have hfun : (fun z => (y.1 a z).snd) = fun z => WithLp.toLp 2 (ξ a z, (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s))) := by
        funext z
        apply orthogonalSum_ext
        · rfl
        · exact hysnd a z
      have hdiff : DifferentiableAt ℝ (ξ a) x :=
        ((hξ.1.1 a).differentiableOn (by simp)).differentiableAt ((𝒜.chart a).open_target.mem_nhds hx)
      have h5 := ((Fact.out : CodiffSelfDualIdentities).neg_firstOrderOperator_adjoint_eq (M.frame a) (adjointConnection (c.potential a)) (ξ a) (fun _ => 0) x hdiff
        (differentiableAt_const _)).1
      rw [QuaternionicRepresentation.codiffSelfDualAdjoint, hfun, Pi.neg_apply] at h4
      rw [h4] at h5
      simpa [divergence_zero] using h5.symm
    have hinf : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.infinitesimalGaugeAction (M.frame a) (c.potential a) (c.matterField a) (ξ a) x = 0 := by
      intro a x hx
      have hφ0 : P.infinitesimalAction (ξ a x) (c.matterField a x) = 0 := (hy0 a x hx).2.1
      simp [QuaternionicRepresentation.infinitesimalGaugeAction, hcov a x hx, hφ0]
    have hξ0 := hfree ξ hξ hinf
    ext1
    funext a x
    simp only [Submodule.coe_zero, Pi.zero_apply]
    by_cases hx : x ∈ 𝒜.chartTarget a
    · apply orthogonalSum_ext
      · simpa using hyfst a x
      · apply orthogonalSum_ext
        · simpa [ξ] using congrFun (congrFun hξ0 a) x
        · simpa using hysnd a x
    · exact y.2.2 a x hx
  have hts := orthogonalSumMk_mem_smoothSections M hP (isSmoothSection_zero M.frameGeometry B.positiveActionCocycle) hσ1.1 (isSmoothSection_zero M.frameGeometry (B.selfDualCocycle B.adjointCocycle))
    (fun a x hx => ⟨rfl, hσ1.2 a x hx, rfl⟩)
  have hmem : (⟨_, hts⟩ : B.positiveFieldCocycle.smoothSections) ∈ LinearMap.range Dm ⊔ F := hEt ▸ Submodule.mem_top
  obtain ⟨y, ⟨χ, rfl⟩, z, ⟨φ, hφ, hzφ⟩, hyz⟩ := Submodule.mem_sup.1 hmem
  have hχ := (hD.2.2.2.2.2.1 χ.1).1 χ.2.1
  have hCP := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry B.positiveActionCocycle B.positiveActionCocycle
  have hu : (fun a x => orthogonalSumMk (χ.1 a x).snd (-φ a x)) ∈ B.configCocycle.smoothSections :=
    ⟨(hD.2.2.2.2.2.2.1 _).2 ⟨by simpa using hχ.2, by simpa using hCP.isSmoothSection_neg hφ.1⟩,
      fun a x hx => by simp [χ.2.2 a x hx, hφ.2 a x hx, orthogonalSumMk_zero]⟩
  refine ⟨_, hu, fun a x hx => ?_⟩
  have e1 : (Dm χ).1 a x + z.1 a x = orthogonalSumMk 0 (orthogonalSumMk (σ1 a x) 0) :=
    congrArg (fun w : B.positiveFieldCocycle.smoothSections => w.1 a x) hyz
  have e2 := congrArg (fun p : DeformationDomainFiber r s V => p.snd.fst) e1
  simp only [snd_add, fst_add, orthogonalSumMk_fst, orthogonalSumMk_snd] at e2
  rw [hDm χ a hx, hzφ a x hx] at e2
  rw [← e2]
  simp [CompatibleMetric.localDeformationAdjoint, QuaternionicRepresentation.adjointChiralCodiffOperator, QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, infinitesimalActionDual_neg_right]

end DeformationAdjointSurjectivity

theorem deformationOperator_fst_surjective_of_free [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact CodiffSelfDualIdentities] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegrationByPartsIdentities] : DeformationOperatorGaugePartSurjective := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP c hc
  exact ⟨fun hfree σ1 hσ1 => DeformationAdjointSurjectivity.exists_deformationOperator_fst_eq_of_free M hP c hc hfree σ1 hσ1,
    fun ξ u hξ hu => DeformationAdjointSurjectivity.l2Inner_deformationOperator_fst_eq_neg M hP c hc ξ u hξ hu⟩

instance instFactGaugeActionFree
    [Fact ExistsResolventOnSections] [Fact ExistsCoordinateScale] [Fact SubmoduleGeEllipticRangeEqTop] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact CodiffSelfDualIdentities] [Fact HasMetricConnectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact IntegrationByPartsIdentities] : Fact DeformationOperatorGaugePartSurjective := ⟨deformationOperator_fst_surjective_of_free⟩

end MonopoleEquations
