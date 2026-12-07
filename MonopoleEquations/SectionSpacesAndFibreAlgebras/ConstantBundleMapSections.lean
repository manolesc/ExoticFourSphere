import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChiralAdjointCoefficients
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointCoefficients

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'}

theorem smoothSections_ext (hM : LocalOperatorsExist) (hκ : κ.IsOrthogonalCocycle) {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) :
    u = v :=
  (hM X 𝒜 W κ hκ W κ hκ).1 u v fun a _ hx => h a _ hx

theorem exists_sectionMap_of_isConstantBundleMap (hM : LocalOperatorsExist) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (L : W →L[ℝ] W') (hL : κ.IsConstantBundleMap κ' L) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u a, ∀ x ∈ 𝒜.chartTarget a, (T u).1 a x = L (u.1 a x) :=
  (hM X 𝒜 W κ hκ W' κ' hκ').2.2.2.1 L hL

theorem integral_congr (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)
end

theorem inner_groupAction_of_mem_unitary {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v w : V) :
    ⟪P.groupAction g v, P.groupAction g w⟫ = ⟪v, w⟫ := by
  rw [hP.inner_groupAction_left]
  have h1 : P.groupAction (star g) (P.groupAction g w) = P.groupAction (star g * g) w := by rw [hP.groupAction_mul]; rfl
  rw [h1, (Unitary.mem_iff.1 hg).1, hP.groupAction_one]
  rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {Θ : B.SectionThickening p.numWords} {𝒮 : B.ScaledSystem}

theorem isConstantBundleMap_equation_negative : B.equationCocycle.IsConstantBundleMap B.negativeActionCocycle (orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V) := by
  intro a b x _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [LiftedPrincipalBundle.equationCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd]

theorem isConstantBundleMap_config_positive : B.configCocycle.IsConstantBundleMap B.positiveActionCocycle (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) := by
  intro a b x _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd]

theorem isConstantBundleMap_positive_config : B.positiveActionCocycle.IsConstantBundleMap B.configCocycle (orthogonalSumProd (0 : V →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) (ContinuousLinearMap.id ℝ V)) := by
  intro a b x _
  refine ContinuousLinearMap.ext fun v => ?_
  simp [LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumSnd, orthogonalSumFst]

theorem thickeningRep_bounded_and_multiplicative (hM : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hCB : CoordinateScaleBilinearBounds) (hCD : CoordinateScaleDifferentialBounds) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮)
    (hT : 𝒟.IsGeometricThickening p Θ) (hX : B.configCocycle.IsOrthogonalCocycle) (hY : B.equationCocycle.IsOrthogonalCocycle) (hA : B.fibreAlgebraCocycle.IsOrthogonalCocycle) (hMv : B.negativeActionCocycle.IsOrthogonalCocycle)
    (hPv : B.positiveActionCocycle.IsOrthogonalCocycle) :
    𝒮.algebraScale.IsTameBilinear Θ.sectionScale Θ.sectionScale Θ.sectionRep ∧ 𝒮.algebraScale.IsTameBilinear Θ.targetScale Θ.targetScale Θ.targetRep ∧
    ((∀ ψ, Θ.sectionRep 𝒮.one ψ = ψ) ∧ ∀ φ, Θ.targetRep 𝒮.one φ = φ) ∧
    (∀ g h, (∀ ψ, Θ.sectionRep (𝒮.mul g h) ψ = Θ.sectionRep g (Θ.sectionRep h ψ)) ∧
      ∀ φ, Θ.targetRep (𝒮.mul g h) φ = Θ.targetRep g (Θ.targetRep h φ)) ∧
    (∃ (pM : B.equationCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections) (iP : B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.configCocycle.smoothSections) (pP : B.configCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections),
      (∀ k, 𝒮.equationScale.IsBoundedLinear Θ.sectionScale k k pM) ∧ (∀ k, Θ.targetScale.IsBoundedLinear 𝒮.configScale k k iP) ∧ (∀ k, 𝒮.configScale.IsBoundedLinear Θ.targetScale k k pP) ∧
      (∀ g ψ, Θ.sectionRep g ψ = pM (𝒮.equationRep g (Θ.sectionInclusion ψ))) ∧ ∀ g φ, Θ.targetRep g φ = pP (𝒮.configRep g (iP φ))) ∧
    (∀ k, Θ.sectionScale.IsBoundedLinear 𝒮.equationScale k k Θ.sectionInclusion) ∧ ∀ g ψ, Θ.sectionInclusion (Θ.sectionRep g ψ) = 𝒮.equationRep g (Θ.sectionInclusion ψ) := by
  obtain ⟨-, -, -, -, -, ⟨Lp, hLp⟩, ⟨Lm, hLm⟩, -, -, -, -, -, -, -, hmk, -⟩ := hW r s V P hP
  have mkm : ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m := fun g a p m => (hmk g a p m).2.2.2
  have mkp : ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p := fun g a p m => (hmk g a p m).2.2.1
  have mulm : ∀ w w' : FibreAlgebra r s V, (w.mul w').negativePart = w.negativePart * w'.negativePart := fun w w' => by unfold FibreAlgebra.mul; exact mkm _ _ _ _
  have mulp : ∀ w w' : FibreAlgebra r s V, (w.mul w').positivePart = w.positivePart * w'.positivePart := fun w w' => by unfold FibreAlgebra.mul; exact mkp _ _ _ _
  obtain ⟨pM, hpM⟩ := exists_sectionMap_of_isConstantBundleMap hM hY hMv _ isConstantBundleMap_equation_negative
  obtain ⟨pP, hpP⟩ := exists_sectionMap_of_isConstantBundleMap hM hX hPv _ isConstantBundleMap_config_positive
  obtain ⟨iP, hiP⟩ := exists_sectionMap_of_isConstantBundleMap hM hPv hX _ isConstantBundleMap_positive_config
  refine ⟨isBoundedBilinear_of_pointwise hCB hA hMv hMv hG.algebraScale_isEquivalent hT.isEquivalentToCoordinateNorm_sectionScale hT.isEquivalentToCoordinateNorm_sectionScale Θ.sectionRep Lm fun g ψ a x hx => by
      rw [hT.negativeAction_apply g ψ a x hx, hLm],
    isBoundedBilinear_of_pointwise hCB hA hPv hPv hG.algebraScale_isEquivalent hT.isEquivalentToCoordinateNorm_positiveScale hT.isEquivalentToCoordinateNorm_positiveScale Θ.targetRep Lp fun g ψ a x hx => by
      rw [hT.positiveAction_apply g ψ a x hx, hLp],
    ⟨fun ψ => smoothSections_ext hM hMv fun a x hx => ?_, fun φ => smoothSections_ext hM hPv fun a x hx => ?_⟩,
    fun g h => ⟨fun ψ => smoothSections_ext hM hMv fun a x hx => ?_, fun φ => smoothSections_ext hM hPv fun a x hx => ?_⟩,
    ⟨pM, iP, pP, isBoundedLinear_of_pointwise hCD hY hMv hG.equationScale_isEquivalentToCoordinateNorm hT.isEquivalentToCoordinateNorm_sectionScale pM _ hpM, isBoundedLinear_of_pointwise hCD hPv hX hT.isEquivalentToCoordinateNorm_positiveScale hG.configScale_isEquivalentToCoordinateNorm iP _ hiP,
      isBoundedLinear_of_pointwise hCD hX hPv hG.configScale_isEquivalentToCoordinateNorm hT.isEquivalentToCoordinateNorm_positiveScale pP _ hpP, fun g ψ => smoothSections_ext hM hMv fun a x hx => ?_,
      fun g φ => smoothSections_ext hM hPv fun a x hx => ?_⟩,
    isBoundedLinear_of_pointwise hCD hMv hY hT.isEquivalentToCoordinateNorm_sectionScale hG.equationScale_isEquivalentToCoordinateNorm Θ.sectionInclusion (orthogonalSumProd 0 (ContinuousLinearMap.id ℝ V)) (fun ψ a x hx => by
      rw [hT.inclusion_apply ψ a x hx]; simp [orthogonalSumProd]),
    fun g ψ => smoothSections_ext hM hY fun a x hx => ?_⟩
  · rw [hT.negativeAction_apply _ ψ a x hx, hG.one_apply a x hx, mkm]; rfl
  · rw [hT.positiveAction_apply _ φ a x hx, hG.one_apply a x hx, mkp]; rfl
  · rw [hT.negativeAction_apply _ ψ a x hx, hG.mul_apply g h a x hx, mulm, hT.negativeAction_apply g _ a x hx, hT.negativeAction_apply h ψ a x hx]; rfl
  · rw [hT.positiveAction_apply _ φ a x hx, hG.mul_apply g h a x hx, mulp, hT.positiveAction_apply g _ a x hx, hT.positiveAction_apply h φ a x hx]; rfl
  · rw [hT.negativeAction_apply g ψ a x hx, hpM _ a x hx, hG.equationRep_apply g _ a x hx, hT.inclusion_apply ψ a x hx]
    simp [FibreAlgebra.actOnEquation, orthogonalSumSnd]
  · rw [hT.positiveAction_apply g φ a x hx, hpP _ a x hx, hG.configRep_apply g _ a x hx, hiP φ a x hx]
    simp [FibreAlgebra.actOnConfig, orthogonalSumSnd, orthogonalSumProd]
  · rw [hT.inclusion_apply _ a x hx, hT.negativeAction_apply g ψ a x hx, hG.equationRep_apply g _ a x hx, hT.inclusion_apply ψ a x hx]
    simp [FibreAlgebra.actOnEquation]

theorem volumeWeight_symmetric_positive_invariant (hM : LocalOperatorsExist) (hW : FibreAlgebraOperationsContinuousLinear) (hVR : VolumeDensityRatioWeight) (hP : P.IsQuaternionicUnitary) (hG : 𝒟.IsGeometric 𝒮)
    (hT : 𝒟.IsGeometricThickening p Θ) (hMv : B.negativeActionCocycle.IsOrthogonalCocycle) :
    Θ.sectionScale.IsSmoothZerothOrderPath Θ.sectionScale Θ.weight ∧ (∀ t ψ ψ', Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ' = Θ.sectionScale.innerForm 0 (Θ.weight t ψ') ψ) ∧
    (∀ t, ∃ c > 0, ∀ ψ, c * Θ.sectionScale.innerForm 0 ψ ψ ≤ Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ) ∧
    ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ ψ ψ', Θ.sectionScale.innerForm 0 (Θ.weight t (Θ.sectionRep g ψ)) (Θ.sectionRep g ψ') = Θ.sectionScale.innerForm 0 (Θ.weight t ψ) ψ' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -⟩ := hW r s V P hP
  obtain ⟨w, hw, hσ⟩ := hVR X 𝒜 r s V P hP B 𝒟 V B.negativeActionCocycle hMv
  have he : Θ.weight = w := funext fun t => LinearMap.ext fun ψ => smoothSections_ext hM hMv fun a x hx => by
    rw [hT.volumeWeight_apply t ψ a x hx, hw t ψ a x hx]
  rw [he]
  obtain ⟨hpath, hl2⟩ := hσ Θ.sectionScale hT.isEquivalentToCoordinateNorm_sectionScale
  have hip := fun t => (hl2 hT.zerothInnerEqIntegral_sectionScale t).1
  refine ⟨hpath, fun t ψ ψ' => ?_, fun t => (hl2 hT.zerothInnerEqIntegral_sectionScale t).2, fun t g hg ψ ψ' => ?_⟩
  · rw [hip, hip]
    unfold CompatibleMetric.l2Inner
    congr 1
    funext a x
    exact real_inner_comm _ _
  · rw [hip, hip]
    unfold CompatibleMetric.l2Inner
    apply integral_congr
    intro a x hx
    obtain ⟨g', hg', hgg⟩ := (hG.mem_gaugeGroup_iff g).1 hg
    rw [hT.negativeAction_apply g ψ a x hx, hT.negativeAction_apply g ψ' a x hx, hgg a x hx]
    unfold QuaternionicRepresentation.gaugeToFibreAlgebra
    rw [(hmk _ _ _ _).2.2.2]
    exact inner_groupAction_of_mem_unitary hP (hg'.mem_unitary a x hx) _ _
end

end ChiralAdjointCoefficients
end MonopoleEquations
