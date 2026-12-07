import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConjugationCurvatureOperators
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem isSmoothSection_map {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (h : κ.IsConstantBundleMap κ' L) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : κ'.IsSmoothSection fun a x => L (u a x) :=
  ⟨fun a => L.contDiff.comp_contDiffOn (hu.1 a), fun a b x hx => by
    show L (u a x) = κ' a b x (L (u b (𝒜.transition a b x)))
    rw [hu.2 a b x hx]
    exact (congrArg (fun T : W →L[ℝ] W' => T (u b (𝒜.transition a b x))) (h a b x hx)).symm⟩

def sectionMap {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (h : κ.IsConstantBundleMap κ' L) : κ.smoothSections →ₗ[ℝ] κ'.smoothSections where
  toFun u := ⟨fun a x => L (u.1 a x), isSmoothSection_map h u.2.1, fun a x hx => by
    show L (u.1 a x) = 0
    rw [u.2.2 a x hx, map_zero]⟩
  map_add' u v := Subtype.ext (funext fun a => funext fun x => L.map_add _ _)
  map_smul' c u := Subtype.ext (funext fun a => funext fun x => L.map_smul _ _)

theorem sectionMap_apply {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (h : κ.IsConstantBundleMap κ' L) (u : κ.smoothSections)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) : (sectionMap h u).1 a x = L (u.1 a x) := rfl

theorem isZerothOrderDiffOp_sectionMap {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (h : κ.IsConstantBundleMap κ' L) :
    IsZerothOrderDiffOp (sectionMap h) := ⟨fun _ _ => L, fun _ => contDiffOn_const, fun _ _ _ _ => rfl⟩

theorem eventuallyEq_of_eqOn_chartTarget {A : Type} {f g : RealFourSpace → A} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (h : ∀ y ∈ 𝒜.chartTarget a, f y = g y) : f =ᶠ[𝓝 x] g :=
  Filter.eventuallyEq_of_mem ((𝒜.chart a).open_target.mem_nhds hx) h

theorem differentiableAt_of_contDiffOn_chartTarget {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A} {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (h : ContDiffOn ℝ ∞ f (𝒜.chartTarget a)) : DifferentiableAt ℝ f x :=
  (h.contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {b : Fin s} {cc : V →L[ℝ] V}

theorem cotangentTensorMap_conj_conj (hA : ConjFactorIsAutomorphism) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w) = w := by
  ext1 i
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_one_apply, ((hA r s b).2.2.2.1 _).2]

theorem selfDualTensorMap_conj_conj (hA : ConjFactorIsAutomorphism) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w) = w := by
  ext1 i
  rw [selfDualTensorMap_one_apply, selfDualTensorMap_one_apply, ((hA r s b).2.2.2.1 _).2]

section
variable (hA : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
  (hk : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)

include hA hk in
theorem adjointCocycle_map_conj {a a' : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a a') (ξ : InfinitesimalGaugeAlgebra r s) :
    B.adjointCocycle a a' x (InfinitesimalGaugeAlgebra.conjFactorDifferential b ξ) = InfinitesimalGaugeAlgebra.conjFactorDifferential b (B.adjointCocycle a a' x ξ) := by
  show InfinitesimalGaugeAlgebra.adjointAction _ _ = InfinitesimalGaugeAlgebra.conjFactorDifferential b (InfinitesimalGaugeAlgebra.adjointAction _ _)
  rw [(hA r s b).2.2.2.2.2.1, hk a a' x hx]

include hc hk in
theorem quaternionAction_gaugeAction_conj {a a' : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a a') (p : ℍ) (v : V) :
    P.quaternionMul p (P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) (cc v)) = cc (P.quaternionMul p (P.groupAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) v)) := by
  rw [← quaternionMul_conj hc, ← action_conjFactor_conj hc, hk a a' x hx]

include hA hk in
theorem isConstantBundleMap_adjointCocycle_conj : B.adjointCocycle.IsConstantBundleMap B.adjointCocycle (InfinitesimalGaugeAlgebra.conjFactorDifferential b) := fun _ _ _ hx =>
  ContinuousLinearMap.ext fun ξ => adjointCocycle_map_conj hA hk hx ξ

include hc hk in
theorem isConstantBundleMap_representationCocycle_conj : B.positiveActionCocycle.IsConstantBundleMap B.positiveActionCocycle cc := fun _ _ _ hx =>
  ContinuousLinearMap.ext fun v => quaternionAction_gaugeAction_conj hc hk hx _ v

include hA hc hk in
theorem isConstantBundleMap_configCocycle_conj : B.configCocycle.IsConstantBundleMap B.configCocycle (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc) := fun a a' x hx =>
  ContinuousLinearMap.ext fun w => by
    refine withLp_prod_ext ?_ (quaternionAction_gaugeAction_conj hc hk hx _ w.snd)
    show pullbackTensorMap _ (B.adjointCocycle a a' x) (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w.fst) =
      pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (pullbackTensorMap _ (B.adjointCocycle a a' x) w.fst)
    ext1 i
    rw [cotangentTensorMap_one_apply, cotangentTensorMap_apply, cotangentTensorMap_apply]
    simp only [cotangentTensorMap_one_apply, adjointCocycle_map_conj hA hk hx, map_sum, map_smul]

include hA hc hk in
theorem isConstantBundleMap_equationCocycle_conj : B.equationCocycle.IsConstantBundleMap B.equationCocycle (orthogonalSumMap (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b)) cc) := fun a a' x hx =>
  ContinuousLinearMap.ext fun w => by
    refine withLp_prod_ext ?_ (quaternionAction_gaugeAction_conj hc hk hx _ w.snd)
    show selfDualTensorMap _ (B.adjointCocycle a a' x) (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) w.fst) =
      selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (selfDualTensorMap _ (B.adjointCocycle a a' x) w.fst)
    ext1 i
    rw [selfDualTensorMap_one_apply, selfDualTensorMap_apply, selfDualTensorMap_apply]
    simp only [selfDualTensorMap_one_apply, adjointCocycle_map_conj hA hk hx, map_sum, map_smul]

include hA hc hk in
theorem isConfiguration_conj (M : CompatibleMetric B) {cf : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration cf) : M.IsSmoothConfiguration (cf.chargeConj b cc) := by
  refine ⟨⟨fun a => (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b)).contDiff.comp_contDiffOn (h.isConnection.smooth a), fun a a' x hx => ?_⟩,
    isSmoothSection_map (isConstantBundleMap_representationCocycle_conj hc hk) h.isSmoothSection⟩
  show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (cf.potential a x) = gaugeTransform _ _ _ x
  rw [h.isConnection.eq_transitionPotential a a' x hx]
  have ho : 𝒜.overlap a a' ∈ 𝓝 x := (M.isTransition a a').isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx
  have hd : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart (B.liftedTransition a a')) x :=
    (((B.contDiffOn_liftedTransition a a').contDiffAt ho).differentiableAt (by simp)).snd.snd
  refine (gaugeTransformPotential_conj hA ?_ hd (Filter.eventuallyEq_of_mem ho fun y hy => (hk a a' y hy).symm)).symm
  ext1 i
  unfold pullbackPotential
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_apply, cotangentTensorMap_apply]
  simp only [Configuration.chargeConj, cotangentTensorMap_one_apply, map_sum, map_smul, ContinuousLinearMap.id_apply]

include hA hk in
theorem isGauge_conjFactor {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (h : B.IsGaugeTransformation g) : B.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.conjFactor b (g a x) := by
  refine ⟨fun a => (conjFactorCLM b).contDiff.comp_contDiffOn (h.smooth a),
    fun a x hx => ((hA r s b).2.1 _).2.2 (h.mem_unitary a x hx), fun a a' x hx => ?_⟩
  have := congrArg (GaugeAmbientAlgebra.conjFactor b) (h.mul_gaugePart_eq a a' x hx)
  rwa [(hA r s b).1, (hA r s b).1, hk a a' x hx] at this

include hA hc hk in
theorem irreducible_of_eqOn_conj (M : CompatibleMetric B) {cf cf' : Configuration 𝒜 r s V} (h1 : 𝒜.EqOnTargets (cf.chargeConj b cc).potential cf'.potential)
    (h2 : 𝒜.EqOnTargets (cf.chargeConj b cc).matterField cf'.matterField) (h : M.HasTrivialStabilizer cf) : M.HasTrivialStabilizer cf' := by
  have k1 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, cf.potential a x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (cf'.potential a x) := fun a x hx => by
    rw [← h1 a hx]; exact (cotangentTensorMap_conj_conj hA _).symm
  have k2 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, cf.matterField a x = cc (cf'.matterField a x) := fun a x hx => by
    rw [← h2 a hx]; exact (conj_conj hc _).symm
  refine ⟨fun ξ hξ h0 => ?_, fun g hg g1 g2 a x hx => ?_⟩
  · have := h.1 _ (sectionMap (isConstantBundleMap_adjointCocycle_conj hA hk) ⟨ξ, hξ⟩).2 fun a x hx =>
      linearizedGaugeAction_eq_zero_of_conj hA hc (k1 a x hx) (k2 a x hx) (differentiableAt_of_contDiffOn_chartTarget hx (hξ.1.1 a)) (Filter.EventuallyEq.refl _ _)
        (h0 a x hx)
    funext a x
    have h3 : InfinitesimalGaugeAlgebra.conjFactorDifferential b (ξ a x) = 0 := congrFun (congrFun this a) x
    have h4 := congrArg (InfinitesimalGaugeAlgebra.conjFactorDifferential b) h3
    rwa [((hA r s b).2.2.2.1 _).2, map_zero] at h4
  · refine ker_of_ker_conjFactor hA hc (h.2 _ (isGauge_conjFactor hA hk hg) (fun a x hx => ?_) (fun a x hx => ?_) a x hx)
    · rw [k1 a x hx, g1 a hx]
      exact (gaugeTransformPotential_conj hA (k1 a x hx) (differentiableAt_of_contDiffOn_chartTarget hx (hg.smooth a)) (Filter.EventuallyEq.refl _ _)).symm
    · show cf.matterField a x = P.groupAction (GaugeAmbientAlgebra.conjFactor b (g a x)) (cf.matterField a x)
      rw [k2 a x hx, action_conjFactor_conj hc]
      exact congrArg cc (g2 a hx)
end

end RealStructureConjugation
end MonopoleEquations
