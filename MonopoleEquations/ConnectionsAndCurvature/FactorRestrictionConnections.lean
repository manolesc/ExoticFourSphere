import MonopoleEquations.ConnectionsAndCurvature.RestrictedCurvatureResidual
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestriction

variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜}

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem liftedTransition_eq_restrict (hres : IsRestriction σ B B') (a b : Fin 𝒜.numCharts) : B'.liftedTransition a b = fun x => SpinGaugeMonoid.restrict σ (B.liftedTransition a b x) :=
  funext (hres a b)

theorem differentiableAt_gaugePart_liftedTransition (a b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b)) x :=
  (((B.contDiffOn_liftedTransition a b).contDiffAt ((isOpen_overlap a b).mem_nhds hx)).differentiableAt (by simp)).snd.snd

theorem isConnection_restrict (M : CompatibleMetric B) (M' : CompatibleMetric B') (hres : IsRestriction σ B B') (he : M'.frame = M.frame)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) : M'.IsConnection (fun a => GaugePotential.restrict σ (A a)) := by
  refine ⟨fun a => (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ)).contDiff.comp_contDiffOn (hA.smooth a), fun a b x hx => ?_⟩
  rw [he, liftedTransition_eq_restrict hres, ← restrict_transitionPotential σ _ _ _ _ (differentiableAt_gaugePart_liftedTransition a b hx)]
  show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) (A a x) = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) _
  rw [hA.eq_transitionPotential a b x hx]

theorem topologicalCharge_restrict [MeasurableSpace X] (h : IsSubrepresentation P' P σ ι ρ) (M : CompatibleMetric B) (M' : CompatibleMetric B')
    (he : M'.frame = M.frame) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (f : GaugeFactor r s') :
    M'.topologicalCharge f (fun a => GaugePotential.restrict σ (A a)) = M.topologicalCharge (GaugeFactor.inclusion σ f) A := by
  have hμ : M'.frameGeometry.frameVolumeMeasure = M.frameGeometry.frameVolumeMeasure := by
    unfold OrthonormalFrameMetric.frameVolumeMeasure CompatibleMetric.frameGeometry; simp only [he]
  unfold CompatibleMetric.topologicalCharge OrthonormalFrameMetric.integral
  rw [hμ]
  congr 2
  funext p
  unfold FiniteAtlas.globalize
  have hp : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) := (𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec
  have hd : DifferentiableAt ℝ (A (𝒜.chartIndex p)) (𝒜.chart (𝒜.chartIndex p) p) :=
    ((hA.smooth _).contDiffAt ((isOpen_chartTarget _).mem_nhds hp)).differentiableAt (by simp)
  rw [he]
  exact topologicalChargeDensity_restrict σ h.injective_factorIndex f (fieldStrength_restrict σ _ hd)

theorem isSmoothSection_inclusion (h : IsSubrepresentation P' P σ ι ρ) (hres : IsRestriction σ B B') {Φ' : 𝒜.LocalFamily V'}
    (hΦ : B'.positiveActionCocycle.IsSmoothSection Φ') : B.positiveActionCocycle.IsSmoothSection fun a x => ι (Φ' a x) := by
  refine ⟨fun a => ι.contDiff.comp_contDiffOn (hΦ.1 a), fun a b x hx => ?_⟩
  show ι (Φ' a x) = B.positiveActionCocycle a b x (ι (Φ' b (𝒜.transition a b x)))
  rw [hΦ.2 a b x hx]
  simp only [LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, hres a b x]
  rw [h.groupAction_incl, h.quaternionMul_incl]; rfl

theorem isSmoothConfiguration_restrict (hP : P.IsQuaternionicUnitary) (hP' : P'.IsQuaternionicUnitary) (h : IsSubrepresentation P' P σ ι ρ) (M : CompatibleMetric B) (M' : CompatibleMetric B')
    (hres : IsRestriction σ B B') (he : M'.frame = M.frame) {c : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c) :
    M'.IsSmoothConfiguration (c.restrict σ ρ) := by
  refine ⟨isConnection_restrict M M' hres he hc.isConnection, fun a => ρ.contDiff.comp_contDiffOn (hc.isSmoothSection.1 a),
    fun a b x hx => ?_⟩
  show ρ (c.matterField a x) = _
  rw [hc.isSmoothSection.2 a b x hx]
  simp only [LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, hres a b x]
  rw [projection_quaternionMul hP hP' h, projection_groupAction hP hP' h]; rfl

theorem isGaugeTransformation_restrict (hres : IsRestriction σ B B') {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) :
    B'.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.restrict σ (g a x) := by
  refine ⟨fun a => (restrictCLM σ).contDiff.comp_contDiffOn (hg.smooth a),
    fun a x hx => restrict_mem_unitary σ (hg.mem_unitary a x hx), fun a b x hx => ?_⟩
  show GaugeAmbientAlgebra.restrict σ (g a x) * (B'.liftedTransition a b x).2.2 = (B'.liftedTransition a b x).2.2 * GaugeAmbientAlgebra.restrict σ (g b (𝒜.transition a b x))
  rw [hres a b x]
  show GaugeAmbientAlgebra.restrict σ (g a x) * GaugeAmbientAlgebra.restrict σ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) =
    GaugeAmbientAlgebra.restrict σ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) * GaugeAmbientAlgebra.restrict σ (g b (𝒜.transition a b x))
  rw [← restrict_mul, ← restrict_mul, hg.mul_gaugePart_eq a b x hx]

def extendByOne (σ : Fin s' → Fin s) (g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s')) : 𝒜.LocalFamily (GaugeAmbientAlgebra r s) :=
  fun a x => ((g' a x).1, Function.extend σ (g' a x).2 1)

theorem extendByOne_apply_image (hσ : Function.Injective σ) (g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s')) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (b : Fin s') : (extendByOne σ g' a x).2 (σ b) = (g' a x).2 b := hσ.extend_apply _ _ _

theorem extendByOne_apply_of_not_mem_range (g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s')) (a : Fin 𝒜.numCharts) (x : RealFourSpace) {c : Fin s}
    (hc : c ∉ Set.range σ) : (extendByOne σ g' a x).2 c = 1 :=
  Function.extend_apply' _ _ _ hc

theorem isGaugeTransformation_extendByOne (h : IsSubrepresentation P' P σ ι ρ) (hres : IsRestriction σ B B') {g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s')}
    (hg : B'.IsGaugeTransformation g') : B.IsGaugeTransformation (extendByOne σ g') := by
  refine ⟨fun a => ?_, fun a x hx => ?_, fun a b x hx => ?_⟩
  · refine ContDiffOn.prodMk (hg.smooth a).fst (contDiffOn_pi.2 fun c => ?_)
    show ContDiffOn ℝ ∞ (fun x => Function.extend σ (g' a x).2 1 c) (𝒜.chartTarget a)
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨b, rfl⟩ := hc
      simp only [h.injective_factorIndex.extend_apply]
      exact contDiffOn_pi.1 (hg.smooth a).snd b
    · simp only [Function.extend_apply' _ _ _ hc]
      exact contDiffOn_const
  · have hu := Unitary.mem_iff.1 (hg.mem_unitary a x hx)
    refine Unitary.mem_iff.2 ⟨Prod.ext (by have := congrArg Prod.fst hu.1; exact this) (funext fun c => ?_),
      Prod.ext (by have := congrArg Prod.fst hu.2; exact this) (funext fun c => ?_)⟩
    all_goals
      simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, Prod.snd_one, Pi.one_apply]
      by_cases hc : c ∈ Set.range σ
      · obtain ⟨b, rfl⟩ := hc
        rw [extendByOne_apply_image h.injective_factorIndex]
        first
          | exact congrFun (congrArg Prod.snd hu.1) b
          | exact congrFun (congrArg Prod.snd hu.2) b
      · rw [extendByOne_apply_of_not_mem_range g' a x hc]; simp
  · have hc' := hg.mul_gaugePart_eq a b x hx
    have hk : SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x = GaugeAmbientAlgebra.restrict σ (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) := by
      show (B'.liftedTransition a b x).2.2 = _; rw [hres a b x]; rfl
    rw [hk] at hc'
    refine Prod.ext (by have := congrArg Prod.fst hc'; exact this) (funext fun c => ?_)
    simp only [Prod.snd_mul, Pi.mul_apply]
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨b', rfl⟩ := hc
      rw [extendByOne_apply_image h.injective_factorIndex, extendByOne_apply_image h.injective_factorIndex]
      exact congrFun (congrArg Prod.snd hc') b'
    · rw [extendByOne_apply_of_not_mem_range g' a x hc, extendByOne_apply_of_not_mem_range g' b _ hc]; simp

theorem restrict_extendByOne (hσ : Function.Injective σ) (g' : 𝒜.LocalFamily (GaugeAmbientAlgebra r s')) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    GaugeAmbientAlgebra.restrict σ (extendByOne σ g' a x) = g' a x :=
  Prod.ext rfl (funext fun b => extendByOne_apply_image hσ g' a x b)

end FactorRestriction
end MonopoleEquations
