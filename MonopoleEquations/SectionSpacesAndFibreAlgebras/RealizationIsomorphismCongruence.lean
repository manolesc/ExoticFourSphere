import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationIsomorphism

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
  {e e' : Frame} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace}

theorem connectionCoeff_congr_of_eventuallyEq (he : e =ᶠ[𝓝 x] e') (i j k : Fin 4) : e.connectionCoeff i j k x = e'.connectionCoeff i j k x :=
  (Frame.connectionCoeff_eventuallyEq he i j k).eq_of_nhds

theorem frameDeriv_congr_of_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (he : e x = e' x) (f : RealFourSpace → W) (i : Fin 4) :
    e.directionalDeriv i f x = e'.directionalDeriv i f x := CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he (EventuallyEq.refl _ _) i

theorem firstOrderOperator_congr_of_eventuallyEq (he : e =ᶠ[𝓝 x] e') (hA : A x = A' x) (hΦ : Φ =ᶠ[𝓝 x] Φ') :
    P.chiralOperator e A Φ x = P.chiralOperator e' A' Φ' x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, Frame.selfDualConnectionForm, connectionCoeff_congr_of_eventuallyEq he, hA, hΦ.eq_of_nhds,
    CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds hΦ]

theorem monopoleEquation_congr_of_eventuallyEq (c : GaugeFactor r s → ℝ) (he : e =ᶠ[𝓝 x] e') (hA : A =ᶠ[𝓝 x] A') (hΦ : Φ x = Φ' x) :
    P.curvatureResidual c e A Φ x = P.curvatureResidual c e' A' Φ' x := by
  have h1 : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e'.directionalDeriv i (fun y => A' y j) x := fun i j =>
    CovariantDerivCongr.directionalDeriv_congr_of_eventuallyEq he.eq_of_nhds (hA.mono fun y hy => by simp only [hy]) i
  have h2 : ∀ i j k, e.structureCoeff i j k x = e'.structureCoeff i j k x := fun i j k => (Frame.structureCoeff_eventuallyEq he i j k).eq_of_nhds
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength, h1, h2, hA.eq_of_nhds, hΦ]

theorem deformationOperator_congr_of_eventuallyEq (c : GaugeFactor r s → ℝ) (he : e =ᶠ[𝓝 x] e') (hA : A x = A' x) (hΦ : Φ x = Φ' x)
    (u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) : P.deformationOperator c e A Φ u x = P.deformationOperator c e' A' Φ' u x := by
  simp only [QuaternionicRepresentation.deformationOperator, codiffSelfDualOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.chiralOperator, adjointConnection, QuaternionicRepresentation.positiveSpinorConnection, Connection.cotangentTensor, hA, hΦ, Frame.selfDualConnectionForm,
    connectionCoeff_congr_of_eventuallyEq he, frameDeriv_congr_of_eq he.eq_of_nhds]

theorem infinitesimalAction_congr_of_eq (he : e x = e' x) (hA : A x = A' x) (hΦ : Φ x = Φ' x) (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalGaugeAction e A Φ ξ x = P.infinitesimalGaugeAction e' A' Φ' ξ x := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, adjointConnection, hA, hΦ, frameDeriv_congr_of_eq he]

theorem gaugeTransform_apply_congr (he : e x = e' x) (hA : A x = A' x) (g : RealFourSpace → GaugeAmbientAlgebra r s) :
    gaugeTransform e g A x = gaugeTransform e' g A' x := by
  simp only [gaugeTransform, hA, frameDeriv_congr_of_eq he]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem eventuallyEq_of_eqOnTargets {α : Type} {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    f a =ᶠ[𝓝 x] g a := (h a).eventuallyEq_of_mem ((𝒜.chart a).open_target.mem_nhds hx)

theorem eqOnTargets_symm {α : Type} {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) : 𝒜.EqOnTargets g f := fun a => (h a).symm

omit [FiniteDimensional ℝ V] in
theorem isPotential_of_frame_eqOnTargets {M M' : CompatibleMetric B} (he : 𝒜.EqOnTargets M.frame M'.frame) {A : Fin 𝒜.numCharts → GaugePotential r s} (h : M.IsConnection A) :
    M'.IsConnection A :=
  ⟨h.smooth, fun a b x hx => (h.eq_transitionPotential a b x hx).trans (gaugeTransform_apply_congr (he a hx.1) rfl _)⟩

theorem irreducible_of_eqOnTargets {M M' : CompatibleMetric B} (he : 𝒜.EqOnTargets M.frame M'.frame) {c c' : Configuration 𝒜 r s V} (hA : 𝒜.EqOnTargets c.potential c'.potential)
    (hΦ : 𝒜.EqOnTargets c.matterField c'.matterField) (h : M.HasTrivialStabilizer c) : M'.HasTrivialStabilizer c' := by
  refine ⟨fun ξ hξ h0 => h.1 ξ hξ fun a x hx => ?_, fun g hg h1 h2 => h.2 g hg ?_ ?_⟩
  · rw [infinitesimalAction_congr_of_eq P (he a hx) (hA a hx) (hΦ a hx)]; exact h0 a x hx
  · intro a x hx
    exact (hA a hx).trans ((h1 a hx).trans (gaugeTransform_apply_congr (he a hx) (hA a hx) _).symm)
  · intro a x hx
    refine (hΦ a hx).trans ((h2 a hx).trans ?_)
    show P.groupAction (g a x) (c'.matterField a x) = P.groupAction (g a x) (c.matterField a x)
    rw [hΦ a hx]

omit [FiniteDimensional ℝ V] in
theorem smoothSections_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem configuration_add_eqOnTargets {𝒟 𝒟' : DeformationPath B} {t t' : ℝ} {u₀ : B.configCocycle.smoothSections}
    (h₀ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0) (u : B.configCocycle.smoothSections) :
    𝒜.EqOnTargets (𝒟.configuration t u.1).potential (𝒟'.configuration t' (u + u₀).1).potential ∧ 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField (𝒟'.configuration t' (u + u₀).1).matterField := by
  constructor <;> intro a x hx
  · show 𝒟.referencePotential t a x + (u.1 a x).fst = 𝒟'.referencePotential t' a x + (u.1 a x + u₀.1 a x).fst
    rw [WithLp.add_fst, (h₀ a x hx).1]; abel
  · show (u.1 a x).snd = (u.1 a x + u₀.1 a x).snd
    rw [WithLp.add_snd, (h₀ a x hx).2, add_zero]

theorem neg_section_fst_eq_sub_swap {𝒟 𝒟' : DeformationPath B} {t t' : ℝ} {u₀ : B.configCocycle.smoothSections}
    (h₀ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ((-u₀).1 a x).fst = 𝒟'.referencePotential t' a x - 𝒟.referencePotential t a x ∧ ((-u₀).1 a x).snd = 0 := by
  intro a x hx
  constructor
  · show (-(u₀.1 a x)).fst = _
    rw [WithLp.neg_fst, (h₀ a x hx).1]; abel
  · show (-(u₀.1 a x)).snd = _
    rw [WithLp.neg_snd, (h₀ a x hx).2, neg_zero]

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem exists_section_referencePotential_sub (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) {𝒟 𝒟' : DeformationPath B} {𝒮' : B.ScaledSystem} (hG' : 𝒟'.IsGeometric 𝒮') {t t' : ℝ}
    (he : 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame) : ∃ u₀ : B.configCocycle.smoothSections,
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0 := by
  have hc : (𝒟'.metric t').IsSmoothConfiguration ⟨𝒟.referencePotential t, 0⟩ :=
    ⟨isPotential_of_frame_eqOnTargets he (𝒟.isConnection_referencePotential t), (0 : B.positiveActionCocycle.smoothSections).2.1⟩
  obtain ⟨u, h1, h2⟩ := (hD X 𝒜 r s V P hP B 𝒟' 𝒮' hG' t').2.1 _ hc
  refine ⟨u, fun a x hx => ⟨?_, h2 a hx⟩⟩
  have : 𝒟'.referencePotential t' a x + (u.1 a x).fst = 𝒟.referencePotential t a x := h1 a hx
  rw [← this]; abel

theorem equation_sliceOperator_eq_of_eqOnTargets (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) {𝒟 𝒟' : DeformationPath B} {𝒮 𝒮' : B.ScaledSystem} (hG : 𝒟.IsGeometric 𝒮)
    (hG' : 𝒟'.IsGeometric 𝒮') {t t' : ℝ} (he : 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame) (hc : 𝒟.coupling t = 𝒟'.coupling t')
    (hη : 𝒜.EqOnTargets (𝒟.perturbation t) (𝒟'.perturbation t')) {u u' : B.configCocycle.smoothSections} (hA : 𝒜.EqOnTargets (𝒟.configuration t u.1).potential (𝒟'.configuration t' u'.1).potential)
    (hΦ : 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField (𝒟'.configuration t' u'.1).matterField) :
    𝒮'.equation t' u' = 𝒮.equation t u ∧ ∀ v, 𝒮'.sliceOperator t' u' v = 𝒮.sliceOperator t u v := by
  have h := (hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t).2.2.2.2.2.2 u
  have h' := (hD X 𝒜 r s V P hP B 𝒟' 𝒮' hG' t').2.2.2.2.2.2 u'
  refine ⟨smoothSections_ext fun a x hx => ?_, fun v => smoothSections_ext fun a x hx => ?_⟩
  · rw [(h a x hx).1, (h' a x hx).1, ← hc, hη a hx, monopoleEquation_congr_of_eventuallyEq P _ (eventuallyEq_of_eqOnTargets he hx) (eventuallyEq_of_eqOnTargets hA hx) (hΦ a hx),
      firstOrderOperator_congr_of_eventuallyEq P (eventuallyEq_of_eqOnTargets he hx) (hA a hx) (eventuallyEq_of_eqOnTargets hΦ hx)]
  · have e1 := (h a x hx).2.1 v
    have e2 := (h' a x hx).2.1 v
    rw [deformationOperator_congr_of_eventuallyEq P _ (eventuallyEq_of_eqOnTargets he hx) (hA a hx) (hΦ a hx), hc, e2] at e1
    exact congrArg (fun z => WithLp.fst (WithLp.fst z)) e1
end RealizationIsomorphism
end MonopoleEquations
