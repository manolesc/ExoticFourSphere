import MonopoleEquations.ThinTubeGluing.CutoffModelSolutions
import MonopoleEquations.ThinTubeGluing.GaugeEquivariantOperators
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalGluingCongr

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem directionalDeriv_congr_of_eventuallyEq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (e : Frame) {u v : RealFourSpace → W}
    {y : RealFourSpace} (h : u =ᶠ[𝓝 y] v) (i : Fin 4) : e.directionalDeriv i u y = e.directionalDeriv i v y := by
  unfold Frame.directionalDeriv; rw [h.fderiv_eq]

theorem fieldStrength_congr_of_eventuallyEq (e : Frame) {A B : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] B) :
    fieldStrength e A x = fieldStrength e B x := by
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] (fun y => B y j) := fun j => h.mono fun y hy => by
    simp only [hy]
  simp only [fieldStrength, directionalDeriv_congr_of_eventuallyEq e (hj _), h.eq_of_nhds]

theorem covariantDerivAlong_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    {Γ Γ' : Connection W} {u u' : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ x = Γ' x) (hu : u =ᶠ[𝓝 x] u') (i : Fin 4) :
    covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ' i u' x := by
  simp only [covariantDerivAlong, directionalDeriv_congr_of_eventuallyEq e hu i, hΓ, hu.eq_of_nhds]

variable (P : QuaternionicRepresentation r s V)

theorem curvatureResidual_congr (τ : GaugeFactor r s → ℝ) (e : Frame) {A B : GaugePotential r s} {Φ Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) : P.curvatureResidual τ e A Φ x = P.curvatureResidual τ e B Ψ x := by
  simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_congr_of_eventuallyEq e hA, hΦ.eq_of_nhds]

theorem chiralOperator_congr (e : Frame) {A B : GaugePotential r s} {Φ Ψ : RealFourSpace → V} {x : RealFourSpace}
    (hA : A =ᶠ[𝓝 x] B) (hΦ : Φ =ᶠ[𝓝 x] Ψ) : P.chiralOperator e A Φ x = P.chiralOperator e B Ψ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : P.positiveSpinorConnection e A x = P.positiveSpinorConnection e B x := by
    show (fun i => P.quaternionMul (e.selfDualConnectionForm x i) + P.infinitesimalAction (A x i)) = fun i => P.quaternionMul (e.selfDualConnectionForm x i) + P.infinitesimalAction (B x i)
    rw [hA.eq_of_nhds]
  rw [covariantDerivAlong_congr e hc hΦ i]
end

theorem fieldEquations_congr (e : Frame) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c =ᶠ[𝓝 x] c') :
    periodicFieldEquations e c x = periodicFieldEquations e c' x := by
  have hA : potentialPart c =ᶠ[𝓝 x] potentialPart c' := h.mono fun y hy => by simp only [potentialPart, hy]
  have hΦ : spinorPart c =ᶠ[𝓝 x] spinorPart c' := h.mono fun y hy => by simp only [spinorPart, hy]
  simp only [periodicFieldEquations, curvatureResidual_congr bifundamentalDoubletFirstRep firstRepCouplings e hA hΦ, chiralOperator_congr bifundamentalDoubletFirstRep e hA hΦ]

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) := by
  have hq : ContDiff ℝ ∞ (star : ℍ → ℍ) := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff
  have e : (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) = fun g => ((fun i => star (g.1 i)), fun j => Complex.conjCLE (g.2 j)) := by
    funext g; rfl
  rw [e]
  exact ContDiff.prodMk (contDiff_pi.2 fun i => hq.comp ((contDiff_apply ℝ ℍ i).comp contDiff_fst))
    (contDiff_pi.2 fun j => Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ j).comp contDiff_snd))

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨contDiff_star.comp_contDiffOn hg.contDiffOn, fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem fieldGaugeTransform_congr_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (c : RealFourSpace → FieldSpace) {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g' c x := by
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem fieldGaugeTransform_congr_of_apply_eq (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c x = c' x) :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x := by
  simp only [fieldGaugeTransform, gaugeTransform, potentialPart, h]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chartTargetOver_mono {Ω Ω' : Set X} (h : Ω' ⊆ Ω) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver Ω' a ⊆ 𝒜.chartTargetOver Ω a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem isOpen_chartTargetOver {Ω : Set X} (hΩ : IsOpen Ω) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Ω a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hΩ

theorem isSmoothConfigurationOn_mono {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {Ω Ω' : Set X} {c : Configuration 𝒜 r s V}
    (h : M.IsSmoothConfigurationOn Ω c) (hs : Ω' ⊆ Ω) : M.IsSmoothConfigurationOn Ω' c :=
  ⟨fun a => (h.contDiffOn_potential a).mono (chartTargetOver_mono hs a), fun a => (h.contDiffOn_matterField a).mono (chartTargetOver_mono hs a),
    fun a b x hx => h.eq_transition_on_overlap a b x ⟨hx.1, chartTargetOver_mono hs a hx.2⟩⟩

theorem isEquivariantPointwisePerturbation_add {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {N N' : ℝ → 𝒜.LocalFamily (RepresentationSpace → EquationFibre 2 2 RepresentationSpace)} (h : IsEquivariantPointwisePerturbation B N)
    (h' : IsEquivariantPointwisePerturbation B N') : IsEquivariantPointwisePerturbation B (fun s => N s + N' s) := by
  refine ⟨⟨fun a => ?_, fun t a b x hx v => ?_⟩, fun t a x hx g hg v => ?_⟩
  · exact (h.isSmoothFibreMapFamily.contDiffOn a).add (h'.isSmoothFibreMapFamily.contDiffOn a)
  · simp only [Pi.add_apply, map_add, h.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v, h'.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v]
  · simp only [Pi.add_apply, h.apply_groupAction_eq t a x hx g hg v, h'.apply_groupAction_eq t a x hx g hg v, FibreAlgebra.actOnEquation, WithLp.add_fst,
      WithLp.add_snd, map_add, ← WithLp.toLp_add, Prod.mk_add_mk]

theorem isSmoothFamily_const {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (M : CompatibleMetric B) : CompatibleMetric.IsSmoothFamily (fun _ : ℝ => M) := by
  intro a
  exact (M.frame_isSmoothOn a).contDiffOn.comp contDiff_snd.contDiffOn (fun z hz => hz.2)

variable {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem chartCoord_mem_chartTargetOver (T : TubeCoveringChart M Ω L ρ) {Y : Set X} {x : RealFourSpace} (h : T.coveringMap x ∈ Y) :
    T.chartCoord x ∈ 𝒜.chartTargetOver Y (T.chartIndex x) := by
  have hs : T.coveringMap x ∈ (𝒜.chart (T.chartIndex x)).source := (𝒜.exists_mem_chart_source (T.coveringMap x)).choose_spec
  refine ⟨(𝒜.chart _).map_source hs, ?_⟩
  show (𝒜.chart (T.chartIndex x)).symm (𝒜.chart (T.chartIndex x) (T.coveringMap x)) ∈ Y
  rw [(𝒜.chart _).left_inv hs]; exact h

theorem pullbackConfig_congr (T : TubeCoveringChart M Ω L ρ) {c c' : Configuration 𝒜 2 2 RepresentationSpace} {x : RealFourSpace}
    (hA : c.potential (T.chartIndex x) (T.chartCoord x) = c'.potential (T.chartIndex x) (T.chartCoord x))
    (hΦ : c.matterField (T.chartIndex x) (T.chartCoord x) = c'.matterField (T.chartIndex x) (T.chartCoord x)) : T.pullbackConfig c x = T.pullbackConfig c' x := by
  simp only [TubeCoveringChart.pullbackConfig, transitionPotential, gaugeTransform, pullbackPotential, Function.comp_apply]
  rw [show (𝒜.chart (T.chartIndex x)) (T.coveringMap x) = T.chartCoord x from rfl, hA, hΦ]
end

theorem positiveAction_one_one_eq_act [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) = bifundamentalDoubletFirstRep.groupAction g := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  simp [QuaternionicRepresentation.positiveAction, hV.quaternionMul_one]

end LocalGluingCongr
end MonopoleEquations
