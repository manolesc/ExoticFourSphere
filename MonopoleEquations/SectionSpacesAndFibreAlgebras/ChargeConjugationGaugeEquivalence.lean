import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChargeConjugationIsometries
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChargeConjugationSymmetry

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem directionalDeriv_clm_comp (e : Frame) (i : Fin 4) (L : A →L[ℝ] A') {f : RealFourSpace → A} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) : e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  simp only [Frame.directionalDeriv]
  rw [show (fun y => L (f y)) = L ∘ f from rfl, ((L.hasFDerivAt).comp x hf.hasFDerivAt).fderiv]
  rfl
end

variable {r s : ℕ}

theorem gaugeTransform_congr_of_eventuallyEq (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') (A : GaugePotential r s) :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem gaugeTransform_conjFactor (hC : ConjFactorIsAutomorphism) (b : Fin s) (e : Frame) {g : RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) (A : GaugePotential r s) :
    gaugeTransform e (fun y => GaugeAmbientAlgebra.conjFactor b (g y)) (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) x =
      pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (gaugeTransform e g A x) := by
  obtain ⟨hmul, hstar, -, -, -, hAd, -⟩ := hC r s b
  have hd : ∀ i, e.directionalDeriv i (fun y => GaugeAmbientAlgebra.conjFactor b (g y)) x = GaugeAmbientAlgebra.conjFactor b (e.directionalDeriv i g x) := fun i => directionalDeriv_clm_comp e i (conjFactorCLM b) hg
  ext i
  rw [cotangentTensorMap_one_apply]
  simp only [gaugeTransform, PiLp.toLp_apply, cotangentTensorMap_one_apply, hd]
  rw [← (hstar (g x)).1, ← hmul, ofGaugeAlgebra_conjFactor, ← hAd, map_sub]

theorem pullbackPotential_conjFactorDifferential (b : Fin s) (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) :
    pullbackPotential (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A y)) ψ O x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (pullbackPotential A ψ O x) := by
  ext i
  rw [cotangentTensorMap_one_apply]
  simp [pullbackPotential, pullbackTensorMap, map_sum, map_smul]

theorem transitionPotential_congr (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) {A A' : GaugePotential r s} {x : RealFourSpace}
    (h : A' (ψ x) = A (ψ x)) : transitionPotential e ψ k A' x = transitionPotential e ψ k A x := by
  simp only [transitionPotential, gaugeTransform, pullbackPotential, h]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X)

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source
theorem overlap_subset_chartTarget (a b : Fin 𝒜.numCharts) : 𝒜.overlap a b ⊆ 𝒜.chartTarget a := inter_subset_left
theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2
end

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  {M : CompatibleMetric B} {b : Fin s} {cc : V →L[ℝ] V}

theorem isSmoothConfiguration_congr {c c' : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration c) (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) :
    M.IsSmoothConfiguration c' where
  isConnection := ⟨fun a => (h.isConnection.smooth a).congr fun x hx => hA a hx, fun a a' x hx => by
    rw [hA a (overlap_subset_chartTarget 𝒜 a a' hx), h.isConnection.eq_transitionPotential a a' x hx]
    exact (transitionPotential_congr _ _ _ (hA a' (transition_mem_chartTarget 𝒜 hx))).symm⟩
  isSmoothSection := ⟨fun a => (h.isSmoothSection.1 a).congr fun x hx => hΦ a hx, fun a a' x hx => by
    rw [hΦ a (overlap_subset_chartTarget 𝒜 a a' hx), h.isSmoothSection.2 a a' x hx, hΦ a' (transition_mem_chartTarget 𝒜 hx)]⟩

theorem isConnection_conjFactorDifferential (hC : ConjFactorIsAutomorphism)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) : M.IsConnection (fun a y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A a y)) where
  smooth a := (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b)).contDiff.comp_contDiffOn (hA.smooth a)
  eq_transitionPotential a a' x hx := by
    have hk0 : DifferentiableAt ℝ (B.liftedTransition a a') x :=
      ((B.contDiffOn_liftedTransition a a').differentiableOn (by simp) x hx).differentiableAt ((isOpen_overlap 𝒜 a a').mem_nhds hx)
    have hk : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart (B.liftedTransition a a')) x := by
      have : DifferentiableAt ℝ (fun y => (B.liftedTransition a a' y).2.2) x := hk0.snd.snd
      exact this
    have hev : (fun y => GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') y)) =ᶠ[𝓝 x] SpinGaugeMonoid.gaugePart (B.liftedTransition a a') := by
      filter_upwards [(isOpen_overlap 𝒜 a a').mem_nhds hx] with y hy using htr a a' y hy
    rw [hA.eq_transitionPotential a a' x hx]
    simp only [transitionPotential]
    have hp : pullbackPotential (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (A a' y)) (𝒜.transition a a') (SpinGaugeMonoid.frameChange (B.liftedTransition a a')) =
        fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (pullbackPotential (A a') (𝒜.transition a a') (SpinGaugeMonoid.frameChange (B.liftedTransition a a')) y) :=
      funext (pullbackPotential_conjFactorDifferential b (A a') _ _)
    rw [hp, gaugeTransform_congr_of_eventuallyEq (M.frame a) hev.symm
      (fun y => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (pullbackPotential (A a') (𝒜.transition a a') (SpinGaugeMonoid.frameChange (B.liftedTransition a a')) y)), gaugeTransform_conjFactor hC b _ hk]

theorem isSmoothSection_lift_comp (hc : P.IsConjFactorLift b cc)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {Φ : 𝒜.LocalFamily V} (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) : B.positiveActionCocycle.IsSmoothSection (fun a x => cc (Φ a x)) :=
  ⟨fun a => cc.contDiff.comp_contDiffOn (hΦ.1 a), fun a a' x hx => by
    show cc (Φ a x) = P.positiveAction (B.liftedTransition a a' x) (cc (Φ a' (𝒜.transition a a' x)))
    rw [hΦ.2 a a' x hx]
    exact lift_positiveAction_apply_of_conjFactor_eq hc _ (htr a a' x hx) _⟩

theorem isSmoothConfiguration_chargeConj (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {z : Configuration 𝒜 r s V} (h : M.IsSmoothConfiguration z) : M.IsSmoothConfiguration (z.chargeConj b cc) :=
  ⟨isConnection_conjFactorDifferential hC htr h.isConnection, isSmoothSection_lift_comp hc htr h.isSmoothSection⟩

theorem isGaugeTransformation_conjFactor (hC : ConjFactorIsAutomorphism)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) : B.IsGaugeTransformation (fun a x => GaugeAmbientAlgebra.conjFactor b (g a x)) where
  smooth a := (conjFactorCLM b).contDiff.comp_contDiffOn (hg.smooth a)
  mem_unitary a x hx := ((hC r s b).2.1 (g a x)).2.2 (hg.mem_unitary a x hx)
  mul_gaugePart_eq a a' x hx := by
    have := congrArg (GaugeAmbientAlgebra.conjFactor b) (hg.mul_gaugePart_eq a a' x hx)
    rw [(hC r s b).1, (hC r s b).1, htr a a' x hx] at this
    exact this

theorem gauge_chargeConj_apply (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g)
    (z : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    (M.applyGauge (fun a x => GaugeAmbientAlgebra.conjFactor b (g a x)) (z.chargeConj b cc)).potential a x = ((M.applyGauge g z).chargeConj b cc).potential a x ∧
    (M.applyGauge (fun a x => GaugeAmbientAlgebra.conjFactor b (g a x)) (z.chargeConj b cc)).matterField a x = ((M.applyGauge g z).chargeConj b cc).matterField a x := by
  have hd : DifferentiableAt ℝ (g a) x :=
    ((hg.smooth a).differentiableOn (by simp) x hx).differentiableAt ((isOpen_chartTarget 𝒜 a).mem_nhds hx)
  constructor
  · exact gaugeTransform_conjFactor hC b (M.frame a) hd (z.potential a)
  · exact (lift_groupAction_apply hc _ _).symm

theorem isGaugeEquivalent_chargeConj (hC : ConjFactorIsAutomorphism) (hc : P.IsConjFactorLift b cc)
    (htr : ∀ a a', ∀ x ∈ 𝒜.overlap a a', GaugeAmbientAlgebra.conjFactor b (SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x) = SpinGaugeMonoid.gaugePart (B.liftedTransition a a') x)
    {z z' : Configuration 𝒜 r s V} (h : M.IsGaugeEquivalent z z') : M.IsGaugeEquivalent (z.chargeConj b cc) (z'.chargeConj b cc) := by
  obtain ⟨g, hg, hA, hΦ⟩ := h
  refine ⟨_, isGaugeTransformation_conjFactor hC htr hg, fun a x hx => ?_, fun a x hx => ?_⟩
  · rw [(gauge_chargeConj_apply hC hc hg z a hx).1]
    show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) (z'.potential a x) = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.conjFactorDifferential b) ((M.applyGauge g z).potential a x)
    rw [hA a hx]
  · rw [(gauge_chargeConj_apply hC hc hg z a hx).2]
    show cc (z'.matterField a x) = cc ((M.applyGauge g z).matterField a x)
    rw [hΦ a hx]
end
end ChargeConjugationSymmetry
end MonopoleEquations
