import MonopoleEquations.ProductDecompositionDegree.ConstantCentralGaugeAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantCentralGauge

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} {Y : S.CompletedSpaceSplitting}

theorem toCompletedLevel_injective_of_addCommGroup (hE : ContinuousExtensionProperties) {T : Type} [AddCommGroup T] [Module ℝ T] (σ : InnerProductScale T) (k : ℕ) :
    Function.Injective (σ.toCompletedLevel k) :=
  (hE T σ T σ k k).2.2.2.1

set_option maxHeartbeats 1600000 in
theorem exists_central_unitary_const_of_forall_act_eq_self [ConnectedSpace X] [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity] [Fact ScaledSystemValid]
    [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact LocalOperatorsExist] [Fact UnitaryCentreAndAdjointKernel] [Fact ParallelSectionProperties] [Fact HasMetricConnectionCalculus]
    (hS : S.IsAdmissible) (hY : Y.IsCompatible) (g : S.realization.gaugeGroup)
    (hfix : ∀ x, (Y.configEquiv x).2.2 = 0 → S.realization.gaugeSystem.action S.time g x = x) :
    ∃ w : S.bundle.fibreAlgebraCocycle.smoothSections, S.realization.groupToAlgebra g = S.algebraScale.toCompletedLevel (7 + 2) w ∧ ∃ c : GaugeAmbientAlgebra r s, c ∈ unitary (GaugeAmbientAlgebra r s) ∧
      InfinitesimalGaugeAlgebra.adjointAction c = 1 ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = S.jointRepresentation.gaugeToFibreAlgebra c := by
  have hE := (Fact.out : ContinuousExtensionProperties)
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hG := S.realization.isGeometric
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hPv S.bundle S.path S.realization.scaledSystem hG
  obtain ⟨-, hSV2, -⟩ := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ S.realization.scaledSystem hV 7 (by norm_num) _ _ S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
  have hSG := ((Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ S.realization.scaledSystem hV 7 (by norm_num) _ _ S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion).1
  obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hPr, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V S.jointRepresentation hPv
  have hKX : S.bundle.configCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V S.jointRepresentation hPv S.bundle).1
  have h0 : S.realization.gaugeSystem.action S.time g (S.configScale.toCompletedLevel (7 + 1) 0) = S.configScale.toCompletedLevel (7 + 1) 0 := by
    rw [map_zero]; exact hfix 0 (by rw [map_zero]; rfl)
  obtain ⟨w, hw, hgw, hw0⟩ := hSG S.time g 0 0 h0
  obtain ⟨-, hact, -⟩ := hSV2 w g hgw
  have hb0 : S.realization.scaledSystem.derivCoupling (S.realization.scaledSystem.covDeriv S.time w) w = 0 := by
    rw [ScaledGaugeSystem.gaugeAction, map_zero, zero_add] at hw0; exact hw0
  have hρ : ∀ u : S.bundle.configCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a, (u.1 a x).snd = 0) → S.realization.scaledSystem.configRep w u = u := by
    intro u hu
    obtain ⟨v', hv', hv''⟩ := hY.configEquiv_passive_extends u
    have hv0 : v' = 0 := ext_of_eqOn_chartTarget fun a x hx => by
      have e : v'.1 a x = S.passiveProjection ((u.1 a x).snd) := hv' a hx
      rw [e, hu a x hx, map_zero]; rfl
    have e2 : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 = 0 := by
      have e : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 = Y.passivePositiveScale.toCompletedLevel (7 + 1) v' := hv''
      rw [e, hv0, map_zero]
    have e3 := (hact S.time u).symm.trans (hfix _ e2)
    have e4 := toCompletedLevel_injective_of_addCommGroup hE S.configScale (7 + 1) e3
    rw [ScaledGaugeSystem.gaugeAction, hb0, add_zero] at e4
    exact e4
  obtain ⟨h, hh, hwh⟩ := (hG.mem_gaugeGroup_iff w).1 hw
  have hfg : ∀ a, ∀ y ∈ 𝒜.chartTarget a, (w.1 a y).gaugePart = h a y := fun a y hy => by rw [hwh a y hy, gaugeToFibreAlgebra_gaugePart hPr]
  have hAd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, InfinitesimalGaugeAlgebra.adjointAction (h a x) = 1 := by
    intro a x hx
    let L : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V := orthogonalSumProd (orthogonalSumFst _ _) 0
    have hL : S.bundle.configCocycle.IsConstantBundleMap S.bundle.configCocycle L := by
      intro a' b' y hy
      ext1 u'
      refine withLp_prod_ext ?_ ?_ <;> simp [L, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum]
    obtain ⟨T, hT⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 _ S.bundle.configCocycle hKX _ S.bundle.configCocycle hKX).2.2.2.1 L hL
    refine ContinuousLinearMap.ext fun ξ0 => ?_
    obtain ⟨u0, hu0⟩ := exists_smoothSection_apply_eq (Fact.out (p := HasSmoothSectionCalculus)) (S.path.metric S.time).frameGeometry hKX a hx
      (WithLp.toLp 2 (WithLp.toLp 2 (fun _ => ξ0), 0) : ConfigurationFibre r s V)
    have hu : ∀ a', ∀ y ∈ 𝒜.chartTarget a', ((T u0).1 a' y).snd = 0 := fun a' y hy => by
      rw [hT u0 a' y hy]; simp [L]
    have e := congrArg (fun z : S.bundle.configCocycle.smoothSections => ((z.1 a x).fst) 0) (hρ (T u0) hu)
    simp only at e
    rw [hG.configRep_apply w _ a x hx, configAction_fst, hwh a x hx, gaugeToFibreAlgebra_adjoint hPr, hT u0 a x hx, hu0, cotangentTensorMap_one_apply] at e
    simpa [L] using e
  have hcen : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ y, h a x * y = y * h a x := fun a x hx =>
    ((Fact.out : UnitaryCentreAndAdjointKernel) r s _ (hh.mem_unitary a x hx)).2.1 (hAd a x hx)
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, fderiv ℝ (h a) x = 0 := fun a x hx => by
    have hdiff : DifferentiableAt ℝ (w.1 a) x := ((S.path.metric S.time).frame_isSmoothOn a).differentiableAt (w.2.1.1 a) hx
    refine fderiv_eq_zero_of_frameDeriv_mul_star ((S.path.metric S.time).frame a) ((S.path.metric S.time).frame_isSmoothOn a) (hh.smooth a) (hh.mem_unitary a) hx fun i => ?_
    have h0 := congrArg (fun z : S.bundle.configCocycle.smoothSections => (z.1 a x).fst i) hb0
    simp only at h0
    rw [hG.derivCoupling_apply _ w a x hx, hG.covDeriv_apply S.time w a x hx, bilinearTerm_fst_apply,
      covariantDeriv_gaugePart hPr hLg S.jointRepresentation _ _ (isOpen_chartTarget a) hx hdiff (hfg a) i, hcen a x hx, sub_self,
      add_zero, hfg a x hx] at h0
    have h1 : (0 : S.bundle.configCocycle.smoothSections).1 a x = 0 := rfl
    rw [h1] at h0
    simpa using h0
  let f : 𝒜.LocalFamily (GaugeAmbientAlgebraL2 r s) := fun a x => (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (h a x)
  have hfun : 𝒜.IsCompatible f := by
    intro a b x hx
    have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hx.2
    have hk : SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x * star (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x) = 1 :=
      congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (Unitary.mul_star_self_of_mem (S.bundle.liftedTransition_mem_unitary a b x hx))
    have e := hh.mul_gaugePart_eq a b x hx
    rw [← hcen b _ hxb] at e
    have e2 : h a x = h b (𝒜.transition a b x) := by
      calc h a x = h a x * (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x * star (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x)) := by rw [hk, mul_one]
        _ = h b (𝒜.transition a b x) * SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x * star (SpinGaugeMonoid.gaugePart (S.bundle.liftedTransition a b) x) := by rw [← mul_assoc, e]
        _ = h b (𝒜.transition a b x) := by rw [mul_assoc, hk, mul_one]
    show (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (h a x) = (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (h b (𝒜.transition a b x))
    rw [e2]
  have hsm : 𝒜.IsSmooth f := fun a => (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm.contDiff.comp_contDiffOn (hh.smooth a)
  have hd0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, ((S.path.metric S.time).frameGeometry.frame a).directionalDeriv i (f a) x = 0 := by
    intro a x hx i
    have hdiff : DifferentiableAt ℝ (h a) x := ((S.path.metric S.time).frame_isSmoothOn a).differentiableAt (hh.smooth a) hx
    show fderiv ℝ (⇑(GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm ∘ h a) x _ = 0
    rw [((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv, hd a x hx]
    simp
  obtain ⟨c', hc'⟩ := ((Fact.out (p := ParallelSectionProperties)) (S.path.metric S.time).frameGeometry (TransitionCocycle.trivial 𝒜 (GaugeAmbientAlgebraL2 r s)) 0 trivial_valid
    ((Fact.out (p := HasMetricConnectionCalculus)) (S.path.metric S.time).frameGeometry).2.1).1 f hfun hsm hd0
  have hconst : ∀ a, ∀ x ∈ 𝒜.chartTarget a, h a x = GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s c' := fun a x hx => by
    rw [← hc' a x hx]; exact ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).apply_symm_apply (h a x)).symm
  obtain ⟨p0⟩ := (inferInstance : Nonempty X)
  have hp : p0 ∈ (𝒜.chart (𝒜.chartIndex p0)).source := (𝒜.exists_mem_chart_source p0).choose_spec
  have hx0 : 𝒜.chart (𝒜.chartIndex p0) p0 ∈ 𝒜.chartTarget (𝒜.chartIndex p0) := (𝒜.chart (𝒜.chartIndex p0)).map_source hp
  refine ⟨w, hgw, GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s c', ?_, ?_, fun a x hx => by rw [hwh a x hx, hconst a x hx]⟩
  · rw [← hconst _ _ hx0]; exact hh.mem_unitary _ _ hx0
  · rw [← hconst _ _ hx0]; exact hAd _ _ hx0

end ConstantCentralGauge
end MonopoleEquations
