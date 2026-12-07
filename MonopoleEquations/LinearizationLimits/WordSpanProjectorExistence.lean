import MonopoleEquations.LinearizationLimits.AdmissibleWordValues
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpanningProjection

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 1600000 in
theorem exists_isSpanProjection (hPS : ExistsSmoothOrthogonalProjection) (hGr : ExistsResolventOnSections) (hV : WordValuesAreSections) (hOp : SourcesAreSmoothSections) (hDG : DeformationOperatorGlobalProperties) (hTe : FunctionLinearEndomorphismIsBundleMap)
    (hCP : ParallelOfCommDeformationSecondOrder) (hD : BundleMapOrderZeroWithAdjoint) (hCo : ExistsCoordinateScale) (hMe : IntegralPropertiesHold) (hCA : HasSmoothSectionCalculus) (hAt : AtlasPropertiesHold)
    (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) (m : ℝ) (c : Configuration 𝒜 r s V) (hm : 0 < m) (hc : M.IsSmoothConfigurationSection c) :
    ∃ π, IsWordSpanProjector M m c π := by
  obtain ⟨hWpV, hnegV, -⟩ := hDG r s V X P 𝒜 B M hP
  obtain ⟨σ, hco, hl⟩ := (hCo X 𝒜 _ B.positiveFieldCocycle hWpV).1 M.frameGeometry
  obtain ⟨τ, hτco, hτl⟩ := (hCo X 𝒜 _ B.negativeFieldCocycle hnegV).1 M.frameGeometry
  obtain ⟨Dp, Dm, T, hops, -, -, hgr⟩ := hGr r s V X P 𝒜 B M hP m c.potential hm hc.1.isConnection
  obtain ⟨hgood, -, -, hb2, hord, -, -⟩ := hgr σ τ hco hτco hl hτl
  have hVc := hV r s V X P 𝒜 B M hP m c hm hc
  have hval : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → M.wordValue m c w ∈ B.positiveFieldCocycle.smoothSections := fun w hw => (hVc.1 w hw).1
  have hTinj : Function.Injective T := fun f g h => by rw [← hops.right_inv f, ← hops.right_inv g, h]
  have hTbij : Function.Bijective T := ⟨hTinj, fun f => ⟨_, hops.left_inv f⟩⟩
  have hTb : ∀ k, σ.IsBoundedLinear σ k (k + 1) T := fun k => by
    obtain ⟨C, hC⟩ := hb2 k
    exact ⟨C, fun u => (Real.sqrt_le_sqrt (σ.inner_self_le_succ (k + 1) (T u))).trans (hC u)⟩
  have hTA : ∀ z ∈ admissibleWordValues M m c, T z ∈ admissibleWordValues M m c := by
    rintro z ⟨w, hw, hz⟩
    refine ⟨.applyMap (.smulByFunction fun _ => 1) w, ⟨contMDiff_const, hw⟩, ?_⟩
    rw [← hops.resolvent_eq z (fun a x => (LinearBundleMap.smulByFunction fun _ => (1 : ℝ) : LinearBundleMap 𝒜 r s V).apply P a x (M.wordValue m c w a x))
      fun a ⦃x⦄ _ => by simp [LinearBundleMap.apply, hz]]
    rfl
  obtain ⟨Q, hQ⟩ := hPS _ σ (admissibleWordValues M m c) T hgood hTbij hord.inner_apply_eq_inner_adjoint hTb hTA
  have hS : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = w.sourceTerm P (M.wordValue m c) a x) → Q u = u := by
    intro w hw u hu
    by_cases h0 : w = .field
    · subst h0
      have : u = 0 := smoothSections_ext fun a x hx => by rw [hu a x hx]; rfl
      rw [this, map_zero]
    · apply hQ.apply_of_apply_mem
      refine ⟨w, hw, ?_⟩
      rw [← hops.resolvent_eq u (w.sourceTerm P (M.wordValue m c)) fun a ⦃x⦄ hx => (hu a x hx).symm]
      exact ((hVc.1 w hw).2.2.1 h0).1.symm
  obtain ⟨hloc, hmul, htens⟩ := hTe X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hWpV
  have hOC := fun o ho => exists_bundleMap_commute_projection M m c σ T Q hP hD hCA hOp hWpV hco hl hQ hS o ho
  have hfQ : ∀ f : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ u v : B.positiveFieldCocycle.smoothSections,
      (∀ a x, v.1 a x = 𝒜.localize f a x • u.1 a x) → ∀ a x, (Q v).1 a x = 𝒜.localize f a x • (Q u).1 a x := by
    intro f hf u v huv
    obtain ⟨K, hK, hKc⟩ := hOC (.smulByFunction f) hf
    have e : v = K u := smoothSections_ext fun a x hx => by rw [huv, hK u a x hx]; rfl
    intro a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [e, hKc, hK _ a x hx]; rfl
    · rw [(Q v).2.2 a x hx, (Q u).2.2 a x hx, smul_zero]
  obtain ⟨π, hπsm, hπ, hπc⟩ := htens Q hfQ
  have exS : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ w0 : DeformationDomainFiber r s V, ∃ s : B.positiveFieldCocycle.smoothSections, s.1 a x = w0 := fun a x hx w0 => by
    obtain ⟨u, hu, hev⟩ := (hloc a x hx).1 w0
    exact ⟨⟨u, hu⟩, hev.self_of_nhds⟩
  have hQR : ∀ u, Q (Dm (Dp u)) = Dm (Dp (Q u)) := fun u => by
    have h : Q (m • u + Dm (Dp u)) = m • Q u + Dm (Dp (Q u)) :=
      hTinj (by rw [← hQ.apply_smoothing_comm, hops.left_inv, hops.left_inv])
    rw [map_add, map_smul] at h
    exact add_left_cancel h
  obtain ⟨-, -, -, hprod, -, ⟨Q₁, Q₂, hQ12, -⟩, -⟩ := hOp r s V X P 𝒜 B M hP
  have hbs₁ : ∀ u v, B.positiveFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection v → B.positiveFieldCocycle.IsSmoothSection fun a x => Q₁ (u a x) (v a x) := by
    intro u v hu hv
    have e : (fun a x => Q₁ (u a x) (v a x)) =
        fun a x => orthogonalSumMk 0 (orthogonalSumMk 0 (P.scaledMomentMap 1 (u a x).fst (v a x).fst)) := by
      funext a x; exact (hQ12 _ _).1
    rw [e]; exact (hprod u v hu hv).1
  have hbs₂ : ∀ u v, B.positiveFieldCocycle.IsSmoothSection u → B.positiveFieldCocycle.IsSmoothSection v → B.positiveFieldCocycle.IsSmoothSection fun a x => Q₂ (u a x) (v a x) := by
    intro u v hu hv
    have e : (fun a x => Q₂ (u a x) (v a x)) = fun a x => orthogonalSumMk (P.infinitesimalAction (u a x).snd.fst (v a x).fst) 0 := by
      funext a x; exact (hQ12 _ _).2
    rw [e]; exact (hprod u v hu hv).2
  have hw₁ : ∀ w w' : OperatorWord 𝒜 r s V, w.IsAdmissible B → w'.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = Q₁ (M.wordValue m c w a x) (M.wordValue m c w' a x)) → Q u = u :=
    fun w w' hw hw' u hu => hS (.momentMap w w') ⟨hw, hw'⟩ u fun a x hx => by
      rw [hu a x hx, (hQ12 _ _).1]; rfl
  have hw₂ : ∀ w w' : OperatorWord 𝒜 r s V, w.IsAdmissible B → w'.IsAdmissible B → ∀ u : B.positiveFieldCocycle.smoothSections,
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = Q₂ (M.wordValue m c w a x) (M.wordValue m c w' a x)) → Q u = u :=
    fun w w' hw hw' u hu => hS (.action w w') ⟨hw, hw'⟩ u fun a x hx => by
      rw [hu a x hx, (hQ12 _ _).2]; rfl
  refine ⟨π, hπc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA := hAt 𝒜
    refine hCP r s V X P 𝒜 B M hP c.potential hc.1.isConnection π hπsm fun u hu a x hx => ?_
    let u' : B.positiveFieldCocycle.smoothSections := ⟨u, hu⟩
    have hUo : 𝒜.chartTarget a ∈ 𝓝 x := (hA.isOpen_chartTarget a).mem_nhds hx
    have e1 : (fun y => π a y (u a y)) =ᶠ[𝓝 x] (Q u').1 a := by
      filter_upwards [hUo] with y hy; exact (hπ u' a y hy).symm
    have e2 : P.unperturbedDeformationOperator (M.frame a) (c.potential a) ((Q u').1 a) =ᶠ[𝓝 x] (Dp (Q u')).1 a := by
      filter_upwards [hUo] with y hy; exact (hops.deformation_eqOn (Q u') a hy).symm
    have e3 : P.unperturbedDeformationOperator (M.frame a) (c.potential a) (u a) =ᶠ[𝓝 x] (Dp u').1 a := by
      filter_upwards [hUo] with y hy; exact (hops.deformation_eqOn u' a hy).symm
    calc P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (P.unperturbedDeformationOperator (M.frame a) (c.potential a) fun y => π a y (u a y)) x
        = P.adjointChiralCodiffOperator (M.frame a) (c.potential a) ((Dp (Q u')).1 a) x :=
          negDeformationOperator_congr_of_eventuallyEq P _ _ ((deformationOperator_eventuallyEq_of_eventuallyEq P _ _ e1).trans e2)
      _ = (Dm (Dp (Q u'))).1 a x := (hops.adjoint_eqOn _ a hx).symm
      _ = (Q (Dm (Dp u'))).1 a x := by rw [hQR]
      _ = π a x ((Dm (Dp u')).1 a x) := hπ _ a x hx
      _ = π a x (P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (P.unperturbedDeformationOperator (M.frame a) (c.potential a) (u a)) x) := by
          rw [hops.adjoint_eqOn _ a hx]; exact congrArg _ (negDeformationOperator_congr_of_eventuallyEq P _ _ e3.symm)
  · intro a x hx
    refine ⟨ContinuousLinearMap.ext fun w0 => ?_, fun u0 v₀ => ?_⟩
    · obtain ⟨s, hs⟩ := exS a x hx w0
      rw [ContinuousLinearMap.mul_apply, ← hs, ← hπ s a x hx, ← hπ (Q s) a x hx, hQ.idempotent]
    · obtain ⟨s, hs⟩ := exS a x hx u0
      obtain ⟨t, ht⟩ := exS a x hx v₀
      have := inner_apply_comm_of_symmetric_of_smul_commute hAt hMe hCA M.frameGeometry hWpV σ hl Q hQ.isSymmetric hmul hfQ s t a x hx
      rwa [hπ s a x hx, hπ t a x hx, hs, ht] at this
  · intro w hw a x hx
    have hv := hval w hw
    constructor
    · have := hπ ⟨_, hv⟩ a x hx
      rw [hQ.apply_of_mem ⟨_, hv⟩ ⟨w, hw, rfl⟩] at this
      exact this.symm
    · have hsm := (hVc.1 w hw).2.1
      have hcut : 𝒜.indicatorTarget (w.sourceTerm P (M.wordValue m c)) ∈ B.positiveFieldCocycle.smoothSections :=
        ⟨(hCA M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmoothSection_indicatorTarget hsm, fun a x hx => by simp [FiniteAtlas.indicatorTarget, hx]⟩
      have hfix := hS w hw ⟨_, hcut⟩ fun a x hx => by simp [FiniteAtlas.indicatorTarget, hx]
      have := hπ ⟨_, hcut⟩ a x hx
      rw [hfix] at this
      simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx] at this
      exact this.symm
  · intro o ho a x hx u0
    obtain ⟨K, hK, hKc⟩ := hOC o ho
    obtain ⟨s, hs⟩ := exS a x hx u0
    rw [← hs, ← hK s a x hx, ← hπ (K s) a x hx, hKc, hK (Q s) a x hx, hπ s a x hx]
  · intro hcst a x hx ξ u0
    obtain ⟨s0, hs0⟩ := exS a x hx (orthogonalSumMk 0 (orthogonalSumMk ξ 0))
    have hy0 : Q (Q s0) = Q s0 := hQ.idempotent s0
    have hy0x : (Q s0).1 a x = orthogonalSumMk 0 (orthogonalSumMk ξ 0) := by rw [hπ s0 a x hx, hs0, hcst a x hx]
    obtain ⟨K, Ks, h1, h2, hb, hb', hadj⟩ := exists_orderZero_operator_with_adjoint hD M.frameGeometry hWpV σ hco hl
      (fun a x => Q₂ ((Q s0).1 a x)) (fun a => Q₂.contDiff.comp_contDiffOn ((Q s0).2.1.1 a))
      (fun u hu => hbs₂ _ _ (Q s0).2.1 hu)
    have skew : ∀ y v w : DeformationDomainFiber r s V, ⟪v, Q₂ y w⟫ = -⟪Q₂ y v, w⟫ := fun y v w => by
      rw [(hQ12 _ _).2, (hQ12 _ _).2, inner_orthogonalSum v, inner_orthogonalSum _ w]
      simp only [orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_right, inner_zero_left, add_zero]
      rw [hP.inner_infinitesimalAction_eq_neg, neg_neg]
    have hKs : ∀ v, Ks v = -K v := fun v => smoothSections_ext fun a x hx => by
      refine ext_inner_right ℝ fun w => ?_
      have e := h2 v a x hx w
      rw [e, skew, ← h1 v a x hx]
      show _ = ⟪-((K v).1 a x), w⟫
      rw [inner_neg_left]
    have hKA : ∀ z ∈ admissibleWordValues M m c, Q (K z) = K z := by
      rintro z ⟨w, hw, hz⟩
      exact projection_bilinear_eq_self_of_fixed M m c σ T Q hD hWpV hco hl hQ hval Q₂ hbs₂ hw₂ (Q s0) z hy0
        (hQ.apply_of_mem z ⟨w, hw, hz⟩) (K z) fun a x hx => h1 z a x hx
    have hKc := hQ.comm_of_adjoint_preserves K Ks hb hb' hadj fun z hz => ⟨hKA z hz, by rw [hKs, map_neg, hKA z hz]⟩
    obtain ⟨s, hs⟩ := exS a x hx u0
    have e := congrArg (fun v : B.positiveFieldCocycle.smoothSections => v.1 a x) (hKc s)
    rw [hπ (K s) a x hx, h1 s a x hx, h1 (Q s) a x hx, hπ s a x hx, hs, hy0x] at e
    rw [(hQ12 _ _).2, (hQ12 _ _).2] at e
    exact e
  · intro y hy y' hy' hfix a x hx
    let Y : B.positiveFieldCocycle.smoothSections := ⟨y, hy⟩
    let Y' : B.positiveFieldCocycle.smoothSections := ⟨y', hy'⟩
    have hY : Q Y = Y := smoothSections_ext fun a x hx => by rw [hπ Y a x hx]; exact (hfix a x hx).1
    have hY' : Q Y' = Y' := smoothSections_ext fun a x hx => by rw [hπ Y' a x hx]; exact (hfix a x hx).2
    have hmem : (fun a x => Q₁ (y a x) (y' a x)) ∈ B.positiveFieldCocycle.smoothSections := ⟨hbs₁ _ _ hy.1 hy'.1, fun a x hx => by
      simp only; rw [hy.2 a x hx, hy'.2 a x hx, map_zero]⟩
    have hU := projection_bilinear_eq_self_of_fixed M m c σ T Q hD hWpV hco hl hQ hval Q₁ hbs₁ hw₁ Y Y' hY hY' ⟨_, hmem⟩
      fun a x hx => rfl
    have e : Q₁ (y a x) (y' a x) = π a x (Q₁ (y a x) (y' a x)) := by
      have := hπ ⟨_, hmem⟩ a x hx
      rwa [hU] at this
    rw [(hQ12 _ _).1] at e
    exact e.symm
  · intro y hy hperp a x hx
    have hz : Q ⟨y, hy⟩ = 0 := hQ.apply_eq_zero_of_orthogonal _ fun z ⟨w, hw, hz⟩ => by rw [hl, hz]; exact hperp w hw
    have := hπ ⟨y, hy⟩ a x hx
    rw [hz] at this
    rw [← this]; rfl

end
end SpanningProjection

theorem exists_spanProjection [Fact ExistsSmoothOrthogonalProjection] [Fact ExistsResolventOnSections] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact DeformationOperatorGlobalProperties] [Fact FunctionLinearEndomorphismIsBundleMap]
    [Fact ParallelOfCommDeformationSecondOrder] [Fact BundleMapOrderZeroWithAdjoint] [Fact ExistsCoordinateScale] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] : ExistsWordSpanProjector := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP m c hm hc
  exact SpanningProjection.exists_isSpanProjection (Fact.out : ExistsSmoothOrthogonalProjection) (Fact.out : ExistsResolventOnSections) (Fact.out : WordValuesAreSections) (Fact.out : SourcesAreSmoothSections)
    (Fact.out : DeformationOperatorGlobalProperties) (Fact.out : FunctionLinearEndomorphismIsBundleMap) (Fact.out : ParallelOfCommDeformationSecondOrder) (Fact.out : BundleMapOrderZeroWithAdjoint) (Fact.out : ExistsCoordinateScale)
    (@Fact.out IntegralPropertiesHold _) (@Fact.out HasSmoothSectionCalculus _) (@Fact.out AtlasPropertiesHold _) hP M m c hm hc

instance instFactExistsWordSpanProjector
    [Fact ExistsSmoothOrthogonalProjection] [Fact ExistsResolventOnSections] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact DeformationOperatorGlobalProperties] [Fact FunctionLinearEndomorphismIsBundleMap]
    [Fact ParallelOfCommDeformationSecondOrder] [Fact BundleMapOrderZeroWithAdjoint] [Fact ExistsCoordinateScale] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] :
    Fact ExistsWordSpanProjector := ⟨exists_spanProjection⟩

end MonopoleEquations
