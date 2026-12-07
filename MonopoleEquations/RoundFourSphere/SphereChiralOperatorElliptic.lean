import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace SphereChiralOperator

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem firstOrderOperator_add (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {u w : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    covariantFirstOrderOperator e Γ γ (u + w) x = covariantFirstOrderOperator e Γ γ u x + covariantFirstOrderOperator e Γ γ w x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_add hu hw, ContinuousLinearMap.add_apply, Pi.add_apply,
    map_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  abel

theorem firstOrderOperator_smul (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (c : ℝ) {u : RealFourSpace → W} {x : RealFourSpace}
    (hu : DifferentiableAt ℝ u x) : covariantFirstOrderOperator e Γ γ (c • u) x = c • covariantFirstOrderOperator e Γ γ u x := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_const_smul hu, ContinuousLinearMap.smul_apply, Pi.smul_apply,
    map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, map_smul]

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}

theorem integral_congr (G : OrthonormalFrameMetric 𝒜) {f g : 𝒜.LocalFamily ℝ} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) :
    G.integral f = G.integral g := by
  unfold OrthonormalFrameMetric.integral
  congr 1
  funext p
  unfold FiniteAtlas.globalize
  exact h _ _ ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec)

theorem familyIntegral_neg (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily ℝ) : G.integral (fun a x => -f a x) = -G.integral f := by
  unfold OrthonormalFrameMetric.integral FiniteAtlas.globalize
  exact integral_neg _

end

theorem symbol_anticommute_inner {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) [Fact GaugeConnectionIdentities] (i j : Fin 4) (v w : V) :
    ⟪P.symbol i v, P.symbol j w⟫ + ⟪P.symbol j v, P.symbol i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  have hd := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := P) Frame.flat univ 0 hP
  rw [real_inner_comm, hd.inner_apply_eq_inner_adjoint j w, real_inner_comm _ (P.symbol j v), hd.inner_apply_eq_inner_adjoint i w, ← inner_add_right,
    hd.adjoint_comp_add_adjoint_comp j i v]
  by_cases h : i = j
  · subst h; simp [real_inner_smul_right, real_inner_comm]
  · rw [if_neg (Ne.symm h), if_neg h, inner_zero_right]

theorem neg_adjointSymbol_anticommute_inner {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) [Fact GaugeConnectionIdentities] (i j : Fin 4) (v w : V) :
    ⟪(-P.adjointSymbol i) v, (-P.adjointSymbol j) w⟫ + ⟪(-P.adjointSymbol j) v, (-P.adjointSymbol i) w⟫ = if i = j then 2 * ⟪v, w⟫ else 0 := by
  simp only [ContinuousLinearMap.neg_apply]
  have hd := (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol (P := P) Frame.flat univ 0 hP
  rw [inner_neg_neg, inner_neg_neg, ← hd.inner_apply_eq_inner_adjoint j, ← hd.inner_apply_eq_inner_adjoint i, ← inner_add_left, hd.comp_adjoint_add_comp_adjoint j i v]
  by_cases h : i = j
  · subst h; simp [real_inner_smul_left]
  · rw [if_neg (Ne.symm h), if_neg h, inner_zero_left]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem mem_smoothSections_isSmooth {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) :
    κ.IsSmoothSection u.1 := u.2.1

theorem differentiableAt_of_mem_smoothSections {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : DifferentiableAt ℝ (u.1 a) x :=
  (((mem_smoothSections_isSmooth u).1 a).differentiableOn (by simp) x hx).differentiableAt
    ((𝒜.chart a).open_target.mem_nhds hx)

theorem exists_chiralOperator_elliptic_decomposition [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticRangeKernelDecomposition] [Fact IntegrationByPartsIdentities] [Fact HasSmoothOperations]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    ∃ (D : B.positiveActionCocycle.smoothSections →ₗ[ℝ] B.negativeActionCocycle.smoothSections) (Dadj : B.negativeActionCocycle.smoothSections →ₗ[ℝ] B.positiveActionCocycle.smoothSections) (σ : InnerProductScale B.positiveActionCocycle.smoothSections)
      (σ' : InnerProductScale B.negativeActionCocycle.smoothSections),
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (D u).1 a x = P.chiralOperator (M.frame a) (A a) (u.1 a) x) ∧
      (∀ u a, ∀ x ∈ 𝒜.chartTarget a, (Dadj u).1 a x = P.chiralOperatorAdjoint (M.frame a) (A a) (u.1 a) x) ∧
      IsEquivalentToCoordinateNorm σ ∧ ZerothInnerEqIntegral M.frameGeometry σ ∧ IsEquivalentToCoordinateNorm σ' ∧ ZerothInnerEqIntegral M.frameGeometry σ' ∧ IsAnticommutingSymbolOp M.frameGeometry D ∧ IsAnticommutingSymbolOp M.frameGeometry Dadj ∧
      (∀ u v, σ'.innerForm 0 (D u) v = σ.innerForm 0 u (Dadj v)) ∧
      σ.IsAdmissible ∧ σ'.IsAdmissible ∧ InnerProductScale.IsElliptic σ σ' D Dadj ∧ InnerProductScale.HasEllipticRegularity σ σ' 1 D ∧ InnerProductScale.HasEllipticRegularity σ' σ 1 Dadj ∧
      FiniteDimensional ℝ (LinearMap.ker D) ∧ FiniteDimensional ℝ (LinearMap.ker Dadj) ∧
      IsCompl (LinearMap.range D) (LinearMap.ker Dadj) ∧
      IsCompl (LinearMap.range Dadj) (LinearMap.ker D) := by
  have hB := (@Fact.out HasAssociatedBundleCocycles _) (B := B) B.positiveActionCocycle hP
  have hκP : B.positiveActionCocycle.IsOrthogonalCocycle := hB.positiveActionCocycle_isOrthogonalCocycle
  have hκM : B.negativeActionCocycle.IsOrthogonalCocycle := hB.negativeActionCocycle_isOrthogonalCocycle
  have hMA := (@Fact.out HasSmoothOperations _) M 0 hP
  have hMH := (@Fact.out HasEquivariantBundleMaps _) M B.positiveActionCocycle hP hκP
  have hmk := (Fact.out : LocalOperatorsExist) X 𝒜 V B.positiveActionCocycle hκP V B.negativeActionCocycle hκM
  have hmk' := (Fact.out : LocalOperatorsExist) X 𝒜 V B.negativeActionCocycle hκM V B.positiveActionCocycle hκP
  obtain ⟨D, hD⟩ := hmk.2.2.1 (fun u a => P.chiralOperator (M.frame a) (A a) (u a)) (fun u => hMA.isSmoothSection_chiralOperator hA (mem_smoothSections_isSmooth u))
    (fun u v a => fun ⦃x⦄ hx => by
      show P.chiralOperator (M.frame a) (A a) (u.1 a + v.1 a) x = P.chiralOperator (M.frame a) (A a) (u.1 a) x + P.chiralOperator (M.frame a) (A a) (v.1 a) x
      exact firstOrderOperator_add _ _ _ (differentiableAt_of_mem_smoothSections u hx) (differentiableAt_of_mem_smoothSections v hx))
    (fun c u a => fun ⦃x⦄ hx => by
      show P.chiralOperator (M.frame a) (A a) (c • u.1 a) x = c • P.chiralOperator (M.frame a) (A a) (u.1 a) x
      exact firstOrderOperator_smul _ _ _ c (differentiableAt_of_mem_smoothSections u hx))
  obtain ⟨Dadj, hDadj⟩ := hmk'.2.2.1 (fun u a => P.chiralOperatorAdjoint (M.frame a) (A a) (u a)) (fun u => hMA.isSmoothSection_chiralSpinorDeriv hA (mem_smoothSections_isSmooth u))
    (fun u v a => fun ⦃x⦄ hx => by
      show -covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (u.1 a + v.1 a) x =
        -covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (u.1 a) x +
          -covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (v.1 a) x
      rw [firstOrderOperator_add _ _ _ (differentiableAt_of_mem_smoothSections u hx) (differentiableAt_of_mem_smoothSections v hx), neg_add])
    (fun c u a => fun ⦃x⦄ hx => by
      show -covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (c • u.1 a) x =
        c • -covariantFirstOrderOperator (M.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (u.1 a) x
      rw [firstOrderOperator_smul _ _ _ c (differentiableAt_of_mem_smoothSections u hx), smul_neg])
  obtain ⟨σ, hσCo, hσL2⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 V B.positiveActionCocycle hκP).1 M.frameGeometry
  obtain ⟨σ', hσ'Co, hσ'L2⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 V B.negativeActionCocycle hκM).1 M.frameGeometry
  have hcP := hMA.positiveSpinorConnection_isMetricConnection hA
  have hcM := hMA.negativeSpinorConnection_isMetricConnection hA
  have hDir : IsAnticommutingSymbolOp M.frameGeometry D := by
    refine ⟨P.symbol, fun a x => ∑ i, P.symbol i ∘L P.positiveSpinorConnection (M.frame a) (A a) x i, fun a => ?_, symbol_anticommute_inner hP,
      fun u a x hx => ?_⟩
    · exact ContDiffOn.sum fun i _ => contDiffOn_const.clm_comp (contDiffOn_pi.1 (hcP.isMetricOn a).contDiffOn i)
    · rw [hD u a hx]
      simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, map_add, Finset.sum_add_distrib, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.comp_apply]
      rfl
  have hDirs : IsAnticommutingSymbolOp M.frameGeometry Dadj := by
    refine ⟨fun i => -P.adjointSymbol i, fun a x => -∑ i, P.adjointSymbol i ∘L P.negativeSpinorConnection (M.frame a) (A a) x i, fun a => ?_,
      neg_adjointSymbol_anticommute_inner hP, fun u a x hx => ?_⟩
    · exact (ContDiffOn.sum fun i _ =>
        contDiffOn_const.clm_comp (contDiffOn_pi.1 (hcM.isMetricOn a).contDiffOn i)).neg
    · rw [hDadj u a hx]
      simp only [QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, covariantDerivAlong, Pi.neg_apply, map_add, Finset.sum_add_distrib, neg_add,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        Finset.sum_neg_distrib]
      rfl
  have hadj : ∀ u v, σ'.innerForm 0 (D u) v = σ.innerForm 0 u (Dadj v) := by
    intro u v
    rw [hσ'L2, hσL2]
    have hibp := ((@Fact.out IntegrationByPartsIdentities _) M.frameGeometry B.positiveActionCocycle (fun a => P.positiveSpinorConnection (M.frame a) (A a)) hκP hcP).2.2 B.negativeActionCocycle
      (fun a => P.negativeSpinorConnection (M.frame a) (A a)) P.symbol P.adjointSymbol hκM hcM hMH.symbol_isConstantBundleMap
      (fun a => (Fact.out : GaugeConnectionIdentities).hasParallelAnticommutingSymbol _ _ _ hP) u.1 v.1 (mem_smoothSections_isSmooth u) (mem_smoothSections_isSmooth v)
    calc M.frameGeometry.integral (fun a x => ⟪(D u).1 a x, v.1 a x⟫)
        = M.frameGeometry.integral (fun a x => ⟪covariantFirstOrderOperator (M.frameGeometry.frame a) (P.positiveSpinorConnection (M.frame a) (A a)) P.symbol (u.1 a) x,
            v.1 a x⟫) := integral_congr _ fun a x hx => by rw [hD u a hx]; rfl
      _ = -M.frameGeometry.integral (fun a x => ⟪u.1 a x,
            covariantFirstOrderOperator (M.frameGeometry.frame a) (P.negativeSpinorConnection (M.frame a) (A a)) P.adjointSymbol (v.1 a) x⟫) := hibp
      _ = M.frameGeometry.integral (fun a x => ⟪u.1 a x, (Dadj v).1 a x⟫) := by
          rw [← familyIntegral_neg]
          exact integral_congr _ fun a x hx => by
            rw [hDadj v a hx]; simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, inner_neg_right]; rfl
  obtain ⟨hg, hg', hell, hhyp⟩ := (Fact.out : FirstOrderSymmetricIsElliptic) X 𝒜 V B.positiveActionCocycle hκP V B.negativeActionCocycle hκM M.frameGeometry σ σ'
    hσCo hσ'Co hσL2 hσ'L2 D Dadj hDir hDirs hadj
  obtain ⟨-, hfin, hcompl, -⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ _ σ' D Dadj hg hg' hell
  obtain ⟨hhyp', hfin', hcompl', -⟩ := (Fact.out : EllipticRangeKernelDecomposition) _ σ' _ σ Dadj D hg' hg ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩
  exact ⟨D, Dadj, σ, σ', fun u a x hx => hD u a hx, fun u a x hx => hDadj u a hx, hσCo, hσL2, hσ'Co,
    hσ'L2, hDir, hDirs, hadj, hg, hg', hell, hhyp, hhyp', hfin, hfin', hcompl, hcompl'⟩

end

end SphereChiralOperator
end MonopoleEquations
