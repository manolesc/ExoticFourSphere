import MonopoleEquations.LinearizationLimits.ExtendedLinearizationCokernel

open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set

noncomputable section

namespace MonopoleEquations

namespace ExtendedLinearizationAssembly

section

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

set_option maxHeartbeats 1600000 in
theorem linearization_surjective_of_cokernel_trivial (hD : BundleMapOrderZeroWithAdjoint) (hCA : HasSmoothSectionCalculus) (hMA : IntegralPropertiesHold) (hDG : DeformationOperatorGlobalProperties) (hLS : LinearizationMapsSections) (hCo : ExistsCoordinateScale)
    (hCR : SubmoduleGeEllipticRangeEqTop) (hP : P.IsQuaternionicUnitary)
    (M : CompatibleMetric B) (p : ThickeningChoice 𝒜 r s V) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (τ : GaugeFactor r s → ℝ) (hp : p.IsAdmissible B) (hx : p.extension.IsAdmissible P)
    (hc : M.IsSmoothConfigurationSection z.configuration) {σS : InnerProductScale (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections} {σS' : InnerProductScale (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections}
    (hS'c : IsEquivalentToCoordinateNorm σS') (hS'l : ZerothInnerEqIntegral M.frameGeometry σS') (hg : σS.IsAdmissible) (hg' : σS'.IsAdmissible)
    (T : (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections)
    (Ts : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections →ₗ[ℝ] (B.negativeFieldCocycle.orthogonalSum B.positiveFieldCocycle).smoothSections)
    (Wo : (StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) →ₗ[ℝ] (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) (hell : InnerProductScale.IsElliptic σS σS' T Ts)
    (hcomp : ∀ u c' cF a, ∀ x ∈ 𝒜.chartTarget a,
        ((T u + Wo (c', cF)).1 a x).fst.fst = z.linearizedAdjointEquation M (configurationPart u.1) (spinorComponent u.1, c', cF) a x ∧
        ((T u + Wo (c', cF)).1 a x).fst.snd.snd = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).fst ∧
        ((T u + Wo (c', cF)).1 a x).snd.fst = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, c', cF) a x).snd)
    (hcok : ∀ y h, z.IsOrthogonalToRange M τ y h → y = 0 ∧ h = 0) : z.LinearizedFieldEquationsSurjective M τ := by
  obtain ⟨-, -, hTgV, -, -, hAdV, -, -, -, -, hS'V⟩ := isOrthogonalCocycle_fieldBundles hDG hCA hP M
  obtain ⟨il, ils, hil, hilA, hilO⟩ := exists_isOrderZeroOnCoordinateScales_of_constantMap hD M.frameGeometry hAdV hS'V
    (orthogonalSumProd (orthogonalSumProd (0 : InfinitesimalGaugeAlgebra r s →L[ℝ] V) (orthogonalSumProd (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))
      (0 : InfinitesimalGaugeAlgebra r s →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) (0 : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationTargetFiber r s V)) (fun u hu =>
      isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry)
        (isSmoothSection_orthogonalSumMk hCA M.frameGeometry hu (isSmoothSection_zero hCA M.frameGeometry))) (isSmoothSection_zero hCA M.frameGeometry))
  obtain ⟨ib, ibs, hib, hibA, hibO⟩ := exists_isOrderZeroOnCoordinateScales_of_constantMap hD M.frameGeometry hTgV hS'V
    (orthogonalSumProd (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V) (orthogonalSumProd (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] V)
      (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))))) (fun u hu =>
      isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) (isSmoothSection_orthogonalSumMk hCA M.frameGeometry (isSmoothSection_zero hCA M.frameGeometry) hu))
  obtain ⟨τA, hτAc, hτAl⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hAdV
  obtain ⟨τT, hτTc, hτTl⟩ := hasCoordinateL2Scale_of_isOrthogonalCocycle hCo M.frameGeometry hTgV
  have hT : ∀ u, T u ∈ LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo :=
    fun u => Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨u, rfl⟩))
  have hil' : ∀ u, il u ∈ LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo :=
    fun u => Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, rfl⟩))
  have hib' : ∀ u, ib u ∈ LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo :=
    fun u => Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, rfl⟩)
  have hWo' : ∀ u, Wo u ∈ LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo :=
    fun u => Submodule.mem_sup_right ⟨u, rfl⟩
  have htop : LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo = ⊤ := by
    refine (hCR _ σS _ σS' T Ts hg hg' hell _ (fun v hv => ?_)).1 (fun y' hy' => ?_)
    · obtain ⟨u, rfl⟩ := hv
      exact hT u
    have hl0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (y'.1 a x).fst.snd.fst = 0 := by
      have h0 : ils y' = 0 := adjoint_eq_zero_of_inner_range_eq_zero τA σS' (hilO τA σS' hτAc hS'c hτAl hS'l).inner_apply_eq_inner_adjoint y'
        (fun ξ => by rw [σS'.inner_symm]; exact hy' _ (hil' ξ))
      intro a x hx'
      have h1 := hilA y' a x hx' ((y'.1 a x).fst.snd.fst)
      rw [h0] at h1
      have e : (⟪y'.1 a x, orthogonalSumMk (orthogonalSumMk (0 : V) (orthogonalSumMk (y'.1 a x).fst.snd.fst (0 : SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) (0 : DeformationTargetFiber r s V)⟫ : ℝ) =
          ⟪(y'.1 a x).fst.snd.fst, (y'.1 a x).fst.snd.fst⟫ := by
        rw [inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_right, add_zero, inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd,
          inner_zero_right, zero_add, inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_right, add_zero]
      have h2 : (⟪(y'.1 a x).fst.snd.fst, (y'.1 a x).fst.snd.fst⟫ : ℝ) = 0 := by
        rw [← e]
        exact h1.symm.trans (inner_zero_left _)
      exact inner_self_eq_zero.mp h2
    have hb0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (y'.1 a x).snd.snd = 0 := by
      have h0 : ibs y' = 0 := adjoint_eq_zero_of_inner_range_eq_zero τT σS' (hibO τT σS' hτTc hS'c hτTl hS'l).inner_apply_eq_inner_adjoint y'
        (fun ξ => by rw [σS'.inner_symm]; exact hy' _ (hib' ξ))
      intro a x hx'
      have h1 := hibA y' a x hx' ((y'.1 a x).snd.snd)
      rw [h0] at h1
      have e : (⟪y'.1 a x, orthogonalSumMk (0 : DeformationDomainFiber r s V) (orthogonalSumMk (0 : V) (y'.1 a x).snd.snd)⟫ : ℝ) =
          ⟪(y'.1 a x).snd.snd, (y'.1 a x).snd.snd⟫ := by
        rw [inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd, inner_zero_right, zero_add, inner_orthogonalSum_eq, orthogonalSumMk_fst, orthogonalSumMk_snd,
          inner_zero_right, zero_add]
      have h2 : (⟪(y'.1 a x).snd.snd, (y'.1 a x).snd.snd⟫ : ℝ) = 0 := by
        rw [← e]
        exact h1.symm.trans (inner_zero_left _)
      exact inner_self_eq_zero.mp h2
    have hck : z.IsOrthogonalToRange M τ (equationPart y'.1) (positiveSpinorPart y'.1) := by
      refine ⟨equationPart_mem_smoothSections hCA M y', positiveSpinorPart_mem_smoothSections hCA M y', fun u hu ξ hξ => ?_⟩
      have e := zerothInner_eq_l2Inner_linearized hCA hMA hDG hLS hP M p z τ hp hx hc hS'l T Wo hcomp y' hl0 hb0
        ⟨ofSpinorAndDeformation ξ.1 u, ofSpinorAndConfiguration_mem_smoothSections hCA M hξ hu⟩ ξ.2.1 ξ.2.2
      rw [hy' _ (Submodule.add_mem _ (hT _) (hWo' _))] at e
      exact e.symm
    obtain ⟨hY0, hH0⟩ := hcok _ _ hck
    apply Subtype.ext
    funext a x
    by_cases hx' : x ∈ 𝒜.chartTarget a
    · have a1 : (y'.1 a x).fst.fst = 0 := congrFun (congrFun hH0 a) x
      have a2 := congrFun (congrFun hY0 a) x
      have a3 : (y'.1 a x).fst.snd.snd = 0 := congrArg (fun t => t.fst) a2
      have a4 : (y'.1 a x).snd.fst = 0 := congrArg (fun t => t.snd) a2
      show orthogonalSumMk (orthogonalSumMk (y'.1 a x).fst.fst (orthogonalSumMk (y'.1 a x).fst.snd.fst (y'.1 a x).fst.snd.snd))
        (orthogonalSumMk (y'.1 a x).snd.fst (y'.1 a x).snd.snd) = 0
      rw [a1, hl0 a x hx', a3, a4, hb0 a x hx']
      rfl
    · exact y'.2.2 a x hx'
  intro y hy h hh
  have ht : (⟨ofEquationAndSpinor y h, ofEquationAndSpinor_mem_smoothSections hCA M hy hh⟩ : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections) ∈
      LinearMap.range T ⊔ LinearMap.range il ⊔ LinearMap.range ib ⊔ LinearMap.range Wo := by
    rw [htop]
    trivial
  obtain ⟨e1, he1, d, ⟨q, rfl⟩, h1⟩ := Submodule.mem_sup.mp ht
  obtain ⟨e2, he2, c0, ⟨b0, rfl⟩, h2⟩ := Submodule.mem_sup.mp he1
  obtain ⟨a0, ⟨u, rfl⟩, l0, ⟨ξ0, rfl⟩, h3⟩ := Submodule.mem_sup.mp he2
  have key : ∀ a x, ofEquationAndSpinor y h a x = (T u + Wo (q.1, q.2)).1 a x + ((il ξ0).1 a x + (ib b0).1 a x) := by
    intro a x
    have h4 : T u + il ξ0 + ib b0 + Wo q = ⟨ofEquationAndSpinor y h, ofEquationAndSpinor_mem_smoothSections hCA M hy hh⟩ := by
      rw [h3, h2, h1]
    have h5 := congrArg (fun t : (B.positiveFieldCocycle.orthogonalSum B.negativeFieldCocycle).smoothSections => t.1 a x) h4
    simp only [Submodule.coe_add, Pi.add_apply] at h5 ⊢
    rw [← h5]
    abel
  have k1 : ∀ a x, ((il ξ0).1 a x).fst.fst = 0 ∧ ((il ξ0).1 a x).fst.snd.snd = 0 ∧
      ((il ξ0).1 a x).snd.fst = 0 := fun a x => by
    rw [hil]
    exact ⟨rfl, rfl, rfl⟩
  have k2 : ∀ a x, ((ib b0).1 a x).fst.fst = 0 ∧ ((ib b0).1 a x).fst.snd.snd = 0 ∧
      ((ib b0).1 a x).snd.fst = 0 := fun a x => by
    rw [hib]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨configurationPart u.1, configurationPart_mem_smoothSections hCA M u, (spinorComponent u.1, q.1, q.2), spinorComponent_mem_smoothSections hCA M u, fun a x hx' => ?_,
    fun a x hx' => ?_⟩
  · obtain ⟨-, c2, c3⟩ := hcomp u q.1 q.2 a x hx'
    have f2 : (y a x).fst = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, q.1, q.2) a x).fst := by
      have := congrArg (fun t => t.fst.snd.snd) (key a x)
      simp only [fst_add, snd_add, (k1 a x).2.1, (k2 a x).2.1, add_zero, c2] at this
      exact this
    have f3 : (y a x).snd = (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, q.1, q.2) a x).snd := by
      have := congrArg (fun t => t.snd.fst) (key a x)
      simp only [fst_add, snd_add, (k1 a x).2.2, (k2 a x).2.2, add_zero, c3] at this
      exact this
    show orthogonalSumMk (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, q.1, q.2) a x).fst
      (z.linearizedFieldEquations M τ (configurationPart u.1) (spinorComponent u.1, q.1, q.2) a x).snd = orthogonalSumMk (y a x).fst (y a x).snd
    rw [f2, f3]
  · obtain ⟨c1, -, -⟩ := hcomp u q.1 q.2 a x hx'
    have := congrArg (fun t => t.fst.fst) (key a x)
    simp only [fst_add, (k1 a x).1, (k2 a x).1, add_zero, c1] at this
    exact this.symm

end

end ExtendedLinearizationAssembly

open ExtendedLinearizationAssembly in
theorem surjectivity_of_trivial_cokernel [Fact SubmoduleGeEllipticRangeEqTop] [Fact OrderZeroOperatorCalculus] [Fact BundleMapOrderZeroWithAdjoint] [Fact WordValueDerivIsOrderZero] [Fact LinearizationMapsSections]
    [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticOrderZeroPerturbation] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact ExistsResolventOnSections]
    [Fact WordValuesAreSections] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : LinearizationSurjectiveOfCokernelTrivial := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP p z τ hp hx hc
  obtain ⟨σS, σS', T, Ts, Wo, -, hS'c, -, hS'l, hg, hg', hell, hcomp⟩ :=
    exists_elliptic_extended_linearization (Fact.out : BundleMapOrderZeroWithAdjoint) (Fact.out : OrderZeroOperatorCalculus) (@Fact.out HasSmoothSectionCalculus _) (Fact.out : DeformationOperatorGlobalProperties)
      (Fact.out : DeformationOperatorLocalCalculus) (@Fact.out HasSmoothOperations _) (@Fact.out IntegralPropertiesHold _) (Fact.out : WordValueDerivIsOrderZero) (Fact.out : ExistsCoordinateScale)
      (Fact.out : ExistsResolventOnSections) (Fact.out : WordValuesAreSections) (Fact.out : FirstOrderSymmetricIsElliptic) (Fact.out : EllipticOrderZeroPerturbation) hP M p z τ hp hx hc
  exact ⟨linearization_surjective_of_cokernel_trivial (Fact.out : BundleMapOrderZeroWithAdjoint) (@Fact.out HasSmoothSectionCalculus _) (@Fact.out IntegralPropertiesHold _) (Fact.out : DeformationOperatorGlobalProperties)
      (Fact.out : LinearizationMapsSections) (Fact.out : ExistsCoordinateScale) (Fact.out : SubmoduleGeEllipticRangeEqTop) hP M p z τ hp hx hc hS'c hS'l hg hg' T Ts Wo
      hell hcomp,
    exists_finiteDimensional_coker (@Fact.out HasSmoothSectionCalculus _) (@Fact.out IntegralPropertiesHold _) (Fact.out : DeformationOperatorGlobalProperties) (Fact.out : LinearizationMapsSections)
      (Fact.out : EllipticRangeKernelDecomposition) hP M p z τ hp hx hc hS'l hg hg' T Ts Wo hell hcomp⟩

instance instFactLinearizationSurjectiveOfCokernelTrivial
    [Fact SubmoduleGeEllipticRangeEqTop] [Fact OrderZeroOperatorCalculus] [Fact BundleMapOrderZeroWithAdjoint] [Fact WordValueDerivIsOrderZero] [Fact LinearizationMapsSections]
    [Fact FirstOrderSymmetricIsElliptic] [Fact EllipticOrderZeroPerturbation] [Fact EllipticRangeKernelDecomposition] [Fact ExistsCoordinateScale] [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact ExistsResolventOnSections]
    [Fact WordValuesAreSections] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] : Fact LinearizationSurjectiveOfCokernelTrivial := ⟨surjectivity_of_trivial_cokernel⟩

end MonopoleEquations
