import MonopoleEquations.ConnectionsAndCurvature.ExtensionByZeroFromChart
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
open CocycleBundleSections

theorem hasSmoothSectionCalculus_of_localIsometryNaturality [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : HasSmoothSectionCalculus := by
  intro X _ _ _ _ _ 𝒜 G W _ _ _ W' _ _ _ κ κ'
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hI : LocalIsometryNaturality := Fact.out (p := LocalIsometryNaturality)
  exact {
    transitionRotation_self := transitionRotation_self hA G
    transitionRotation_cocycle := transitionRotation_mul_transitionRotation hA G
    trivial_isOrthogonalCocycle := isOrthogonalCocycle_trivial
    cotangentTensor_isOrthogonalCocycle := isOrthogonalCocycle_cotangentTensor hA hI G
    isOrthogonalCocycle_cotangentTensorPow := isOrthogonalCocycle_cotangentTensorPow hA hI G
    orthogonalSum_isOrthogonalCocycle := isOrthogonalCocycle_orthogonalSum
    inner_apply_apply_eq := inner_apply_apply_of_isOrthogonalCocycle
    apply_mul_apply_transition_eq_one := mul_swap_eq_one_of_isOrthogonalCocycle hA
    isSmoothSection_zero := isSmoothSection_zero
    isSmoothSection_add := isSmoothSection_add
    isSmoothSection_sub := isSmoothSection_sub
    isSmoothSection_neg := isSmoothSection_neg
    isSmoothSection_smul := isSmoothSection_smul
    isSmoothSection_congr := isSmoothSection_congr hA
    isSmoothSection_indicatorTarget := isSmoothSection_indicatorTarget hA
    isSmoothSection_map := isSmoothSection_map_of_isConstantBundleMap
    hom_cotangentTensorMap := isConstantBundleMap_cotangentTensor hI G
    isSmoothSection_pair := isSmoothSection_orthogonalSum
    hom_orthogonalSumFst := isConstantBundleMap_orthogonalSumFst
    hom_orthogonalSumSnd := isConstantBundleMap_orthogonalSumSnd
    isSmooth_inner := isContinuous_inner_and_isSmooth_inner
    isSmooth_norm_sq := isContinuous_norm_and_sq_and_isSmooth_sq
    trivial_isSmoothSection_iff := trivial_isSmoothSection_iff
    exists_isSmoothSection_extend_zero := fun hκ a => exists_isSmoothSection_eqOn_of_compact_support hA hκ a }

instance instFactHasSmoothSectionCalculus [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : Fact HasSmoothSectionCalculus :=
  ⟨hasSmoothSectionCalculus_of_localIsometryNaturality⟩

end MonopoleEquations
