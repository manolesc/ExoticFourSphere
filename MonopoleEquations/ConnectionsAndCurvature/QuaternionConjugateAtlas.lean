import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace QuaternionConjugateAtlas

def quaternionConj (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![y 0, -y 1, -y 2, -y 3]

def quaternionConjLinear : RealFourSpace →ₗ[ℝ] RealFourSpace where
  toFun := quaternionConj
  map_add' x y := by ext i; fin_cases i <;> simp [quaternionConj] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [quaternionConj]

def quaternionConjCLM : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap quaternionConjLinear

theorem quaternionConjCLM_apply (y : RealFourSpace) (i : Fin 4) : quaternionConjCLM y i = ![y 0, -y 1, -y 2, -y 3] i := rfl

@[simp] theorem quaternionConjCLM_quaternionConjCLM (y : RealFourSpace) : quaternionConjCLM (quaternionConjCLM y) = y := by
  ext i; fin_cases i <;> simp [quaternionConjCLM_apply]

theorem norm_quaternionConjCLM (y : RealFourSpace) : ‖quaternionConjCLM y‖ = ‖y‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, quaternionConjCLM_apply]

theorem quaternionConjCLM_ne_zero_iff {y : RealFourSpace} : quaternionConjCLM y ≠ 0 ↔ y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_quaternionConjCLM, norm_ne_zero_iff]

def quaternionConjHomeomorph : RealFourSpace ≃ₜ RealFourSpace where
  toFun := quaternionConjCLM
  invFun := quaternionConjCLM
  left_inv := quaternionConjCLM_quaternionConjCLM
  right_inv := quaternionConjCLM_quaternionConjCLM
  continuous_toFun := quaternionConjCLM.continuous
  continuous_invFun := quaternionConjCLM.continuous

@[simp] theorem quaternionConjHomeomorph_apply (y : RealFourSpace) : quaternionConjHomeomorph y = quaternionConjCLM y := rfl
@[simp] theorem quaternionConjHomeomorph_symm_apply (y : RealFourSpace) : quaternionConjHomeomorph.symm y = quaternionConjCLM y := rfl

theorem toQuaternion_quaternionConjCLM (y : RealFourSpace) : toQuaternion (quaternionConjCLM y) = star (toQuaternion y) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp [toQuaternion, quaternionMk, quaternionConjCLM_apply]

theorem quaternionConjCLM_ofQuaternion (p : ℍ) : quaternionConjCLM (ofQuaternion p) = ofQuaternion (star p) := by
  ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords, quaternionConjCLM_apply]

theorem quaternionConjCLM_quaternionNegInv_quaternionConjCLM (y : RealFourSpace) : quaternionConjCLM (quaternionNegInv (quaternionConjCLM y)) = quaternionNegInv y := by
  simp only [quaternionNegInv, toQuaternion_quaternionConjCLM, quaternionConjCLM_ofQuaternion, star_neg, star_inv₀, star_star]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]

theorem transHomeomorph_quaternionConj_mem_maximalAtlas {φ : OpenPartialHomeomorph X RealFourSpace} (h : φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X) :
    φ.transHomeomorph quaternionConjHomeomorph ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  have hc : ContMDiff (𝓡 4) (𝓡 4) ∞ (quaternionConjCLM : RealFourSpace → RealFourSpace) := quaternionConjCLM.contMDiff
  constructor
  · have h1 := contMDiffOn_of_mem_maximalAtlas h
    exact hc.comp_contMDiffOn h1
  · have h1 := contMDiffOn_symm_of_mem_maximalAtlas h
    exact h1.comp hc.contMDiffOn (fun y hy => hy)

def conjChartPair (T : InversionChartPair X) : InversionChartPair X where
  chart a := (T.chart a).transHomeomorph quaternionConjHomeomorph
  chart_mem_maximalAtlas a := transHomeomorph_quaternionConj_mem_maximalAtlas (T.chart_mem_maximalAtlas a)
  exists_mem_chart_source := T.exists_mem_chart_source
  chart_target_eq_univ a := by
    simp only [OpenPartialHomeomorph.transHomeomorph_target, T.chart_target_eq_univ a, preimage_univ]
  symm_mem_source_iff_ne_zero a b hab y := by
    simp only [OpenPartialHomeomorph.transHomeomorph_symm_apply,
      OpenPartialHomeomorph.transHomeomorph_source, Function.comp_apply, quaternionConjHomeomorph_symm_apply]
    rw [T.symm_mem_source_iff_ne_zero a b hab, quaternionConjCLM_ne_zero_iff]
  transition_eq_quaternionNegInv a b hab y hy := by
    simp only [OpenPartialHomeomorph.transHomeomorph_symm_apply,
      OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, quaternionConjHomeomorph_symm_apply, quaternionConjHomeomorph_apply]
    rw [T.transition_eq_quaternionNegInv a b hab _ (quaternionConjCLM_ne_zero_iff.2 hy), quaternionConjCLM_quaternionNegInv_quaternionConjCLM]

theorem conjChartPair_chart_apply (T : InversionChartPair X) (a : Fin 2) (p : X) : (conjChartPair T).chart a p = quaternionConjCLM (T.chart a p) := rfl
theorem conjChartPair_chart_symm_apply (T : InversionChartPair X) (a : Fin 2) (y : RealFourSpace) :
    ((conjChartPair T).chart a).symm y = (T.chart a).symm (quaternionConjCLM y) := rfl
theorem conjChartPair_chart_source (T : InversionChartPair X) (a : Fin 2) : ((conjChartPair T).chart a).source = (T.chart a).source := rfl
theorem conjChartPair_toFiniteAtlas_chartIndex (T : InversionChartPair X) (p : X) : (conjChartPair T).toFiniteAtlas.chartIndex p = T.toFiniteAtlas.chartIndex p := rfl

theorem stereographicSphere_apply (y : RealFourSpace) :
    Frame.stereographicSphere y = ((1 + ‖y‖ ^ 2) / 2) • ContinuousLinearMap.id ℝ RealFourSpace := rfl

end

end QuaternionConjugateAtlas
end MonopoleEquations
