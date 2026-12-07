import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SliceCoordinates
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology RegularValuePreimage

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace GradientSlabData.IsolatedCriticalPair.NormalFormData

variable {T : S.IsolatedCriticalPair p q b} {lam k : ℕ} (Fr : T.NormalFormData lam k)

def unstablePiLpToPi : EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin lam → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin lam => ℝ) : EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin lam → ℝ))
def stablePiLpToPi : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ) : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))
def piToUnstablePiLp : (Fin lam → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin lam) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin lam => ℝ)).symm : (Fin lam → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin lam))
def piToStablePiLp : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  [T2Space M] in
@[simp] lemma unstablePiLpToPi_apply (y : EuclideanSpace ℝ (Fin lam)) :
    (unstablePiLpToPi : EuclideanSpace ℝ (Fin lam) →L[ℝ] _) y = WithLp.ofLp y := rfl
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  [T2Space M] in
@[simp] lemma stablePiLpToPi_apply (z : EuclideanSpace ℝ (Fin k)) :
    (stablePiLpToPi : EuclideanSpace ℝ (Fin k) →L[ℝ] _) z = WithLp.ofLp z := rfl
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  [T2Space M] in
@[simp] lemma piToUnstablePiLp_apply (y : Fin lam → ℝ) :
    (piToUnstablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin lam)) y = WithLp.toLp 2 y := rfl
omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  [T2Space M] in
@[simp] lemma piToStablePiLp_apply (z : Fin k → ℝ) :
    (piToStablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin k)) z = WithLp.toLp 2 z := rfl

def sliceTangentInclusion : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank : ((Fin lam → ℝ) × ℝ × (Fin k → ℝ)) →L[ℝ]
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)).comp
    ((unstablePiLpToPi : EuclideanSpace ℝ (Fin lam) →L[ℝ] (Fin lam → ℝ)).prodMap
      ((ContinuousLinearMap.inr ℝ ℝ (Fin k → ℝ)).comp (stablePiLpToPi : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin k → ℝ))))

lemma sliceTangentInclusion_apply (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.sliceTangentInclusion v = tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 0, WithLp.ofLp v.2) := rfl

def unstableCoord : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] (Fin lam → ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin lam → ℝ) (ℝ × (Fin k → ℝ))).comp
    ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ]
      (Fin lam → ℝ) × ℝ × (Fin k → ℝ))
def axisCoord : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).comp ((ContinuousLinearMap.snd ℝ (Fin lam → ℝ) (ℝ × (Fin k → ℝ))).comp
    ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ]
      (Fin lam → ℝ) × ℝ × (Fin k → ℝ)))
def stableCoord : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] (Fin k → ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)).comp ((ContinuousLinearMap.snd ℝ (Fin lam → ℝ) (ℝ × (Fin k → ℝ))).comp
    ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ]
      (Fin lam → ℝ) × ℝ × (Fin k → ℝ)))

lemma unstableCoord_apply (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.unstableCoord w = ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).1 := rfl
lemma axisCoord_apply (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.axisCoord w = ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.1 := rfl
lemma stableCoord_apply (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.stableCoord w = ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm w).2.2 := rfl
@[simp] lemma unstableCoord_tripleConcatEquiv (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) : Fr.unstableCoord (tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z)) = y := by
  rw [unstableCoord_apply, ContinuousLinearEquiv.symm_apply_apply]
@[simp] lemma axisCoord_tripleConcatEquiv (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) : Fr.axisCoord (tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z)) = u := by
  rw [axisCoord_apply, ContinuousLinearEquiv.symm_apply_apply]
@[simp] lemma stableCoord_tripleConcatEquiv (y : Fin lam → ℝ) (u : ℝ) (z : Fin k → ℝ) : Fr.stableCoord (tripleConcatEquiv Fr.index_succ_add_eq_finrank (y, u, z)) = z := by
  rw [stableCoord_apply, ContinuousLinearEquiv.symm_apply_apply]

lemma upperSliceCrossing_eq (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.upperSliceCrossing w = ((piToUnstablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin lam)) ((-((2 * Fr.sliceParameter) / Fr.axisCoord w)) • Fr.unstableCoord w),
    (piToStablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin k)) ((-(Fr.axisCoord w / (2 * Fr.sliceParameter))) • Fr.stableCoord w)) := rfl

lemma lowerSliceCrossing_eq (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.lowerSliceCrossing w = ((piToUnstablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin lam)) ((Fr.axisCoord w / (2 * Fr.sliceParameter)) • Fr.unstableCoord w),
    (piToStablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin k)) (((2 * Fr.sliceParameter) / Fr.axisCoord w) • Fr.stableCoord w)) := rfl

def fderivUpperSliceCoords : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  ((2 : ℝ) • ((piToUnstablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin lam)).comp Fr.unstableCoord)).prod
    ((1 / 2 : ℝ) • ((piToStablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).comp Fr.stableCoord))

lemma fderivUpperSliceCoords_apply (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.fderivUpperSliceCoords w = (WithLp.toLp 2 ((2 : ℝ) • Fr.unstableCoord w), WithLp.toLp 2 ((1 / 2 : ℝ) • Fr.stableCoord w)) := by
  simp [fderivUpperSliceCoords, WithLp.toLp_smul]

theorem hasFDerivAt_upperSliceCrossing : HasFDerivAt Fr.upperSliceCrossing Fr.fderivUpperSliceCoords (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) := by
  have hε := Fr.sliceParameter_pos
  have hu0 : Fr.axisCoord (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) ≠ 0 := by rw [axisCoord_tripleConcatEquiv]; linarith
  have hc1 : DifferentiableAt ℝ (fun w => -((2 * Fr.sliceParameter) / Fr.axisCoord w)) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) :=
    (((Fr.axisCoord.differentiableAt.inv hu0).const_mul (2 * Fr.sliceParameter)).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp only [div_eq_mul_inv, Pi.neg_apply, Pi.inv_apply])
  have hc2 : DifferentiableAt ℝ (fun w => -(Fr.axisCoord w / (2 * Fr.sliceParameter))) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) :=
    ((Fr.axisCoord.differentiableAt.mul_const (2 * Fr.sliceParameter)⁻¹).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp only [div_eq_mul_inv, Pi.neg_apply])
  have h1 := (piToUnstablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin lam)).hasFDerivAt.comp _
    (hc1.hasFDerivAt.smul Fr.unstableCoord.hasFDerivAt)
  have h2 := (piToStablePiLp : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).hasFDerivAt.comp _
    (hc2.hasFDerivAt.smul Fr.stableCoord.hasFDerivAt)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun w => Prod.ext ?_ ?_)
  · simp only [fderivUpperSliceCoords, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, unstableCoord_tripleConcatEquiv, axisCoord_tripleConcatEquiv, smul_zero, add_zero,
      map_smul]
    congr 1
    field_simp
  · simp only [fderivUpperSliceCoords, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, stableCoord_tripleConcatEquiv, axisCoord_tripleConcatEquiv, smul_zero, add_zero,
      map_smul]
    congr 1
    field_simp

lemma fderivUpperSliceCoords_axis_eq_zero (c : ℝ) : Fr.fderivUpperSliceCoords (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, c, 0)) = 0 := by
  rw [fderivUpperSliceCoords_apply, unstableCoord_tripleConcatEquiv, stableCoord_tripleConcatEquiv, smul_zero, smul_zero]; rfl

lemma snd_fderivUpperSliceCoords_of_memStableSubspace {w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hw : MemStableSubspace (lam + 1) w) : (Fr.fderivUpperSliceCoords w).2 = 0 := by
  obtain ⟨⟨y, u, z⟩, rfl⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective w
  rw [memStableSubspace_succ_tripleConcatEquiv_iff] at hw
  rw [fderivUpperSliceCoords_apply, stableCoord_tripleConcatEquiv, hw, smul_zero]; rfl

lemma snd_fderivUpperSliceCoords_two_smul_stable (z : EuclideanSpace ℝ (Fin k)) :
    (Fr.fderivUpperSliceCoords (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 0, (2 : ℝ) • WithLp.ofLp z))).2 = z := by
  rw [fderivUpperSliceCoords_apply, stableCoord_tripleConcatEquiv, smul_smul]; norm_num

def mfderivLowerChartSymm (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Fr.lowerChart.chart.symm w
def mfderivUpperChartSymm (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Fr.upperChart.chart.symm w
def mfderivLowerChart (x : M) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
  mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) Fr.lowerChart.chart x
def mfderivUpperChart (x : M) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :=
  mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) Fr.upperChart.chart x

lemma mfderivLowerChartSymm_def (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.mfderivLowerChartSymm w =
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Fr.lowerChart.chart.symm w :=
  rfl
lemma mfderivUpperChartSymm_def (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.mfderivUpperChartSymm w =
      mfderiv 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) (𝓡 (n + 1)) Fr.upperChart.chart.symm w :=
  rfl
lemma mfderivLowerChart_def (x : M) :
    Fr.mfderivLowerChart x = mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
      Fr.lowerChart.chart x := rfl
lemma mfderivUpperChart_def (x : M) :
    Fr.mfderivUpperChart x = mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
      Fr.upperChart.chart x := rfl

lemma lowerSliceAxisPoint_mem_source : Fr.lowerSliceAxisPoint ∈ Fr.lowerChart.chart.source :=
  Fr.lowerChart.chart.map_target (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [Fr.abs_two_mul_sliceParameter]; exact Fr.two_mul_sliceParameter_le_radius))

lemma lowerChart_lowerSliceAxisPoint : Fr.lowerChart.chart Fr.lowerSliceAxisPoint = tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0) :=
  Fr.lowerChart.chart.right_inv (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [Fr.abs_two_mul_sliceParameter]; exact Fr.two_mul_sliceParameter_le_radius))

lemma mfderivUpperChart_mfderivUpperChartSymm (w : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    Fr.mfderivUpperChart Fr.upperLevelAxisPoint (Fr.mfderivUpperChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) w) = w := by
  have h := Fr.upperChart.mdifferentiable.comp_symm_deriv (Fr.upperChart.chart.map_source Fr.upperLevelAxisPoint_mem_upperChart_source)
  rw [Fr.upperChart.chart.left_inv Fr.upperLevelAxisPoint_mem_upperChart_source, Fr.upperChart_upperLevelAxisPoint] at h
  exact DFunLike.congr_fun h w

lemma mfderivUpperChart_cutoffFieldInModel_upperLevelAxisPoint : Fr.mfderivUpperChart Fr.upperLevelAxisPoint (S.cutoffFieldInModel Fr.upperLevelAxisPoint) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, Fr.sliceParameter, 0) := by
  have h := Fr.upperChart.mfderiv_vectorField_eq Fr.upperLevelAxisPoint Fr.upperLevelAxisPoint_mem_upperChart_source
  rw [Fr.upperChart_upperLevelAxisPoint, normalFormField_succ_tripleConcatEquiv, neg_zero, neg_neg] at h
  rw [mfderivUpperChart_def, S.cutoffFieldInModel_eq, Fr.upperChart.cutoffField_eq_vectorField Fr.upperLevelAxisPoint_mem_upperChart_source]
  exact h

lemma cutoffFieldInModel_lowerSliceAxisPoint : S.cutoffFieldInModel Fr.lowerSliceAxisPoint = Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) := by
  have h := Fr.lowerChart.mfderiv_symm_normalFormField (Fr.tripleConcatEquiv_axis_mem_lowerChart_target (by rw [Fr.abs_two_mul_sliceParameter]; exact Fr.two_mul_sliceParameter_le_radius))
  rw [normalFormField_tripleConcatEquiv, neg_zero] at h
  rw [S.cutoffFieldInModel_eq, Fr.lowerChart.cutoffField_eq_vectorField Fr.lowerSliceAxisPoint_mem_source]
  exact h.symm

def mfderivUpperSliceCoordsAtAxis : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  Fr.fderivUpperSliceCoords.comp (Fr.mfderivUpperChart Fr.upperLevelAxisPoint)

lemma mfderivUpperSliceCoordsAtAxis_apply (e : EuclideanSpace ℝ (Fin (n + 1))) : Fr.mfderivUpperSliceCoordsAtAxis e = Fr.fderivUpperSliceCoords (Fr.mfderivUpperChart Fr.upperLevelAxisPoint e) := rfl

lemma mfderivUpperSliceCoordsAtAxis_cutoffFieldInModel : Fr.mfderivUpperSliceCoordsAtAxis (S.cutoffFieldInModel Fr.upperLevelAxisPoint) = 0 := by rw [mfderivUpperSliceCoordsAtAxis_apply, mfderivUpperChart_cutoffFieldInModel_upperLevelAxisPoint, fderivUpperSliceCoords_axis_eq_zero]

lemma snd_mfderivUpperSliceCoordsAtAxis_of_mem_contractingSubspace {e : EuclideanSpace ℝ (Fin (n + 1))} (he : e ∈ Fr.upperChart.contractingSubspace Fr.upperLevelAxisPoint) :
    (Fr.mfderivUpperSliceCoordsAtAxis e).2 = 0 := by
  obtain ⟨w, hw, rfl⟩ := he
  replace hw : MemStableSubspace (lam + 1) w := hw
  change (Fr.fderivUpperSliceCoords (Fr.mfderivUpperChart Fr.upperLevelAxisPoint (Fr.mfderivUpperChartSymm (Fr.upperChart.chart Fr.upperLevelAxisPoint) w))).2 = 0
  rw [Fr.upperChart_upperLevelAxisPoint, mfderivUpperChart_mfderivUpperChartSymm]
  exact Fr.snd_fderivUpperSliceCoords_of_memStableSubspace hw

lemma snd_mfderivUpperSliceCoordsAtAxis_mfderivUpperChartSymm (z : EuclideanSpace ℝ (Fin k)) :
    (Fr.mfderivUpperSliceCoordsAtAxis (Fr.mfderivUpperChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 0, (2 : ℝ) • WithLp.ofLp z)))).2 = z := by
  rw [mfderivUpperSliceCoordsAtAxis_apply, mfderivUpperChart_mfderivUpperChartSymm, snd_fderivUpperSliceCoords_two_smul_stable]

lemma axisCoord_upperChart_levelProjection_ne_zero : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel Fr.lowerSliceAxisPoint))).2.1 ≠ 0 := by
  rw [Fr.levelProjection_lowerSliceAxisPoint, Fr.upperChart_upperLevelAxisPoint, ContinuousLinearEquiv.symm_apply_apply]; exact neg_ne_zero.2 Fr.sliceParameter_pos.ne'

lemma mdifferentiableAt_upperSliceCoord_lowerSliceAxisPoint :
    MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCoord Fr.lowerSliceAxisPoint :=
  (Fr.contMDiffAt_upperSliceCoord Fr.lowerSliceAxisPoint_mem_orbitsMeetingLevel (by rw [Fr.levelProjection_lowerSliceAxisPoint]; exact Fr.upperLevelAxisPoint_mem_upperChart_source) Fr.axisCoord_upperChart_levelProjection_ne_zero).mdifferentiableAt
    (by simp)

theorem mfderiv_upperSliceCoord_lowerSliceAxisPoint (e : EuclideanSpace ℝ (Fin (n + 1))) :
    mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCoord Fr.lowerSliceAxisPoint e =
      Fr.mfderivUpperSliceCoordsAtAxis (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint e) := by
  have hpo : S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint = Fr.upperLevelAxisPoint := Fr.levelProjection_lowerSliceAxisPoint
  have hproj : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel x) x) Fr.lowerSliceAxisPoint :=
    (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection Fr.lowerSliceAxisPoint_mem_orbitsMeetingLevel).mdifferentiableAt (by simp)
  have hΨ : MDifferentiableAt (𝓡 (n + 1)) 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
      Fr.upperChart.chart (S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint) := by
    rw [hpo]; exact Fr.upperChart.mdifferentiableAt_chart Fr.upperLevelAxisPoint_mem_upperChart_source
  have hR : HasMFDerivAt 𝓘(ℝ, (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
      𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCrossing
      (Fr.upperChart.chart (S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint)) Fr.fderivUpperSliceCoords := by
    rw [hpo, Fr.upperChart_upperLevelAxisPoint]; exact Fr.hasFDerivAt_upperSliceCrossing.hasMFDerivAt
  have h := (HasMFDerivAt.comp Fr.lowerSliceAxisPoint (f := fun x => S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel x) x) (hR.comp _ hΨ.hasMFDerivAt)
    hproj.hasMFDerivAt).mfderiv
  have hfun : (Fr.upperSliceCrossing ∘ Fr.upperChart.chart) ∘ (fun x => S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel x) x) = Fr.upperSliceCoord := rfl
  rw [hfun] at h
  rw [h]
  change Fr.fderivUpperSliceCoords (Fr.mfderivUpperChart (S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint)
    (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (fun x => S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel x) x) Fr.lowerSliceAxisPoint e)) = _
  rw [S.mfderiv_levelProjection_apply Fr.regularInteriorLevel_upperWorkingLevel Fr.lowerSliceAxisPoint_mem_orbitsMeetingLevel]
  change Fr.fderivUpperSliceCoords (Fr.mfderivUpperChart (S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint) ((realMfderiv (𝓡 (n + 1)) (S.crossingTime Fr.upperWorkingLevel) Fr.lowerSliceAxisPoint e) •
      S.cutoffFieldInModel (S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint) + S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint e)) = Fr.mfderivUpperSliceCoordsAtAxis (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint e)
  rw [map_add, map_smul, map_add, map_smul, hpo, ← mfderivUpperSliceCoordsAtAxis_apply, ← mfderivUpperSliceCoordsAtAxis_apply, mfderivUpperSliceCoordsAtAxis_cutoffFieldInModel, smul_zero, zero_add]

lemma lowerSliceModel_eq_add_sliceTangentInclusion (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0) + Fr.sliceTangentInclusion v := by
  rw [sliceTangentInclusion_apply, ← map_add, Prod.mk_add_mk, Prod.mk_add_mk, zero_add, add_zero, zero_add]

theorem hasFDerivAt_lowerSliceModel (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) =>
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2)) Fr.sliceTangentInclusion v := by
  have : (fun v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) =>
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2)) =
      fun v => tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0) + Fr.sliceTangentInclusion v := funext Fr.lowerSliceModel_eq_add_sliceTangentInclusion
  rw [this]; exact Fr.sliceTangentInclusion.hasFDerivAt.const_add _

theorem hasMFDerivAt_lowerSliceEmbedding {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.radius) :
    HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) (𝓡 (n + 1)) Fr.lowerSliceEmbedding v
      ((Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp v.1, 2 * Fr.sliceParameter, WithLp.ofLp v.2))).comp Fr.sliceTangentInclusion) :=
  (Fr.lowerChart.mdifferentiable.mdifferentiableAt_symm (Fr.tripleConcatEquiv_slice_mem_lowerChart_target hv.le)).hasMFDerivAt.comp v
    (Fr.hasFDerivAt_lowerSliceModel v).hasMFDerivAt

lemma lowerSliceModel_zero :
    tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)).1, 2 * Fr.sliceParameter,
      WithLp.ofLp (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)).2) =
      tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0) := by
  simp

theorem hasMFDerivAt_lowerSliceEmbedding_zero :
    HasMFDerivAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) (𝓡 (n + 1)) Fr.lowerSliceEmbedding 0
      ((Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0))).comp Fr.sliceTangentInclusion) := by
  have := Fr.hasMFDerivAt_lowerSliceEmbedding Fr.norm_zero_lt_radius
  rwa [lowerSliceModel_zero] at this

lemma exists_eq_add_smul_of_mem_expandingSubspace {e : EuclideanSpace ℝ (Fin (n + 1))} (he : e ∈ Fr.lowerChart.expandingSubspace Fr.lowerSliceAxisPoint) :
    ∃ (z : EuclideanSpace ℝ (Fin k)) (c : ℝ),
      e = Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) (Fr.sliceTangentInclusion (0, z)) + c • S.cutoffFieldInModel Fr.lowerSliceAxisPoint := by
  obtain ⟨w, hw, rfl⟩ := he
  replace hw : MemUnstableSubspace lam w := hw
  obtain ⟨⟨y, u, z⟩, rfl⟩ := (tripleConcatEquiv Fr.index_succ_add_eq_finrank).surjective w
  rw [memUnstableSubspace_tripleConcatEquiv_iff] at hw
  subst hw
  refine ⟨WithLp.toLp 2 z, u / (2 * Fr.sliceParameter), ?_⟩
  change Fr.mfderivLowerChartSymm (Fr.lowerChart.chart Fr.lowerSliceAxisPoint) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, u, z)) = _
  rw [Fr.lowerChart_lowerSliceAxisPoint, cutoffFieldInModel_lowerSliceAxisPoint, ← map_smul, ← map_add, sliceTangentInclusion_apply]
  congr 1
  change tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, u, z) = tripleConcatEquiv Fr.index_succ_add_eq_finrank (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin lam)), 0,
    WithLp.ofLp (WithLp.toLp 2 z)) + (u / (2 * Fr.sliceParameter)) • tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)
  rw [WithLp.ofLp_zero, WithLp.ofLp_toLp, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (by simp) (Prod.ext (by simp [div_mul_cancel₀ u Fr.two_mul_sliceParameter_ne_zero]) (by simp))

def lowerToUpperTransitionDeriv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
    (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  Fr.mfderivUpperSliceCoordsAtAxis.comp ((S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint).comp ((Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0))).comp Fr.sliceTangentInclusion))

lemma lowerToUpperTransitionDeriv_apply (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerToUpperTransitionDeriv v = Fr.mfderivUpperSliceCoordsAtAxis (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint (Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) (Fr.sliceTangentInclusion v))) := rfl

theorem hasFDerivAt_lowerToUpperTransition : HasFDerivAt Fr.lowerToUpperTransition Fr.lowerToUpperTransitionDeriv 0 := by
  have h1 := Fr.hasMFDerivAt_lowerSliceEmbedding_zero
  have h2 : HasMFDerivAt (𝓡 (n + 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCoord
      (Fr.lowerSliceEmbedding 0)
      (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCoord Fr.lowerSliceAxisPoint) :=
    Fr.mdifferentiableAt_upperSliceCoord_lowerSliceAxisPoint.hasMFDerivAt
  have h := h2.comp 0 h1
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) Fr.upperSliceCoord Fr.lowerSliceAxisPoint
    (Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) (Fr.sliceTangentInclusion v)) = Fr.lowerToUpperTransitionDeriv v
  rw [mfderiv_upperSliceCoord_lowerSliceAxisPoint, lowerToUpperTransitionDeriv_apply]

lemma differentiableAt_upperToLowerTransition_zero : DifferentiableAt ℝ Fr.upperToLowerTransition 0 :=
  Fr.contDiffAt_upperToLowerTransition_zero.differentiableAt (by simp)

lemma fderiv_upperToLowerTransition_comp_lowerToUpperTransitionDeriv : (fderiv ℝ Fr.upperToLowerTransition 0).comp Fr.lowerToUpperTransitionDeriv =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) := by
  have hPinv : HasFDerivAt Fr.upperToLowerTransition (fderiv ℝ Fr.upperToLowerTransition 0) (Fr.lowerToUpperTransition 0) := by
    rw [lowerToUpperTransition_zero]; exact Fr.differentiableAt_upperToLowerTransition_zero.hasFDerivAt
  have hcomp := hPinv.comp 0 Fr.hasFDerivAt_lowerToUpperTransition
  have hid : HasFDerivAt (Fr.upperToLowerTransition ∘ Fr.lowerToUpperTransition)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) 0 :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).congr_of_eventuallyEq
      (Fr.eventually_upperToLowerTransition_lowerToUpperTransition.mono fun v hv => hv)
  exact hcomp.unique hid

lemma lowerToUpperTransitionDeriv_comp_fderiv_upperToLowerTransition : Fr.lowerToUpperTransitionDeriv.comp (fderiv ℝ Fr.upperToLowerTransition 0) =
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) := by
  have hP : HasFDerivAt Fr.lowerToUpperTransition Fr.lowerToUpperTransitionDeriv (Fr.upperToLowerTransition 0) := by rw [upperToLowerTransition_zero]; exact Fr.hasFDerivAt_lowerToUpperTransition
  have hcomp := hP.comp 0 Fr.differentiableAt_upperToLowerTransition_zero.hasFDerivAt
  have hid : HasFDerivAt (Fr.lowerToUpperTransition ∘ Fr.upperToLowerTransition)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) 0 :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).congr_of_eventuallyEq
      (Fr.eventually_lowerToUpperTransition_upperToLowerTransition.mono fun v hv => hv)
  exact hcomp.unique hid

def lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
    (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :=
  ContinuousLinearEquiv.equivOfInverse Fr.lowerToUpperTransitionDeriv (fderiv ℝ Fr.upperToLowerTransition 0)
    (fun v => by simpa using DFunLike.congr_fun Fr.fderiv_upperToLowerTransition_comp_lowerToUpperTransitionDeriv v)
    (fun v => by simpa using DFunLike.congr_fun Fr.lowerToUpperTransitionDeriv_comp_fderiv_upperToLowerTransition v)

@[simp] lemma coe_lowerToUpperTransitionDerivEquiv : (Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
    (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) = Fr.lowerToUpperTransitionDeriv := rfl

lemma lowerToUpperTransitionDerivEquiv_apply (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.lowerToUpperTransitionDerivEquiv v = Fr.mfderivUpperSliceCoordsAtAxis (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint (Fr.mfderivLowerChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 2 * Fr.sliceParameter, 0)) (Fr.sliceTangentInclusion v))) := rfl

def derivBlockUnstableToUnstable : EuclideanSpace ℝ (Fin lam) →L[ℝ] EuclideanSpace ℝ (Fin lam) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))).comp
    ((Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))))
def derivBlockStableToUnstable : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin lam) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))).comp
    ((Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))))
def derivBlockUnstableToStable : EuclideanSpace ℝ (Fin lam) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))).comp
    ((Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))))
def derivBlockStableToStable : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))).comp
    ((Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin lam)) (EuclideanSpace ℝ (Fin k))))

lemma derivBlockStableToStable_apply (z : EuclideanSpace ℝ (Fin k)) : Fr.derivBlockStableToStable z = (Fr.lowerToUpperTransitionDerivEquiv (0, z)).2 := rfl

lemma blockMap_derivBlocks : BlockOperator.blockMap Fr.derivBlockUnstableToUnstable Fr.derivBlockStableToUnstable Fr.derivBlockUnstableToStable Fr.derivBlockStableToStable =
    (Fr.lowerToUpperTransitionDerivEquiv : (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →L[ℝ]
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) :=
  BlockOperator.blockMap_blocks _

theorem surjective_derivBlockStableToStable : Function.Surjective Fr.derivBlockStableToStable := by
  intro z
  have hpo : S.cutoffFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint = Fr.upperLevelAxisPoint := Fr.levelProjection_lowerSliceAxisPoint
  set e : EuclideanSpace ℝ (Fin (n + 1)) :=
    Fr.mfderivUpperChartSymm (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, -Fr.sliceParameter, 0)) (tripleConcatEquiv Fr.index_succ_add_eq_finrank (0, 0, (2 : ℝ) • WithLp.ofLp z)) with he
  have htop : e ∈ ((Fr.lowerChart.expandingSubspace Fr.lowerSliceAxisPoint).map (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint).toLinearMap :
      Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ⊔ Fr.upperChart.contractingSubspace Fr.upperLevelAxisPoint := by
    have ht := Fr.expandingSubspace_map_transverse
    change ((Fr.lowerChart.expandingSubspace Fr.lowerSliceAxisPoint).map (S.mfderivFlow (S.crossingTime Fr.upperWorkingLevel Fr.lowerSliceAxisPoint) Fr.lowerSliceAxisPoint).toLinearMap :
      Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) ⊔ Fr.upperChart.contractingSubspace Fr.upperLevelAxisPoint = ⊤ at ht
    rw [ht]; exact Submodule.mem_top
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 htop
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨z', c', rfl⟩ := Fr.exists_eq_add_smul_of_mem_expandingSubspace ha'
  refine ⟨z', ?_⟩
  have key := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => (Fr.mfderivUpperSliceCoordsAtAxis x).2) hac
  rw [Fr.snd_mfderivUpperSliceCoordsAtAxis_mfderivUpperChartSymm] at key
  rw [← key, map_add, Prod.snd_add, Fr.snd_mfderivUpperSliceCoordsAtAxis_of_mem_contractingSubspace hc, add_zero, derivBlockStableToStable_apply, lowerToUpperTransitionDerivEquiv_apply,
    ContinuousLinearMap.coe_coe, map_add, map_smul, S.mfderivFlow_cutoffFieldInModel, hpo, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
    mfderivUpperSliceCoordsAtAxis_cutoffFieldInModel, Prod.snd_zero, smul_zero, add_zero]

def derivBlockStableToStableEquiv : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  BlockOperator.equivOfBijective Fr.derivBlockStableToStable (BlockOperator.bijective_of_surjective Fr.surjective_derivBlockStableToStable)

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
