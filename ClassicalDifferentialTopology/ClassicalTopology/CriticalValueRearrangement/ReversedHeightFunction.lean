import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NegatedHeightFunction
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IsolatedCriticalPair
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.NormalFormLocalFlow
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LevelSetSubmanifold
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

theorem RegularValuePreimage.IsRegularValue.const_sub {F : M → ℝ} {b : ℝ} (h : RegularValuePreimage.IsRegularValue n F b) (c : ℝ) :
    RegularValuePreimage.IsRegularValue n (fun x ↦ c - F x) (c - b) where
  contMDiff := contMDiff_const.sub h.contMDiff
  mfderiv_ne_zero x hx := by
    have hb : F x = b := by linarith
    rw [mfderiv_const_sub ((h.contMDiff x).mdifferentiableAt (by simp)) c]
    exact fun h0 ↦ h.mfderiv_ne_zero x hb (neg_eq_zero.1 h0)

omit [TopologicalSpace M] in
lemma preimage_const_sub_singleton (F : M → ℝ) (b c : ℝ) : (fun x ↦ c - F x) ⁻¹' {c - b} = F ⁻¹' {b} := by
  ext x; simp [sub_right_inj]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

lemma IsMIntegralCurve.comp_neg {γ : ℝ → M} {ξ : (x : M) → TangentSpace I x} (hγ : IsMIntegralCurve γ ξ) :
    IsMIntegralCurve (γ ∘ Neg.neg) (fun x ↦ -ξ x) := by
  have h := hγ.comp_mul (-1)
  have e1 : (γ ∘ fun t ↦ t * (-1 : ℝ)) = γ ∘ Neg.neg := by ext t; simp
  have e2 : ((-1 : ℝ) • ξ) = fun x ↦ -ξ x := by ext x; simp
  rwa [e1, e2] at h

end

section

lemma cyclicShiftPerm_val {d lam : ℕ} (h : lam ≤ d) (i : Fin d) :
    ((cyclicShiftPerm d lam h i : Fin d) : ℕ) = if (i : ℕ) + lam < d then (i : ℕ) + lam else (i : ℕ) + lam - d := by
  unfold cyclicShiftPerm
  simp only [Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma permuteCoordsCLE_stableCoordEmbedding {d lam : ℕ} (h : lam ≤ d) (u : EuclideanSpace ℝ (Fin lam)) :
    permuteCoordsCLE d lam h (stableCoordEmbedding lam (d - lam) (by omega) u) = unstableCoordEmbedding (d - lam) lam (by omega) u := by
  ext i
  rw [permuteCoordsCLE_apply]
  by_cases hi : (i : ℕ) < d - lam
  · rw [unstableCoordEmbedding_apply_of_lt _ _ _ u hi]
    have h1 : lam ≤ ((cyclicShiftPerm d lam h i : Fin d) : ℕ) := not_lt.1 fun h2 ↦ (cyclicShiftPerm_lt_iff h i).1 h2 hi
    rw [stableCoordEmbedding_apply_of_le _ _ _ u h1]
  · rw [unstableCoordEmbedding_apply_of_le _ _ _ u (not_lt.1 hi)]
    have h1 : ((cyclicShiftPerm d lam h i : Fin d) : ℕ) < lam := (cyclicShiftPerm_lt_iff h i).2 hi
    rw [stableCoordEmbedding_apply_of_lt _ _ _ u h1]
    have e : (⟨((cyclicShiftPerm d lam h i : Fin d) : ℕ), h1⟩ : Fin lam) = ⟨(i : ℕ) - (d - lam), by omega⟩ :=
      Fin.ext (by simp only [cyclicShiftPerm_val]; split_ifs <;> omega)
    rw [e]

lemma permuteCoordsCLE_unstableCoordEmbedding {d lam : ℕ} (h : lam ≤ d) (u : EuclideanSpace ℝ (Fin (d - lam))) :
    permuteCoordsCLE d lam h (unstableCoordEmbedding lam (d - lam) (by omega) u) = stableCoordEmbedding (d - lam) lam (by omega) u := by
  ext i
  rw [permuteCoordsCLE_apply]
  by_cases hi : (i : ℕ) < d - lam
  · rw [stableCoordEmbedding_apply_of_lt _ _ _ u hi]
    have h1 : lam ≤ ((cyclicShiftPerm d lam h i : Fin d) : ℕ) := not_lt.1 fun h2 ↦ (cyclicShiftPerm_lt_iff h i).1 h2 hi
    rw [unstableCoordEmbedding_apply_of_le _ _ _ u h1]
    have e : (⟨((cyclicShiftPerm d lam h i : Fin d) : ℕ) - lam, by omega⟩ : Fin (d - lam)) = ⟨(i : ℕ), hi⟩ :=
      Fin.ext (by simp only [cyclicShiftPerm_val]; split_ifs <;> omega)
    rw [e]
  · rw [stableCoordEmbedding_apply_of_le _ _ _ u (not_lt.1 hi)]
    have h1 : ((cyclicShiftPerm d lam h i : Fin d) : ℕ) < lam := (cyclicShiftPerm_lt_iff h i).2 hi
    rw [unstableCoordEmbedding_apply_of_lt _ _ _ u h1]

lemma norm_permuteCoordsCLE {d lam : ℕ} (h : lam ≤ d) (y : Fin d → ℝ) : ‖permuteCoordsCLE d lam h y‖ = ‖y‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i ↦ ?_
    rw [permuteCoordsCLE_apply]; exact norm_le_pi_norm y _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    have : y i = permuteCoordsCLE d lam h y ((cyclicShiftPerm d lam h).symm i) := by rw [permuteCoordsCLE_apply, Equiv.apply_symm_apply]
    rw [this]; exact norm_le_pi_norm _ _

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace GradientSlabData

variable (S : GradientSlabData I M)

def constSub (c : ℝ) (hM : HasNondegenerateCriticalPoints I S.heightFunction) : GradientSlabData I M where
  heightFunction x := c - S.heightFunction x
  vectorField x := -S.vectorField x
  lower := c - S.upper
  upper := c - S.lower
  margin := S.margin
  contMDiff_heightFunction := contMDiff_const.sub S.contMDiff_heightFunction
  contMDiff_vectorField := by
    have h := (contMDiff_const (c := (-1 : ℝ))).smul_section S.contMDiff_vectorField
    exact h.congr fun x ↦ by
      change (⟨x, -S.vectorField x⟩ : TangentBundle I M) = ⟨x, (-1 : ℝ) • S.vectorField x⟩
      rw [neg_one_smul]
  isGradientLike := S.isGradientLike.const_sub (S.contMDiff_heightFunction.of_le (by norm_cast)) hM c
  margin_pos := S.margin_pos
  lower_add_two_mul_margin_lt_upper_sub := by linarith [S.lower_add_two_mul_margin_lt_upper_sub]
  isCompact_preimage_Icc := by
    have : (fun x ↦ c - S.heightFunction x) ⁻¹' Icc (c - S.upper) (c - S.lower) = S.heightFunction ⁻¹' Icc S.lower S.upper := by
      ext x; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this]; exact S.isCompact_preimage_Icc

variable {S} (c : ℝ) (hM : HasNondegenerateCriticalPoints I S.heightFunction)

@[simp] lemma constSub_heightFunction (x : M) : (S.constSub c hM).heightFunction x = c - S.heightFunction x := rfl
@[simp] lemma constSub_vectorField (x : M) : (S.constSub c hM).vectorField x = -S.vectorField x := rfl
@[simp] lemma constSub_lower : (S.constSub c hM).lower = c - S.upper := rfl
@[simp] lemma constSub_upper : (S.constSub c hM).upper = c - S.lower := rfl
@[simp] lemma constSub_margin : (S.constSub c hM).margin = S.margin := rfl

lemma constSub_cutoff (t : ℝ) : (S.constSub c hM).cutoff (c - t) = S.cutoff t := by
  simp only [GradientSlabData.cutoff, constSub_lower, constSub_upper, constSub_margin]
  rw [mul_comm]
  congr 2 <;> ring

lemma constSub_cutoffField (x : M) : (S.constSub c hM).cutoffField x = -S.cutoffField x := by
  rw [GradientSlabData.cutoffField_apply, GradientSlabData.cutoffField_apply, constSub_heightFunction, constSub_cutoff, constSub_vectorField, smul_neg]

theorem constSub_flow [T2Space M] (t : ℝ) (x : M) : (S.constSub c hM).cutoffFlow t x = S.cutoffFlow (-t) x := by
  have hγ : IsMIntegralCurve (fun s ↦ S.cutoffFlow (-s) x) (S.constSub c hM).cutoffField := by
    have h := IsMIntegralCurve.comp_neg (S.isMIntegralCurve_cutoffFlow x)
    have e : (fun y ↦ -S.cutoffField y) = (S.constSub c hM).cutoffField := funext fun y ↦ (constSub_cutoffField c hM y).symm
    rw [e] at h
    exact h
  have h := ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.eq_flow_of_isMIntegralCurve (hc := (S.constSub c hM).exists_isMIntegralCurve_cutoffField) (S.constSub c hM).contMDiff_cutoffField_one hγ t
  simp only [neg_zero, GradientSlabData.cutoffFlow_zero] at h
  exact h.symm

section

variable [T2Space M] {b : ℝ}

lemma constSub_orbitsMeetingLevel (b : ℝ) : (S.constSub c hM).orbitsMeetingLevel (c - b) = S.orbitsMeetingLevel b := by
  ext x
  simp only [GradientSlabData.mem_orbitsMeetingLevel, constSub_heightFunction, constSub_flow, sub_right_inj]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by rwa [neg_neg]⟩⟩

omit [T2Space M] in
lemma isCriticalPoint_constSub_iff (x : M) : IsCriticalPoint I (S.constSub c hM).heightFunction x ↔ IsCriticalPoint I S.heightFunction x :=
  isCriticalPoint_const_sub_iff (S.mdifferentiable_heightFunction x) c

omit [T2Space M] in
lemma RegularInteriorLevel.constSub (hb : S.RegularInteriorLevel b) : (S.constSub c hM).RegularInteriorLevel (c - b) where
  level_mem_Ioo := by
    have h := hb.level_mem_Ioo
    simp only [mem_Ioo, constSub_lower, constSub_upper, constSub_margin] at h ⊢
    constructor <;> linarith [h.1, h.2]
  not_isCriticalPoint z hz := by
    rw [isCriticalPoint_constSub_iff]
    exact hb.not_isCriticalPoint z (by simp only [constSub_heightFunction] at hz; linarith)

lemma constSub_crossingTime (hb : S.RegularInteriorLevel b) {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : (S.constSub c hM).crossingTime (c - b) x = -S.crossingTime b x :=
  (hb.constSub c hM).crossingTime_eq_of_heightFunction_flow_eq (by rw [constSub_heightFunction, constSub_flow, neg_neg, GradientSlabData.heightFunction_flow_crossingTime hx])

theorem constSub_levelProjection (hb : S.RegularInteriorLevel b) {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : (S.constSub c hM).levelProjection (c - b) x = S.levelProjection b x := by
  rw [GradientSlabData.levelProjection, constSub_crossingTime c hM hb hx, constSub_flow, neg_neg, GradientSlabData.levelProjection]

theorem CriticalPointBelowLevel.constSub {p : M} (C : S.CriticalPointBelowLevel p b) : (S.constSub c hM).CriticalPointAboveLevel p (c - b) where
  isCriticalPoint := (isCriticalPoint_constSub_iff c hM p).2 C.isCriticalPoint
  value_mem_Ioo := by
    have h := C.value_mem_Ioo
    simp only [mem_Ioo, constSub_heightFunction, constSub_lower, constSub_upper, constSub_margin] at h ⊢
    constructor <;> linarith [h.1, h.2]
  level_lt_value := by simp only [constSub_heightFunction]; linarith [C.value_lt_level]
  lower_add_margin_lt_level := by simp only [constSub_lower, constSub_margin]; linarith [C.level_lt_upper_sub_margin]
  not_isCriticalPoint_of_eq_level z hz := by
    rw [isCriticalPoint_constSub_iff]
    exact C.not_isCriticalPoint_of_eq_level z (by simp only [constSub_heightFunction] at hz; linarith)
  mem_orbitsMeetingLevel_of_tendsto_atTop z hz hzp := by
    rw [constSub_orbitsMeetingLevel]
    refine C.mem_orbitsMeetingLevel_of_backward_limit z ?_ hzp
    have : (fun t ↦ S.cutoffFlow t z) = (fun t ↦ (S.constSub c hM).cutoffFlow t z) ∘ Neg.neg := by ext t; simp [constSub_flow]
    rw [this]
    exact hz.comp tendsto_neg_atBot_atTop

theorem CriticalPointAboveLevel.constSub {q : M} (A : S.CriticalPointAboveLevel q b) : (S.constSub c hM).CriticalPointBelowLevel q (c - b) where
  isCriticalPoint := (isCriticalPoint_constSub_iff c hM q).2 A.isCriticalPoint
  value_mem_Ioo := by
    have h := A.value_mem_Ioo
    simp only [mem_Ioo, constSub_heightFunction, constSub_lower, constSub_upper, constSub_margin] at h ⊢
    constructor <;> linarith [h.1, h.2]
  value_lt_level := by simp only [constSub_heightFunction]; linarith [A.level_lt_value]
  level_lt_upper_sub_margin := by simp only [constSub_upper, constSub_margin]; linarith [A.lower_add_margin_lt_level]
  not_isCriticalPoint_of_eq_level z hz := by
    rw [isCriticalPoint_constSub_iff]
    exact A.not_isCriticalPoint_of_eq_level z (by simp only [constSub_heightFunction] at hz; linarith)
  mem_orbitsMeetingLevel_of_backward_limit z hz hzq := by
    rw [constSub_orbitsMeetingLevel]
    refine A.mem_orbitsMeetingLevel_of_tendsto_atTop z ?_ hzq
    have : (fun t ↦ S.cutoffFlow t z) = (fun t ↦ (S.constSub c hM).cutoffFlow t z) ∘ Neg.neg := by ext t; simp [constSub_flow]
    rw [this]
    exact hz.comp tendsto_neg_atTop_atBot

end

end GradientSlabData

namespace GradientSlabData.AdaptedChart

variable {S : GradientSlabData I M} {p : M} {lam : ℕ} (Ψ : S.AdaptedChart p lam) (c : ℝ) (hM : HasNondegenerateCriticalPoints I S.heightFunction)

def constSub (h : lam ≤ Module.finrank ℝ E) : (S.constSub c hM).AdaptedChart p (Module.finrank ℝ E - lam) where
  toQuadraticFormChart := Ψ.toQuadraticFormChart.constSub c h
  mfderiv_vectorField_eq x hx := by
    rw [QuadraticFormChart.constSub_chart_source] at hx
    exact Ψ.toQuadraticFormChart.mfderiv_constSub_chart_neg c h hx (Ψ.mfderiv_vectorField_eq x hx)
  source_subset_preimage_Icc x hx := by
    rw [QuadraticFormChart.constSub_chart_source] at hx
    have h' := Ψ.source_subset_preimage_Icc hx
    simp only [mem_preimage, mem_Icc, GradientSlabData.constSub_heightFunction, GradientSlabData.constSub_lower, GradientSlabData.constSub_upper, GradientSlabData.constSub_margin] at h' ⊢
    constructor <;> linarith [h'.1, h'.2]

@[simp] lemma constSub_chart_source (h : lam ≤ Module.finrank ℝ E) : (Ψ.constSub c hM h).chart.source = Ψ.chart.source :=
  QuadraticFormChart.constSub_chart_source _ c h

lemma constSub_chart_apply (h : lam ≤ Module.finrank ℝ E) (x : M) : (Ψ.constSub c hM h).chart x = permuteCoordsCLE _ lam h (Ψ.chart x) := rfl

lemma constSub_chart_target (h : lam ≤ Module.finrank ℝ E) :
    (Ψ.constSub c hM h).chart.target = (permuteCoordsCLE _ lam h).symm ⁻¹' Ψ.chart.target := by
  change (Ψ.toQuadraticFormChart.constSub c h).chart.target = _
  rw [QuadraticFormChart.constSub]; exact OpenPartialHomeomorph.transHomeomorph_target _ _

variable {Ψ} in
lemma closedBall_subset_constSub_chart_target (h : lam ≤ Module.finrank ℝ E) {R : ℝ} (hR : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ Ψ.chart.target) :
    closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) R ⊆ (Ψ.constSub c hM h).chart.target := by
  intro y hy
  rw [constSub_chart_target, mem_preimage]
  apply hR
  rw [mem_closedBall_zero_iff] at hy ⊢
  have := norm_permuteCoordsCLE h ((permuteCoordsCLE _ lam h).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  rw [← this]; exact hy

variable {Ψ} in
theorem StableSphereRadii.constSub [T2Space M] (h : lam ≤ Module.finrank ℝ E) {b R ε : ℝ} (hR : Ψ.StableSphereRadii b R ε) :
    (Ψ.constSub c hM h).UnstableSphereRadii (c - b) R ε where
  radius_pos := hR.radius_pos
  radius_lt_chartRadius := hR.radius_lt_chartRadius
  closedBall_subset_target := closedBall_subset_constSub_chart_target c hM h hR.closedBall_subset_target
  value_add_sq_lt_level := by simp only [GradientSlabData.constSub_heightFunction]; linarith [hR.level_lt_value_sub_sq]
  regularInteriorLevel_value_add_sq := by
    have := hR.regularInteriorLevel_value_sub_sq.constSub c hM
    simp only [GradientSlabData.constSub_heightFunction]
    convert this using 1; ring

variable {Ψ} in
theorem UnstableSphereRadii.constSub [T2Space M] (h : lam ≤ Module.finrank ℝ E) {b R ε : ℝ} (hR : Ψ.UnstableSphereRadii b R ε) :
    (Ψ.constSub c hM h).StableSphereRadii (c - b) R ε where
  radius_pos := hR.radius_pos
  radius_lt_chartRadius := hR.radius_lt_chartRadius
  closedBall_subset_target := closedBall_subset_constSub_chart_target c hM h hR.closedBall_subset_target
  level_lt_value_sub_sq := by simp only [GradientSlabData.constSub_heightFunction]; linarith [hR.value_add_sq_lt_level]
  regularInteriorLevel_value_sub_sq := by
    have := hR.regularInteriorLevel_value_add_sq.constSub c hM
    simp only [GradientSlabData.constSub_heightFunction]
    convert this using 1; ring

theorem constSub_unstableChartMap (h : lam ≤ Module.finrank ℝ E) {k : ℕ} (hk : lam + k = Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin lam)) :
    (Ψ.constSub c hM h).unstableChartMap (k := lam) (by omega) ε u = Ψ.stableChartMap hk ε u := by
  obtain rfl : k = Module.finrank ℝ E - lam := by omega
  rw [GradientSlabData.AdaptedChart.unstableChartMap, GradientSlabData.AdaptedChart.stableChartMap, scaledUnstableEmbedding_apply, scaledStableEmbedding_apply]
  change (Ψ.toQuadraticFormChart.constSub c h).chart.symm _ = _
  rw [QuadraticFormChart.constSub, OpenPartialHomeomorph.transHomeomorph_symm_apply]
  change Ψ.chart.symm ((permuteCoordsCLE _ lam h).symm (unstableCoordEmbedding _ _ _ (ε • u))) = Ψ.chart.symm (stableCoordEmbedding _ _ _ (ε • u))
  congr 1
  rw [ContinuousLinearEquiv.symm_apply_eq, permuteCoordsCLE_stableCoordEmbedding]

theorem constSub_stableChartMap (h : lam ≤ Module.finrank ℝ E) (ε : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - lam))) :
    (Ψ.constSub c hM h).stableChartMap (k := lam) (by omega) ε u = Ψ.unstableChartMap (k := Module.finrank ℝ E - lam) (by omega) ε u := by
  rw [GradientSlabData.AdaptedChart.unstableChartMap, GradientSlabData.AdaptedChart.stableChartMap, scaledUnstableEmbedding_apply, scaledStableEmbedding_apply]
  change (Ψ.toQuadraticFormChart.constSub c h).chart.symm _ = _
  rw [QuadraticFormChart.constSub, OpenPartialHomeomorph.transHomeomorph_symm_apply]
  change Ψ.chart.symm ((permuteCoordsCLE _ lam h).symm (stableCoordEmbedding _ _ _ (ε • u))) = Ψ.chart.symm (unstableCoordEmbedding _ _ _ (ε • u))
  congr 1
  rw [ContinuousLinearEquiv.symm_apply_eq, permuteCoordsCLE_unstableCoordEmbedding]

theorem constSub_unstableSphereToLevel [T2Space M] (h : lam ≤ Module.finrank ℝ E) {k : ℕ} (hk : lam + k = Module.finrank ℝ E) {b : ℝ} (A : S.CriticalPointAboveLevel p b)
    {R ε : ℝ} (hR : Ψ.StableSphereRadii b R ε) (u : sphere (0 : EuclideanSpace ℝ (Fin lam)) 1) :
    (Ψ.constSub c hM h).unstableSphereToLevel (c - b) (k := lam) (by omega) ε u = Ψ.stableSphereToLevel b hk ε u := by
  rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.AdaptedChart.stableSphereToLevel, constSub_unstableChartMap Ψ c hM h hk]
  exact GradientSlabData.constSub_levelProjection c hM A.regularInteriorLevel (A.stableChartMap_mem_orbitsMeetingLevel hk hR u)

theorem constSub_stableSphereToLevel [T2Space M] (h : lam ≤ Module.finrank ℝ E) {b : ℝ} (C : S.CriticalPointBelowLevel p b)
    {R ε : ℝ} (hR : Ψ.UnstableSphereRadii b R ε) (u : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - lam))) 1) :
    (Ψ.constSub c hM h).stableSphereToLevel (c - b) (k := lam) (by omega) ε u = Ψ.unstableSphereToLevel b (k := Module.finrank ℝ E - lam) (by omega) ε u := by
  rw [GradientSlabData.AdaptedChart.unstableSphereToLevel, GradientSlabData.AdaptedChart.stableSphereToLevel, constSub_stableChartMap]
  exact GradientSlabData.constSub_levelProjection c hM C.regularInteriorLevel (C.unstableChartMap_mem_orbitsMeetingLevel (by omega) hR u)

end GradientSlabData.AdaptedChart

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

end
