import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.DescendingCell
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.SublevelSetDeformation

open scoped Topology ContDiff Manifold
open Set Filter Metric Function Module
open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

namespace CriticalPassageData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {p : M} {ε : ℝ} (D : CriticalPassageData I f p ε)

lemma antitone_bump : Antitone D.bump :=
  (antitone_and_monotone_of_deriv D.bump (fun r => (D.hasDerivAt_bump r).differentiableAt) fun r => by
    rw [(D.hasDerivAt_bump r).deriv]; exact ⟨D.neg_one_lt_bumpDeriv r, D.bumpDeriv_nonpos r⟩).1

lemma monotone_add_bump : Monotone fun r => r + D.bump r :=
  (antitone_and_monotone_of_deriv D.bump (fun r => (D.hasDerivAt_bump r).differentiableAt) fun r => by
    rw [(D.hasDerivAt_bump r).deriv]; exact ⟨D.neg_one_lt_bumpDeriv r, D.bumpDeriv_nonpos r⟩).2

lemma mem_sublevelSet_iff_chart_mem {x : M} (hx : x ∈ D.chart.source) :
    x ∈ sublevelSet f (f p - ε) ↔ D.chart x ∈ quadraticFormSublevelSet D.index ε :=
  D.mem_sublevelSet_iff_of_mem_source hx

lemma mem_sublevelSet_modifiedFunction_iff_chart_mem {x : M} (hx : x ∈ D.chart.source) :
    x ∈ sublevelSet D.modifiedFunction (f p - ε) ↔ D.chart x ∈ modifiedSublevelSet D.index ε D.bump :=
  D.mem_sublevelSet_modifiedFunction_iff_of_mem_source hx

lemma union_descendingCell_subset_sublevelSet_modifiedFunction : sublevelSet f (f p - ε) ∪ D.descendingCellSet ⊆ sublevelSet D.modifiedFunction (f p - ε) := by
  rintro x (hx | hx)
  · exact D.sublevelSet_subset_sublevelSet_modifiedFunction _ hx
  · obtain ⟨hxs, hy⟩ := D.mem_descendingCell_iff.1 hx
    exact (D.mem_sublevelSet_modifiedFunction_iff_chart_mem hxs).2
      (descendingCell_subset_modifiedSublevelSet D.index ε D.bump D.lt_bump_zero.le D.monotone_add_bump hy)

def handleDeformationMap (t : ℝ) (x : M) : M :=
  haveI := Classical.dec (x ∈ D.ellipsoid)
  if x ∈ D.ellipsoid then D.chart.symm (handleDeformation D.index ε t (D.chart x)) else x

lemma handleDeformationMap_of_mem {t : ℝ} {x : M} (hx : x ∈ D.ellipsoid) :
    D.handleDeformationMap t x = D.chart.symm (handleDeformation D.index ε t (D.chart x)) := by
  unfold handleDeformationMap; exact if_pos hx

lemma handleDeformationMap_of_not_mem {t : ℝ} {x : M} (hx : x ∉ D.ellipsoid) : D.handleDeformationMap t x = x := by
  unfold handleDeformationMap; exact if_neg hx

lemma ellipsoidForm_handleDeformation_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : Fin (finrank ℝ E) → ℝ) :
    D.chartEllipsoidForm (handleDeformation D.index ε t y) ≤ D.chartEllipsoidForm y := by
  have hm := one_sub_add_mul_retractionScale_mem_Icc D.index ε ht y
  simp only [chartEllipsoidForm, ellipsoidForm, sumSqBelow_handleDeformation, sumSqFrom_handleDeformation]
  have h1 : ((1 - t) + t * retractionScale D.index ε y) ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  nlinarith [sumSqFrom_nonneg D.index y]

lemma handleDeformation_mem_target {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ D.ellipsoid) :
    handleDeformation D.index ε t (D.chart x) ∈ D.chart.target :=
  D.setOf_ellipsoidForm_le_subset_target <|
    (D.ellipsoidForm_handleDeformation_le ht _).trans (D.mem_ellipsoid_iff.1 hx).2

lemma handleDeformationMap_mem_source {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ D.ellipsoid) :
    D.handleDeformationMap t x ∈ D.chart.source := by
  rw [D.handleDeformationMap_of_mem hx]; exact D.chart.map_target (D.handleDeformation_mem_target ht hx)

lemma chart_handleDeformationMap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ D.ellipsoid) :
    D.chart (D.handleDeformationMap t x) = handleDeformation D.index ε t (D.chart x) := by
  rw [D.handleDeformationMap_of_mem hx, D.chart.right_inv (D.handleDeformation_mem_target ht hx)]

lemma handleDeformationMap_eq_self_of_ellipsoidForm_eq {t : ℝ} {x : M} (hW : x ∈ sublevelSet D.modifiedFunction (f p - ε))
    (hxs : x ∈ D.chart.source) (hQ : D.chartEllipsoidForm (D.chart x) = 2 * ε) : D.handleDeformationMap t x = x := by
  have hx : x ∈ D.ellipsoid := D.mem_ellipsoid_iff.2 ⟨hxs, hQ.le⟩
  have hA : x ∈ sublevelSet f (f p - ε) := by
    rw [mem_sublevelSet] at hW ⊢
    rwa [modifiedFunction, D.correction_of_mem_source hxs, hQ, D.bump_eq_zero_of_le _ le_rfl, sub_zero] at hW
  rw [D.handleDeformationMap_of_mem hx, handleDeformation_eq_self D.index ε t
    (Or.inl ((D.mem_sublevelSet_iff_chart_mem hxs).1 hA)), D.chart.left_inv hxs]

lemma handleDeformationMap_mem_sublevelSet_modifiedFunction {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : M}
    (hW : x ∈ sublevelSet D.modifiedFunction (f p - ε)) : D.handleDeformationMap t x ∈ sublevelSet D.modifiedFunction (f p - ε) := by
  by_cases hx : x ∈ D.ellipsoid
  · have hxs := D.ellipsoid_subset_source hx
    refine (D.mem_sublevelSet_modifiedFunction_iff_chart_mem (D.handleDeformationMap_mem_source ht hx)).2 ?_
    rw [D.chart_handleDeformationMap ht hx]
    exact handleDeformation_mem_modifiedSublevelSet D.index ε D.bump D.antitone_bump ht
      ((D.mem_sublevelSet_modifiedFunction_iff_chart_mem hxs).1 hW)
  · rwa [D.handleDeformationMap_of_not_mem (t := t) hx]

lemma handleDeformationMap_zero (x : M) : D.handleDeformationMap 0 x = x := by
  by_cases hx : x ∈ D.ellipsoid
  · rw [D.handleDeformationMap_of_mem hx, handleDeformation_zero, D.chart.left_inv (D.ellipsoid_subset_source hx)]
  · exact D.handleDeformationMap_of_not_mem hx

lemma handleDeformationMap_one_mem {x : M} (hW : x ∈ sublevelSet D.modifiedFunction (f p - ε)) :
    D.handleDeformationMap 1 x ∈ sublevelSet f (f p - ε) ∪ D.descendingCellSet := by
  by_cases hx : x ∈ D.ellipsoid
  · have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hs := D.handleDeformationMap_mem_source h1 hx
    rcases handleDeformation_one_mem_sublevelSet_union_descendingCell D.index ε (D.chart x) with h | h
    · exact Or.inl ((D.mem_sublevelSet_iff_chart_mem hs).2 (by rwa [D.chart_handleDeformationMap h1 hx]))
    · exact Or.inr (D.mem_descendingCell_iff.2 ⟨hs, by rwa [D.chart_handleDeformationMap h1 hx]⟩)
  · rw [D.handleDeformationMap_of_not_mem (t := 1) hx]
    left
    rw [mem_sublevelSet] at hW ⊢
    rwa [D.modifiedFunction_eq_of_not_mem_ellipsoid hx] at hW

lemma handleDeformationMap_eq_self (t : ℝ) {x : M} (hx : x ∈ sublevelSet f (f p - ε) ∪ D.descendingCellSet) :
    D.handleDeformationMap t x = x := by
  by_cases hxe : x ∈ D.ellipsoid
  · have hxs := D.ellipsoid_subset_source hxe
    have hy : D.chart x ∈ quadraticFormSublevelSet D.index ε ∪ descendingCell D.index ε := by
      rcases hx with hx | hx
      · exact Or.inl ((D.mem_sublevelSet_iff_chart_mem hxs).1 hx)
      · exact Or.inr (D.mem_descendingCell_iff.1 hx).2
    rw [D.handleDeformationMap_of_mem hxe, handleDeformation_eq_self D.index ε t hy, D.chart.left_inv hxs]
  · exact D.handleDeformationMap_of_not_mem hxe

theorem continuousOn_handleDeformationMap [T2Space M] :
    ContinuousOn (fun q : ℝ × M => D.handleDeformationMap q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ sublevelSet D.modifiedFunction (f p - ε)) := by
  classical
  have hpw : (fun q : ℝ × M => D.handleDeformationMap q.1 q.2) =
      (Prod.snd ⁻¹' D.ellipsoid).piecewise
        (fun q : ℝ × M => D.chart.symm (handleDeformation D.index ε q.1 (D.chart q.2))) Prod.snd := by
    funext q
    by_cases hq : q.2 ∈ D.ellipsoid
    · rw [piecewise_eq_of_mem _ _ _ (show q ∈ Prod.snd ⁻¹' D.ellipsoid from hq)]
      exact D.handleDeformationMap_of_mem hq
    · rw [piecewise_eq_of_notMem _ _ _ (show q ∉ Prod.snd ⁻¹' D.ellipsoid from hq)]
      exact D.handleDeformationMap_of_not_mem hq
  rw [hpw]
  have hU : IsOpen {x ∈ D.chart.source | D.chartEllipsoidForm (D.chart x) < 2 * ε} :=
    D.chart.continuousOn.isOpen_inter_preimage D.chart.open_source
      (isOpen_lt (continuous_ellipsoidForm D.index) continuous_const)
  have hcl : IsClosed (Prod.snd ⁻¹' D.ellipsoid : Set (ℝ × M)) :=
    D.isClosed_ellipsoid.preimage continuous_snd
  refine ContinuousOn.piecewise ?_ ?_ ?_
  · rintro ⟨t, x⟩ ⟨⟨-, hW⟩, hfr⟩
    have hxe : x ∈ D.ellipsoid := hcl.frontier_subset hfr
    have hxs := D.ellipsoid_subset_source hxe
    have hQ : D.chartEllipsoidForm (D.chart x) = 2 * ε := by
      refine le_antisymm (D.mem_ellipsoid_iff.1 hxe).2 (not_lt.1 fun hlt => ?_)
      have hint : (t, x) ∈ interior (Prod.snd ⁻¹' D.ellipsoid : Set (ℝ × M)) :=
        mem_interior.2 ⟨Prod.snd ⁻¹' {x ∈ D.chart.source | D.chartEllipsoidForm (D.chart x) < 2 * ε},
          fun q hq => D.mem_ellipsoid_iff.2 ⟨hq.1, le_of_lt hq.2⟩, hU.preimage continuous_snd,
          show x ∈ {x ∈ D.chart.source | D.chartEllipsoidForm (D.chart x) < 2 * ε} from ⟨hxs, hlt⟩⟩
      exact hfr.2 hint
    have := D.handleDeformationMap_eq_self_of_ellipsoidForm_eq (t := t) hW hxs hQ
    rwa [D.handleDeformationMap_of_mem hxe] at this
  · rw [hcl.closure_eq]
    refine D.chart.continuousOn_symm.comp
      ((continuous_handleDeformation D.index ε).comp_continuousOn
        (continuousOn_fst.prodMk (D.chart.continuousOn.comp continuousOn_snd ?_))) ?_
    · rintro ⟨t, x⟩ ⟨-, hx⟩; exact D.ellipsoid_subset_source hx
    · rintro ⟨t, x⟩ ⟨⟨ht, -⟩, hx⟩; exact D.handleDeformation_mem_target ht hx
  · exact continuousOn_snd

section

variable [T2Space M]

def cellUnionInclusion : C(↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet), ↥(sublevelSet D.modifiedFunction (f p - ε))) where
  toFun x := ⟨x, D.union_descendingCell_subset_sublevelSet_modifiedFunction x.2⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def cellUnionRetraction : C(↥(sublevelSet D.modifiedFunction (f p - ε)), ↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet)) where
  toFun x := ⟨D.handleDeformationMap 1 x, D.handleDeformationMap_one_mem x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact D.continuousOn_handleDeformationMap.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x => ⟨h1, x.2⟩

lemma cellUnionRetraction_cellUnionInclusion (x : ↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet)) :
    D.cellUnionRetraction (D.cellUnionInclusion x) = x :=
  Subtype.ext (D.handleDeformationMap_eq_self 1 x.2)

def cellUnionDeformationHomotopy : ContinuousMap.Homotopy (ContinuousMap.id ↥(sublevelSet D.modifiedFunction (f p - ε)))
    (D.cellUnionInclusion.comp D.cellUnionRetraction) where
  toFun q := ⟨D.handleDeformationMap q.1 q.2, D.handleDeformationMap_mem_sublevelSet_modifiedFunction ⟨q.1.2.1, q.1.2.2⟩ q.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact D.continuousOn_handleDeformationMap.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      fun q => ⟨⟨q.1.2.1, q.1.2.2⟩, q.2.2⟩
  map_zero_left x := Subtype.ext (D.handleDeformationMap_zero x)
  map_one_left x := rfl

lemma cellUnionDeformationHomotopy_apply_of_mem (t : unitInterval) (x : ↥(sublevelSet D.modifiedFunction (f p - ε)))
    (hx : (x : M) ∈ sublevelSet f (f p - ε) ∪ D.descendingCellSet) : (D.cellUnionDeformationHomotopy (t, x) : M) = x :=
  D.handleDeformationMap_eq_self t hx

def cellUnionHomotopyEquiv :
    ContinuousMap.HomotopyEquiv ↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet) ↥(sublevelSet D.modifiedFunction (f p - ε)) where
  toFun := D.cellUnionInclusion
  invFun := D.cellUnionRetraction
  left_inv := by
    have : D.cellUnionRetraction.comp D.cellUnionInclusion = ContinuousMap.id _ := by
      ext x; exact congrArg Subtype.val (D.cellUnionRetraction_cellUnionInclusion x)
    rw [this]
  right_inv := ⟨D.cellUnionDeformationHomotopy.symm⟩

@[simp] lemma cellUnionHomotopyEquiv_apply_coe (x : ↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet)) :
    (D.cellUnionHomotopyEquiv.toFun x : M) = x := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M]
  (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (honly : ∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p)
include hf honly

lemma nonempty_transverseFlow_modifiedFunction : Nonempty (RegularIntervalFlowData I D.modifiedFunction (f p - ε) (f p + ε)) :=
  RegularIntervalFlowData.nonempty_of_not_isCriticalPoint (D.contMDiff_modifiedFunction hf) fun _ hx => D.not_isCriticalPoint_modifiedFunction honly hx

theorem exists_homotopyEquiv_sublevelSet_modifiedFunction :
    ∃ G : ContinuousMap.HomotopyEquiv ↥(sublevelSet D.modifiedFunction (f p - ε)) ↥(sublevelSet f (f p + ε)),
      ∀ x, (G.toFun x : M) = x := by
  obtain ⟨Φ⟩ := D.nonempty_transverseFlow_modifiedFunction hf honly
  have hab : f p - ε ≤ f p + ε := by linarith [D.size_pos]
  refine ⟨(Φ.sublevelSetHomotopyEquiv (D.contMDiff_modifiedFunction hf) hab).trans
    (Homeomorph.setCongr D.sublevelSet_modifiedFunction_add_eq).toHomotopyEquiv, fun x => rfl⟩

theorem exists_homotopyEquiv_cellUnion :
    ∃ G : ContinuousMap.HomotopyEquiv ↥(sublevelSet f (f p - ε) ∪ D.descendingCellSet) ↥(sublevelSet f (f p + ε)),
      ∀ x, (G.toFun x : M) = x := by
  obtain ⟨G, hG⟩ := D.exists_homotopyEquiv_sublevelSet_modifiedFunction hf honly
  exact ⟨D.cellUnionHomotopyEquiv.trans G, fun x => hG _⟩

end

end CriticalPassageData

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ} {p : M}

theorem exists_cell_attachment (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hp : IsCriticalPoint I f p)
    (hH : IsNondegenerate (secondDeriv I f p)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p) →
      ∃ e : Set M, IsClosed e ∧
        (∃ χ : ↥e ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1,
          ∀ x : ↥e, (x : M) ∈ sublevelSet f (f p - ε) ↔
            ((χ x : closedBall (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1) :
              EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) ∈
              sphere (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1) ∧
        ∃ G : ContinuousMap.HomotopyEquiv ↥(sublevelSet f (f p - ε) ∪ e) ↥(sublevelSet f (f p + ε)),
          ∀ x, (G.toFun x : M) = x := by
  obtain ⟨ε₀, hε₀, hD⟩ := CriticalPassageData.exists_pos_forall_nonempty hf hp hH
  refine ⟨ε₀, hε₀, fun ε hε hle honly => ?_⟩
  obtain ⟨D⟩ := hD ε hε hle
  rw [← D.index_eq]
  exact ⟨D.descendingCellSet, D.isClosed_descendingCell, ⟨D.descendingCellHomeomorphClosedBall, D.mem_sublevelSet_iff_norm_eq_one⟩,
    D.exists_homotopyEquiv_cellUnion hf honly⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
