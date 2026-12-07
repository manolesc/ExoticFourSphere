import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SliceTransitionDeriv
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.LinearizingIsotopy
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.AlteredFieldOrbits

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

def derivCompUpperToLower (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k) := Fr.lowerToUpperTransitionDerivEquiv (Fr.upperToLowerTransition v)

lemma derivCompUpperToLower_apply (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.derivCompUpperToLower v = Fr.lowerToUpperTransitionDerivEquiv (Fr.upperToLowerTransition v) := rfl

@[simp] lemma derivCompUpperToLower_zero : Fr.derivCompUpperToLower 0 = 0 := by rw [derivCompUpperToLower_apply, upperToLowerTransition_zero, map_zero]

lemma eventually_derivCompUpperToLower_lowerToUpperTransition : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)),
    Fr.derivCompUpperToLower (Fr.lowerToUpperTransition v) = Fr.lowerToUpperTransitionDerivEquiv v := by
  filter_upwards [Fr.eventually_upperToLowerTransition_lowerToUpperTransition] with v hv
  rw [derivCompUpperToLower_apply, hv]

def upperCoordBox : Set ((Fin lam → ℝ) × ℝ × (Fin k → ℝ)) :=
  {w | w.2.1 ∈ Ioo (-(3 * Fr.sliceParameter / 2)) (-(Fr.sliceParameter / 2)) ∧ ‖w.1‖ < Fr.sliceParameter / 2 ∧ ‖w.2.2‖ < Fr.sliceParameter / 2}

lemma isOpen_upperCoordBox : IsOpen Fr.upperCoordBox :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)).inter
    ((isOpen_Iio.preimage (continuous_norm.comp continuous_fst)).inter
      (isOpen_Iio.preimage (continuous_norm.comp (continuous_snd.comp continuous_snd))))

def upperLevelNeighborhood : Set M := {x | x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel ∧ S.levelProjection Fr.upperWorkingLevel x ∈ Fr.upperChart.chart.source ∧
  (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x)) ∈ Fr.upperCoordBox}

lemma isOpen_upperLevelNeighborhood : IsOpen Fr.upperLevelNeighborhood := by
  have h1 : IsOpen (Fr.upperChart.chart.source ∩ Fr.upperChart.chart ⁻¹' ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm ⁻¹' Fr.upperCoordBox)) :=
    Fr.upperChart.chart.continuousOn.isOpen_inter_preimage Fr.upperChart.chart.open_source
      (Fr.isOpen_upperCoordBox.preimage (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm.continuous)
  have h2 := Fr.regularInteriorLevel_upperWorkingLevel.continuousOn_levelProjection.isOpen_inter_preimage Fr.regularInteriorLevel_upperWorkingLevel.isOpen_orbitsMeetingLevel h1
  exact h2

variable {Fr} in
lemma upperLevelNeighborhood.middleCoord_ne_zero {x : M} (hx : x ∈ Fr.upperLevelNeighborhood) : ((tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (S.levelProjection Fr.upperWorkingLevel x))).2.1 ≠ 0 := by
  have := hx.2.2.1.2; have := Fr.sliceParameter_pos; linarith

lemma contMDiffAt_upperSliceCoord_of_mem_upperLevelNeighborhood {x : M} (hx : x ∈ Fr.upperLevelNeighborhood) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞ Fr.upperSliceCoord x :=
  Fr.contMDiffAt_upperSliceCoord hx.1 hx.2.1 (upperLevelNeighborhood.middleCoord_ne_zero hx)

lemma continuousOn_upperSliceCoord_upperLevelNeighborhood : ContinuousOn Fr.upperSliceCoord Fr.upperLevelNeighborhood := fun _ hx =>
  (Fr.contMDiffAt_upperSliceCoord_of_mem_upperLevelNeighborhood hx).continuousAt.continuousWithinAt

lemma levelProjection_upperSliceEmbedding_upperSliceCoord {x : M} (hx : x ∈ Fr.upperLevelNeighborhood) :
    S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding (Fr.upperSliceCoord x)) = S.levelProjection Fr.upperWorkingLevel x := by
  obtain ⟨hu, hy, hz⟩ := hx.2.2
  obtain ⟨s, hs⟩ := Fr.exists_upperSliceEmbedding_upperSliceCoord_eq_flow hx.2.1 ⟨by linarith [hu.1, Fr.sliceParameter_pos], hu.2.le⟩ hy.le hz.le
  rw [hs, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_flow hx.1]

def upperLevelChartInv (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : M := S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding v)

lemma upperLevelChartInv_def (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) :
    Fr.upperLevelChartInv v = S.levelProjection Fr.upperWorkingLevel (Fr.upperSliceEmbedding v) := rfl

lemma heightFunction_upperLevelChartInv {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    S.heightFunction (Fr.upperLevelChartInv v) = Fr.upperWorkingLevel := heightFunction_levelProjection (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv)

lemma upperLevelChartInv_mem_orbitsMeetingLevel {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.upperLevelChartInv v ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel := levelProjection_mem_orbitsMeetingLevel (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv)

lemma upperSliceCoord_upperLevelChartInv {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    Fr.upperSliceCoord (Fr.upperLevelChartInv v) = v := by
  rw [upperLevelChartInv_def, upperSliceCoord_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv), ← upperSliceCoord_eq]
  exact (Fr.upperSliceCoord_upperSliceEmbedding hv).2.2

lemma levelProjection_upperLevelChartInv {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ Fr.sliceParameter / 3) :
    S.levelProjection Fr.upperWorkingLevel (Fr.upperLevelChartInv v) = Fr.upperLevelChartInv v :=
  Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv)

lemma contMDiffAt_upperLevelChartInv {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.sliceParameter / 3) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) ∞ Fr.upperLevelChartInv v :=
  (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection (Fr.upperSliceEmbedding_mem_orbitsMeetingLevel hv.le)).comp v (Fr.contMDiffAt_upperSliceEmbedding (hv.trans Fr.sliceParameter_div_three_lt_radius))

lemma continuousAt_upperLevelChartInv {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < Fr.sliceParameter / 3) :
    ContinuousAt Fr.upperLevelChartInv v := (Fr.contMDiffAt_upperLevelChartInv hv).continuousAt

def lowerCoordBox : Set ((Fin lam → ℝ) × ℝ × (Fin k → ℝ)) :=
  {w | w.2.1 ∈ Ioo (Fr.sliceParameter / 2) (3 * Fr.sliceParameter / 2) ∧ ‖w.1‖ < Fr.sliceParameter / 2 ∧ ‖w.2.2‖ < Fr.sliceParameter / 2}

structure IsGoodUpperCoordinate (ρ : ℝ) (v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) : Prop where
  norm_lt_sliceParameter_div_three : ‖v‖ < Fr.sliceParameter / 3
  levelPoint_mem_chart_source : Fr.upperLevelChartInv v ∈ Fr.upperChart.chart.source
  chartCoord_levelPoint_mem_box : (tripleConcatEquiv Fr.index_succ_add_eq_finrank).symm (Fr.upperChart.chart (Fr.upperLevelChartInv v)) ∈ Fr.upperCoordBox
  upperSliceEmbedding_mem_orbitsMeetingLevel : Fr.upperSliceEmbedding v ∈ S.orbitsMeetingLevel Fr.lowerWorkingLevel
  levelProjection_mem_lowerChart_source : S.levelProjection Fr.lowerWorkingLevel (Fr.upperSliceEmbedding v) ∈ Fr.lowerChart.chart.source
  lowerChartCoords_mem_lowerCoordBox : Fr.lowerChartCoordsOfUpperSlice v ∈ Fr.lowerCoordBox
  lowerToUpperTransition_upperToLowerTransition : Fr.lowerToUpperTransition (Fr.upperToLowerTransition v) = v
  norm_upperToLowerTransition_lt : ‖Fr.upperToLowerTransition v‖ < ρ

structure LinearizationData where
  remainderRadius : ℝ
  remainderConstant : ℝ
  remainderRadius_pos : 0 < remainderRadius
  remainderRadius_le : remainderRadius ≤ Fr.sliceParameter / 3
  remainderConstant_nonneg : 0 ≤ remainderConstant
  norm_lowerToUpperTransition_sub_deriv_le : ∀ x : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k),
    ‖x‖ < remainderRadius → ‖Fr.lowerToUpperTransition x - Fr.lowerToUpperTransitionDerivEquiv x‖ ≤ remainderConstant * ‖x‖ ^ 2
  upperToLowerTransition_lowerToUpperTransition : ∀ x : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k), ‖x‖ < remainderRadius → Fr.upperToLowerTransition (Fr.lowerToUpperTransition x) = x
  levelChartRadius : ℝ
  levelChartRadius_pos : 0 < levelChartRadius
  levelChartRadius_le : levelChartRadius ≤ Fr.sliceParameter / 3
  good_of_norm_lt_levelChartRadius : ∀ v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k), ‖v‖ < levelChartRadius →
    Fr.IsGoodUpperCoordinate (min remainderRadius (1 / (‖(Fr.derivBlockStableToStableEquiv.symm : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))‖ * remainderConstant + 1))) v
  isotopyRadius : ℝ
  isotopyRadius_pos : 0 < isotopyRadius
  isotopyRadius_lt_levelChartRadius : isotopyRadius < levelChartRadius
  linearizingIsotopy : LinearizingIsotopy Fr.derivCompUpperToLower isotopyRadius

namespace LinearizationData

variable {Fr} (L : Fr.LinearizationData)

lemma norm_map_lt_levelChartRadius {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < L.levelChartRadius) (t : ℝ) :
    ‖L.linearizingIsotopy.map t v‖ < L.levelChartRadius := by
  by_cases h : ‖v‖ < L.isotopyRadius
  · exact ((L.linearizingIsotopy.norm_map_lt_iff t v).2 h).trans L.isotopyRadius_lt_levelChartRadius
  · rwa [L.linearizingIsotopy.map_eq_self_of_le_norm t (not_lt.1 h)]

lemma norm_invMap_lt_levelChartRadius {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < L.levelChartRadius) (t : ℝ) :
    ‖L.linearizingIsotopy.invMap t v‖ < L.levelChartRadius := by
  by_cases h : ‖v‖ < L.isotopyRadius
  · exact ((L.linearizingIsotopy.norm_invMap_lt_iff t v).2 h).trans L.isotopyRadius_lt_levelChartRadius
  · rwa [L.linearizingIsotopy.invMap_eq_self_of_le_norm t (not_lt.1 h)]

def levelChartDomain : Set M := {x | x ∈ Fr.upperLevelNeighborhood ∧ ‖Fr.upperSliceCoord x‖ < L.levelChartRadius}

lemma isOpen_levelChartDomain : IsOpen L.levelChartDomain :=
  Fr.continuousOn_upperSliceCoord_upperLevelNeighborhood.isOpen_inter_preimage Fr.isOpen_upperLevelNeighborhood (isOpen_Iio.preimage continuous_norm)

lemma mem_levelChartDomain {x : M} : x ∈ L.levelChartDomain ↔ x ∈ Fr.upperLevelNeighborhood ∧ ‖Fr.upperSliceCoord x‖ < L.levelChartRadius := Iff.rfl

lemma upperLevelChartInv_mem_levelChartDomain {v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ < L.levelChartRadius) :
    Fr.upperLevelChartInv v ∈ L.levelChartDomain := by
  have hv3 : ‖v‖ ≤ Fr.sliceParameter / 3 := hv.le.trans L.levelChartRadius_le
  have hg := L.good_of_norm_lt_levelChartRadius v hv
  have hsrc := hg.levelPoint_mem_chart_source
  have hbox := hg.chartCoord_levelPoint_mem_box
  refine ⟨⟨Fr.upperLevelChartInv_mem_orbitsMeetingLevel hv3, ?_, ?_⟩, ?_⟩
  · rwa [Fr.levelProjection_upperLevelChartInv hv3]
  · rwa [Fr.levelProjection_upperLevelChartInv hv3]
  · rwa [Fr.upperSliceCoord_upperLevelChartInv hv3]

lemma levelProjection_mem_levelChartDomain_iff {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) : S.levelProjection Fr.upperWorkingLevel x ∈ L.levelChartDomain ↔ x ∈ L.levelChartDomain := by
  simp only [mem_levelChartDomain, upperLevelNeighborhood, mem_setOf_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hx, upperSliceCoord_eq]
  exact ⟨fun h => ⟨⟨hx, h.1.2⟩, h.2⟩, fun h => ⟨⟨levelProjection_mem_orbitsMeetingLevel hx, h.1.2⟩, h.2⟩⟩

lemma levelProjection_eq_upperLevelChartInv_upperSliceCoord {x : M} (hx : x ∈ L.levelChartDomain) : S.levelProjection Fr.upperWorkingLevel x = Fr.upperLevelChartInv (Fr.upperSliceCoord x) :=
  (Fr.levelProjection_upperSliceEmbedding_upperSliceCoord hx.1).symm

def levelMap (t : ℝ) (x : M) : M :=
  @ite _ (x ∈ L.levelChartDomain) (Classical.propDecidable _) (Fr.upperLevelChartInv (L.linearizingIsotopy.map t (Fr.upperSliceCoord x))) (S.levelProjection Fr.upperWorkingLevel x)

def levelInvMap (t : ℝ) (x : M) : M :=
  @ite _ (x ∈ L.levelChartDomain) (Classical.propDecidable _) (Fr.upperLevelChartInv (L.linearizingIsotopy.invMap t (Fr.upperSliceCoord x))) (S.levelProjection Fr.upperWorkingLevel x)

lemma levelMap_of_mem {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : L.levelMap t x = Fr.upperLevelChartInv (L.linearizingIsotopy.map t (Fr.upperSliceCoord x)) := if_pos hx
lemma levelMap_of_not_mem {t : ℝ} {x : M} (hx : x ∉ L.levelChartDomain) : L.levelMap t x = S.levelProjection Fr.upperWorkingLevel x := if_neg hx
lemma levelInvMap_of_mem {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : L.levelInvMap t x = Fr.upperLevelChartInv (L.linearizingIsotopy.invMap t (Fr.upperSliceCoord x)) := if_pos hx
lemma levelInvMap_of_not_mem {t : ℝ} {x : M} (hx : x ∉ L.levelChartDomain) : L.levelInvMap t x = S.levelProjection Fr.upperWorkingLevel x := if_neg hx

lemma norm_map_upperSliceCoord_lt {x : M} (hx : x ∈ L.levelChartDomain) (t : ℝ) : ‖L.linearizingIsotopy.map t (Fr.upperSliceCoord x)‖ < L.levelChartRadius := L.norm_map_lt_levelChartRadius hx.2 t
lemma norm_invMap_upperSliceCoord_lt {x : M} (hx : x ∈ L.levelChartDomain) (t : ℝ) : ‖L.linearizingIsotopy.invMap t (Fr.upperSliceCoord x)‖ < L.levelChartRadius :=
  L.norm_invMap_lt_levelChartRadius hx.2 t

lemma levelMap_mem_levelChartDomain {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : L.levelMap t x ∈ L.levelChartDomain := by
  rw [L.levelMap_of_mem hx]; exact L.upperLevelChartInv_mem_levelChartDomain (L.norm_map_upperSliceCoord_lt hx t)

lemma levelInvMap_mem_levelChartDomain {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : L.levelInvMap t x ∈ L.levelChartDomain := by
  rw [L.levelInvMap_of_mem hx]; exact L.upperLevelChartInv_mem_levelChartDomain (L.norm_invMap_upperSliceCoord_lt hx t)

lemma upperSliceCoord_levelMap {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : Fr.upperSliceCoord (L.levelMap t x) = L.linearizingIsotopy.map t (Fr.upperSliceCoord x) := by
  rw [L.levelMap_of_mem hx, Fr.upperSliceCoord_upperLevelChartInv ((L.norm_map_upperSliceCoord_lt hx t).le.trans L.levelChartRadius_le)]

lemma upperSliceCoord_levelInvMap {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) : Fr.upperSliceCoord (L.levelInvMap t x) = L.linearizingIsotopy.invMap t (Fr.upperSliceCoord x) := by
  rw [L.levelInvMap_of_mem hx, Fr.upperSliceCoord_upperLevelChartInv ((L.norm_invMap_upperSliceCoord_lt hx t).le.trans L.levelChartRadius_le)]

lemma heightFunction_levelMap (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) : S.heightFunction (L.levelMap t x) = Fr.upperWorkingLevel := by
  by_cases h : x ∈ L.levelChartDomain
  · rw [L.levelMap_of_mem h]; exact Fr.heightFunction_upperLevelChartInv ((L.norm_map_upperSliceCoord_lt h t).le.trans L.levelChartRadius_le)
  · rw [L.levelMap_of_not_mem h]; exact heightFunction_levelProjection hx

lemma heightFunction_levelInvMap (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) : S.heightFunction (L.levelInvMap t x) = Fr.upperWorkingLevel := by
  by_cases h : x ∈ L.levelChartDomain
  · rw [L.levelInvMap_of_mem h]; exact Fr.heightFunction_upperLevelChartInv ((L.norm_invMap_upperSliceCoord_lt h t).le.trans L.levelChartRadius_le)
  · rw [L.levelInvMap_of_not_mem h]; exact heightFunction_levelProjection hx

lemma mem_orbitsMeetingLevel_of_heightFunction_eq {z : M} (hz : S.heightFunction z = Fr.upperWorkingLevel) : z ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel := ⟨0, by rw [S.cutoffFlow_zero]; exact hz⟩

lemma levelInvMap_levelMap (t : ℝ) {z : M} (hz : S.heightFunction z = Fr.upperWorkingLevel) : L.levelInvMap t (L.levelMap t z) = z := by
  by_cases h : z ∈ L.levelChartDomain
  · rw [L.levelInvMap_of_mem (L.levelMap_mem_levelChartDomain h), L.upperSliceCoord_levelMap h, L.linearizingIsotopy.invMap_map, ← L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h]
    exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz
  · rw [L.levelMap_of_not_mem h, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz, L.levelInvMap_of_not_mem h]
    exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz

lemma levelMap_levelInvMap (t : ℝ) {z : M} (hz : S.heightFunction z = Fr.upperWorkingLevel) : L.levelMap t (L.levelInvMap t z) = z := by
  by_cases h : z ∈ L.levelChartDomain
  · rw [L.levelMap_of_mem (L.levelInvMap_mem_levelChartDomain h), L.upperSliceCoord_levelInvMap h, L.linearizingIsotopy.map_invMap, ← L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h]
    exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz
  · rw [L.levelInvMap_of_not_mem h, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz, L.levelMap_of_not_mem h]
    exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz

lemma levelMap_zero_apply {z : M} (hz : S.heightFunction z = Fr.upperWorkingLevel) : L.levelMap 0 z = z := by
  by_cases h : z ∈ L.levelChartDomain
  · rw [L.levelMap_of_mem h, L.linearizingIsotopy.isotopy_zero_apply, ← L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h]; exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz
  · rw [L.levelMap_of_not_mem h]; exact Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_eq_self hz

lemma levelMap_levelProjection (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) : L.levelMap t (S.levelProjection Fr.upperWorkingLevel x) = L.levelMap t x := by
  by_cases h : x ∈ L.levelChartDomain
  · rw [L.levelMap_of_mem h, L.levelMap_of_mem ((L.levelProjection_mem_levelChartDomain_iff hx).2 h), upperSliceCoord_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hx, ← upperSliceCoord_eq]
  · rw [L.levelMap_of_not_mem h, L.levelMap_of_not_mem (fun h' => h ((L.levelProjection_mem_levelChartDomain_iff hx).1 h')),
      Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hx]

lemma levelInvMap_levelProjection (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) : L.levelInvMap t (S.levelProjection Fr.upperWorkingLevel x) = L.levelInvMap t x := by
  by_cases h : x ∈ L.levelChartDomain
  · rw [L.levelInvMap_of_mem h, L.levelInvMap_of_mem ((L.levelProjection_mem_levelChartDomain_iff hx).2 h), upperSliceCoord_eq, Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hx,
      ← upperSliceCoord_eq]
  · rw [L.levelInvMap_of_not_mem h, L.levelInvMap_of_not_mem (fun h' => h ((L.levelProjection_mem_levelChartDomain_iff hx).1 h')),
      Fr.regularInteriorLevel_upperWorkingLevel.levelProjection_levelProjection hx]

def levelClosedBallImage : Set M := Fr.upperLevelChartInv '' closedBall (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) L.isotopyRadius

lemma isCompact_levelClosedBallImage : IsCompact L.levelClosedBallImage :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) L.isotopyRadius).image_of_continuousOn
    fun _ hv => (Fr.continuousAt_upperLevelChartInv
      ((mem_closedBall_zero_iff.1 hv).trans_lt (L.isotopyRadius_lt_levelChartRadius.trans_le L.levelChartRadius_le))).continuousWithinAt

lemma isClosed_levelClosedBallImage : IsClosed L.levelClosedBallImage := L.isCompact_levelClosedBallImage.isClosed

lemma levelMap_eq_levelProjection_of_not_mem {t : ℝ} {x : M} (hx : S.levelProjection Fr.upperWorkingLevel x ∉ L.levelClosedBallImage) : L.levelMap t x = S.levelProjection Fr.upperWorkingLevel x := by
  by_cases h : x ∈ L.levelChartDomain
  · have hδ : L.isotopyRadius ≤ ‖Fr.upperSliceCoord x‖ := by
      by_contra hlt
      exact hx ⟨Fr.upperSliceCoord x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, (L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h).symm⟩
    rw [L.levelMap_of_mem h, L.linearizingIsotopy.map_eq_self_of_le_norm t hδ, ← L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h]
  · exact L.levelMap_of_not_mem h

lemma levelInvMap_eq_levelProjection_of_not_mem {t : ℝ} {x : M} (hx : S.levelProjection Fr.upperWorkingLevel x ∉ L.levelClosedBallImage) :
    L.levelInvMap t x = S.levelProjection Fr.upperWorkingLevel x := by
  by_cases h : x ∈ L.levelChartDomain
  · have hδ : L.isotopyRadius ≤ ‖Fr.upperSliceCoord x‖ := by
      by_contra hlt
      exact hx ⟨Fr.upperSliceCoord x, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, (L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h).symm⟩
    rw [L.levelInvMap_of_mem h, L.linearizingIsotopy.invMap_eq_self_of_le_norm t hδ, ← L.levelProjection_eq_upperLevelChartInv_upperSliceCoord h]
  · exact L.levelInvMap_of_not_mem h

lemma levelProjection_not_mem_levelClosedBallImage {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) (hU : x ∉ L.levelChartDomain) : S.levelProjection Fr.upperWorkingLevel x ∉ L.levelClosedBallImage := by
  rintro ⟨v, hv, hvx⟩
  have hv' : ‖v‖ < L.levelChartRadius := (mem_closedBall_zero_iff.1 hv).trans_lt L.isotopyRadius_lt_levelChartRadius
  exact hU ((L.levelProjection_mem_levelChartDomain_iff hx).1 (hvx ▸ L.upperLevelChartInv_mem_levelChartDomain hv'))

lemma isOpen_orbitsMeetingLevel_diff_levelClosedBallImage : IsOpen {x | x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel ∧ S.levelProjection Fr.upperWorkingLevel x ∉ L.levelClosedBallImage} :=
  Fr.regularInteriorLevel_upperWorkingLevel.continuousOn_levelProjection.isOpen_inter_preimage Fr.regularInteriorLevel_upperWorkingLevel.isOpen_orbitsMeetingLevel L.isClosed_levelClosedBallImage.isOpen_compl

lemma contMDiffAt_upperLevelChartInv_comp_upperSliceCoord
    {K' : ℝ → (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) →
      (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))}
    (hK : ContDiff ℝ ∞ (uncurry K'))
    (hKr : ∀ t, ∀ v : EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k), ‖v‖ < L.levelChartRadius → ‖K' t v‖ < L.levelChartRadius)
    {t : ℝ} {x : M} (hx : x ∈ L.levelChartDomain) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ (fun p : ℝ × M => Fr.upperLevelChartInv (K' p.1 (Fr.upperSliceCoord p.2))) (t, x) := by
  have hπ : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞ (fun p : ℝ × M => Fr.upperSliceCoord p.2) (t, x) :=
    ContMDiffAt.comp (t, x) (g := Fr.upperSliceCoord) (f := Prod.snd) (Fr.contMDiffAt_upperSliceCoord_of_mem_upperLevelNeighborhood hx.1) contMDiffAt_snd
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1)))
      𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k))) ∞
      (fun p : ℝ × M => (p.1, Fr.upperSliceCoord p.2)) (t, x) :=
    (contMDiffAt_prod_module_iff _).2 ⟨contMDiffAt_fst, hπ⟩
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞ (uncurry K') (t, Fr.upperSliceCoord x) :=
    hK.contMDiff.contMDiffAt
  have h12 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) ∞
      (fun p : ℝ × M => K' p.1 (Fr.upperSliceCoord p.2)) (t, x) :=
    ContMDiffAt.comp (t, x) (g := uncurry K') (f := fun p : ℝ × M => (p.1, Fr.upperSliceCoord p.2)) h2 h1
  have h3 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin lam) × EuclideanSpace ℝ (Fin k)) (𝓡 (n + 1)) ∞ Fr.upperLevelChartInv
      (K' t (Fr.upperSliceCoord x)) :=
    Fr.contMDiffAt_upperLevelChartInv ((hKr t _ hx.2).trans_le L.levelChartRadius_le)
  exact ContMDiffAt.comp (t, x) (g := Fr.upperLevelChartInv) (f := fun p : ℝ × M => K' p.1 (Fr.upperSliceCoord p.2)) h3 h12

theorem contMDiffAt_levelMap_levelProjection (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ (fun p : ℝ × M => L.levelMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) (t, x) := by
  by_cases h : x ∈ L.levelChartDomain
  · have hev : (fun p : ℝ × M => L.levelMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) =ᶠ[𝓝 (t, x)]
        fun p : ℝ × M => Fr.upperLevelChartInv (L.linearizingIsotopy.map p.1 (Fr.upperSliceCoord p.2)) := by
      filter_upwards [(isOpen_univ.prod L.isOpen_levelChartDomain).mem_nhds ⟨mem_univ t, h⟩] with p hp
      rw [L.levelMap_levelProjection p.1 hp.2.1.1, L.levelMap_of_mem hp.2]
    exact (L.contMDiffAt_upperLevelChartInv_comp_upperSliceCoord L.linearizingIsotopy.contDiff_map (fun t v hv => L.norm_map_lt_levelChartRadius hv t) h).congr_of_eventuallyEq hev
  · have hev : (fun p : ℝ × M => L.levelMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) =ᶠ[𝓝 (t, x)] fun p : ℝ × M => S.levelProjection Fr.upperWorkingLevel p.2 := by
      filter_upwards [(isOpen_univ.prod L.isOpen_orbitsMeetingLevel_diff_levelClosedBallImage).mem_nhds ⟨mem_univ t, hx, L.levelProjection_not_mem_levelClosedBallImage hx h⟩]
        with p hp
      rw [L.levelMap_levelProjection p.1 hp.2.1, L.levelMap_eq_levelProjection_of_not_mem hp.2.2]
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ (fun p : ℝ × M => S.levelProjection Fr.upperWorkingLevel p.2) (t, x) :=
      (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection hx).comp (t, x) contMDiffAt_snd
    exact h2.congr_of_eventuallyEq hev

theorem contMDiffAt_levelInvMap_levelProjection (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel Fr.upperWorkingLevel) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun p : ℝ × M => L.levelInvMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) (t, x) := by
  by_cases h : x ∈ L.levelChartDomain
  · have hev : (fun p : ℝ × M => L.levelInvMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) =ᶠ[𝓝 (t, x)]
        fun p : ℝ × M => Fr.upperLevelChartInv (L.linearizingIsotopy.invMap p.1 (Fr.upperSliceCoord p.2)) := by
      filter_upwards [(isOpen_univ.prod L.isOpen_levelChartDomain).mem_nhds ⟨mem_univ t, h⟩] with p hp
      rw [L.levelInvMap_levelProjection p.1 hp.2.1.1, L.levelInvMap_of_mem hp.2]
    exact (L.contMDiffAt_upperLevelChartInv_comp_upperSliceCoord L.linearizingIsotopy.contDiff_invMap (fun t v hv => L.norm_invMap_lt_levelChartRadius hv t) h).congr_of_eventuallyEq hev
  · have hev : (fun p : ℝ × M => L.levelInvMap p.1 (S.levelProjection Fr.upperWorkingLevel p.2)) =ᶠ[𝓝 (t, x)]
        fun p : ℝ × M => S.levelProjection Fr.upperWorkingLevel p.2 := by
      filter_upwards [(isOpen_univ.prod L.isOpen_orbitsMeetingLevel_diff_levelClosedBallImage).mem_nhds ⟨mem_univ t, hx, L.levelProjection_not_mem_levelClosedBallImage hx h⟩]
        with p hp
      rw [L.levelInvMap_levelProjection p.1 hp.2.1, L.levelInvMap_eq_levelProjection_of_not_mem hp.2.2]
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞ (fun p : ℝ × M => S.levelProjection Fr.upperWorkingLevel p.2) (t, x) :=
      (Fr.regularInteriorLevel_upperWorkingLevel.contMDiffAt_levelProjection hx).comp (t, x) contMDiffAt_snd
    exact h2.congr_of_eventuallyEq hev

def levelIsotopy : S.LevelSetDeformation Fr.upperWorkingLevel where
  map := L.levelMap
  invMap := L.levelInvMap
  map_mem_level t _ hz := L.heightFunction_levelMap t (mem_orbitsMeetingLevel_of_heightFunction_eq hz)
  invMap_mem_level t _ hz := L.heightFunction_levelInvMap t (mem_orbitsMeetingLevel_of_heightFunction_eq hz)
  left_inv t _ hz := L.levelInvMap_levelMap t hz
  right_inv t _ hz := L.levelMap_levelInvMap t hz
  map_zero _ hz := L.levelMap_zero_apply hz
  contMDiffAt_map_levelProjection t _ hx := L.contMDiffAt_levelMap_levelProjection t hx
  contMDiffAt_invMap_levelProjection t _ hx := L.contMDiffAt_levelInvMap_levelProjection t hx

@[simp] lemma levelIsotopy_map : L.levelIsotopy.map = L.levelMap := rfl

def gradientAlterationData : S.GradientAlterationData p q Fr.upperWorkingLevel where
  toIsolatedCriticalPair := Fr.isolatedCriticalPair_upperWorkingLevel
  cutLevel := Fr.lowerWorkingLevel
  margin := 15 * Fr.sliceParameter ^ 2
  lower_lt_cutLevel := Fr.lowerCriticalValue_lt_lowerWorkingLevel
  margin_pos := by positivity [Fr.sliceParameter_sq_pos]
  add_margin_lt_sub_margin := by rw [lowerWorkingLevel_eq, upperWorkingLevel_eq]; linarith [Fr.heightFunction_add_lt_heightFunction_sub]
  levelIsotopy := L.levelIsotopy

@[simp] lemma gradientAlterationData_cutLevel : L.gradientAlterationData.cutLevel = Fr.lowerWorkingLevel := rfl
@[simp] lemma gradientAlterationData_margin : L.gradientAlterationData.margin = 15 * Fr.sliceParameter ^ 2 := rfl
@[simp] lemma gradientAlterationData_levelIsotopy_map : L.gradientAlterationData.levelIsotopy.map = L.levelMap := rfl

lemma cutLevel_add_margin : L.gradientAlterationData.cutLevel + L.gradientAlterationData.margin = S.heightFunction p + 16 * Fr.sliceParameter ^ 2 := by
  rw [gradientAlterationData_cutLevel, gradientAlterationData_margin, lowerWorkingLevel_eq]; ring

lemma upperWorkingLevel_sub_margin : Fr.upperWorkingLevel - L.gradientAlterationData.margin = S.heightFunction q - 16 * Fr.sliceParameter ^ 2 := by
  rw [gradientAlterationData_margin, upperWorkingLevel_eq]; ring

def alteredGradientSlabData : GradientSlabData (𝓡 (n + 1)) M := L.gradientAlterationData.alteredGradientSlabData

@[simp] lemma alteredGradientSlabData_heightFunction : L.alteredGradientSlabData.heightFunction = S.heightFunction := rfl
@[simp] lemma alteredGradientSlabData_lower : L.alteredGradientSlabData.lower = S.lower := rfl
@[simp] lemma alteredGradientSlabData_upper : L.alteredGradientSlabData.upper = S.upper := rfl
@[simp] lemma alteredGradientSlabData_margin : L.alteredGradientSlabData.margin = S.margin := rfl

end LinearizationData

end GradientSlabData.IsolatedCriticalPair.NormalFormData

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
