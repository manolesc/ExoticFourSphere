import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.AttachingSphereIntersection
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction
open ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {l : ℕ}
  (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)
  (q : T.CriticalPointOfIndex (l + 1 + 1)) (x₀ : Sphere l)

namespace IndexWindowData

def leadingCoordsContinuousLinear : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (l + 1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castLE (by have := D.index_add_succ_eq_finrank; omega) j))

lemma leadingCoordsCLM_apply (y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) : D.leadingCoordsContinuousLinear y = D.leadingCoords y := rfl

def sphereLevelCoord (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) : EuclideanSpace ℝ (Fin (l + 1)) := D.leadingCoords ((D.unstableAdaptedChart p).chart (D.gradientSlabData.levelProjection (D.sphereLevel p w) z.1))

lemma sphereLevel_lt_upperLevel : D.sphereLevel p w < D.upperLevel := by have := w.add_width_lt_topLevel; rw [← D.heightFunction_toInterior_eq] at this; exact this

lemma flowBoxCoord_val_eq_sphereLevelCoord (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) : D.flowBoxCoord p w z.1 = D.sphereLevelCoord p w z := by
  unfold flowBoxCoord NondegenerateHeightFunction.CocoreData.flowBoxCoord sphereLevelCoord
  rw [if_neg]
  · rfl
  · rw [show (D.cocorePoint p).slabData.heightFunction z.1 = D.upperLevel from z.2]
    exact not_le.2 (D.sphereLevel_lt_upperLevel p w)

theorem localFlowBoxCoord_eq : D.localFlowBoxCoord p w q x₀ = fun v => D.sphereLevelCoord p w (D.stableSphere q ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm v)) := by
  funext v; exact D.flowBoxCoord_val_eq_sphereLevelCoord p w _

lemma stableSphere_mem_unstableSphereFlowOut (i : ↥(D.stableSphereIntersection p q)) : (D.stableSphere q i.1).1 ∈ D.unstableSphereFlowOut p w.width := by
  have hA : (D.stableSphere q i.1).1 ∈ D.ascendingPiece p w.width := (D.mem_ascendingPiece_iff_exists_unstableSphere p w (D.stableSphere q i.1).2).2 (by
    obtain ⟨⟨u, x⟩, hc, hx⟩ := i.2; exact ⟨u, by rw [← hx]; exact congrArg Subtype.val hc⟩)
  rcases hA with h | h
  · exact absurd (D.heightFunction_mem_of_mem_chartCocore p w h).2 (by rw [show D.gradientSlabData.heightFunction (D.stableSphere q i.1).1 = D.upperLevel from (D.stableSphere q i.1).2]; exact not_le.2 (D.sphereLevel_lt_upperLevel p w))
  · exact h

theorem contMDiffAt_sphereLevelCoord (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (hz : z.1 ∈ D.upperFlowBox p w) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) ∞ (D.sphereLevelCoord p w) z := by
  have h1 : ContMDiffAt (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) → ManifoldInterior n C.total) z :=
    RegularValuePreimage.contMDiff_levelSet_inclusion.contMDiffAt
  have h2 : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (D.gradientSlabData.levelProjection (D.sphereLevel p w)) z.1 :=
    ((D.regularInteriorLevel_sphereLevel p w).contMDiffOn_levelProjection.contMDiffAt ((D.regularInteriorLevel_sphereLevel p w).isOpen_orbitsMeetingLevel.mem_nhds hz.1))
  have h3 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) ∞ (D.unstableAdaptedChart p).chart
      (D.gradientSlabData.levelProjection (D.sphereLevel p w) z.1) :=
    (D.unstableAdaptedChart p).contMDiffOn.contMDiffAt ((D.unstableAdaptedChart p).chart.open_source.mem_nhds hz.2.1)
  have h4 : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) ∞ D.leadingCoordsContinuousLinear := D.leadingCoordsContinuousLinear.contMDiff
  exact h4.contMDiffAt.comp z (h3.comp z (h2.comp z h1))

variable {x₀}

lemma mem_chartAt_source (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    i.1 ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
  rw [show (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source = {-x₀}ᶜ from stereographic'_source (-x₀)]; exact hx₀ i.1 i.2

theorem contMDiffAt_localFlowBoxCoord (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) ∞ (D.localFlowBoxCoord p w q x₀)
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) := by
  rw [D.localFlowBoxCoord_eq p w q x₀]
  have hxs := D.mem_chartAt_source p q i hx₀
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) ∞ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) :=
    (contMDiffOn_chart_symm (I := 𝓡 (l + 1))).contMDiffAt ((chartAt _ x₀).open_target.mem_nhds ((chartAt _ x₀).map_source hxs))
  have h2 : ContMDiffAt (𝓡 (l + 1)) (𝓡 n) ∞ (D.stableSphere q) i.1 := ((D.criticalPointAboveLevel q).contMDiff_stableSphere (Ψ' := D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)).contMDiffAt
  have h3 := D.contMDiffAt_sphereLevelCoord p w (D.stableSphere q i.1) (D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w (D.stableSphere_mem_unstableSphereFlowOut p w q i))
  rw [← (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).left_inv hxs] at h2 h3
  exact (h3.comp _ h2).comp _ h1

theorem hasFDerivAt_localFlowBoxCoord_of_mem_hitSet (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    HasFDerivAt (D.localFlowBoxCoord p w q x₀) (fderiv ℝ (D.localFlowBoxCoord p w q x₀) ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) :=
  ((contMDiffAt_iff_contDiffAt.1 (D.contMDiffAt_localFlowBoxCoord p w q i hx₀)).differentiableAt (by simp)).hasFDerivAt

section

variable (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (hz : z.1 ∈ D.unstableSphereFlowOut p w.width)

def unstableSphereFoot : ManifoldInterior n C.total := D.gradientSlabData.levelProjection (D.sphereLevel p w) z.1

include hz in
lemma unstableSphereFoot_mem_unstableSphere : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width := by
  obtain ⟨σ, hσ, t, ht, h⟩ := (D.mem_unstableSphereFlowOut_iff p w).1 hz
  unfold unstableSphereFoot
  rw [h, (D.regularInteriorLevel_sphereLevel p w).levelProjection_flow (D.unstableSphere_subset_orbitsMeetingLevelOfWidth p w hσ), D.levelProjection_sphereLevel_of_mem_unstableSphere p w hσ]
  exact hσ

include hz in
lemma levelProjection_unstableSphereFoot : D.gradientSlabData.levelProjection D.upperLevel (D.unstableSphereFoot p w z) = z.1 := by
  obtain ⟨σ, hσ, t, ht, h⟩ := (D.mem_unstableSphereFlowOut_iff p w).1 hz
  have hfoot : D.unstableSphereFoot p w z = σ := by
    unfold unstableSphereFoot; rw [h, (D.regularInteriorLevel_sphereLevel p w).levelProjection_flow (D.unstableSphere_subset_orbitsMeetingLevelOfWidth p w hσ), D.levelProjection_sphereLevel_of_mem_unstableSphere p w hσ]
  rw [hfoot]
  have htt : t = D.gradientSlabData.crossingTime D.upperLevel σ := (D.regularInteriorLevel_upperLevel).time_eq_of_heightFunction_flow_eq (by rw [← h]; exact z.2) (D.gradientSlabData.heightFunction_flow_crossingTime (D.unstableSphere_subset_orbitsMeetingWindowLevel p w hσ))
  rw [GradientSlabData.levelProjection, ← htt, ← h]

def levelScale (x : EuclideanSpace ℝ (Fin (l + 1))) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2 / w.width)

lemma levelScale_sq (x : EuclideanSpace ℝ (Fin (l + 1))) : (D.levelScale p w x) ^ 2 = 1 + ‖x‖ ^ 2 / w.width :=
  Real.sq_sqrt (by have := w.width_pos; positivity)

lemma levelScale_zero : D.levelScale p w (0 : EuclideanSpace ℝ (Fin (l + 1))) = 1 := by simp [levelScale]

lemma contDiff_levelScale : ContDiff ℝ ∞ (D.levelScale p w) := by
  refine ContDiff.sqrt ?_ fun x => ?_
  · exact contDiff_const.add ((contDiff_norm_sq ℝ).div_const _)
  · have := w.width_pos; positivity

def levelChartPoint (x : EuclideanSpace ℝ (Fin (l + 1))) : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ :=
  stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank x + D.levelScale p w x • (D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z)

lemma levelChartPoint_apply_of_lt (hz' : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width) (x : EuclideanSpace ℝ (Fin (l + 1))) {i : Fin _} (hi : (i : ℕ) < l + 1) :
    D.levelChartPoint p w z x i = x ⟨i, hi⟩ := by
  simp only [levelChartPoint, Pi.add_apply, Pi.smul_apply, stableCoordEmbedding_apply_of_lt (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank x hi, hz'.2.1 i hi, smul_eq_mul, mul_zero,
    add_zero]

lemma levelChartPoint_apply_of_le (x : EuclideanSpace ℝ (Fin (l + 1))) {i : Fin _} (hi : l + 1 ≤ (i : ℕ)) :
    D.levelChartPoint p w z x i = D.levelScale p w x * (D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z) i := by
  simp only [levelChartPoint, Pi.add_apply, Pi.smul_apply, stableCoordEmbedding_apply_of_le (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank x hi, smul_eq_mul, zero_add]

lemma leadingCoords_levelChartPoint (hz' : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width) (x : EuclideanSpace ℝ (Fin (l + 1))) : D.leadingCoords (D.levelChartPoint p w z x) = x := by
  ext j
  dsimp only [IndexWindowData.leadingCoords, PiLp.toLp_apply]
  have hj : ((Fin.castLE (by have := D.index_add_succ_eq_finrank; omega) j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) : ℕ) < l + 1 := by
    rw [Fin.val_castLE]; exact j.2
  rw [D.levelChartPoint_apply_of_lt p w z hz' x hj]
  have : (⟨((Fin.castLE (by have := D.index_add_succ_eq_finrank; omega) j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) : ℕ), hj⟩ : Fin (l + 1)) = j :=
    Fin.ext (by simp [Fin.val_castLE])
  exact congrArg (fun k : Fin (l + 1) => WithLp.ofLp x k) this

omit p w z in
lemma normalFormQuadratic_eq_neg_sumSqBelow_add_sumSqFrom (y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) :
    CriticalValueRearrangement.normalFormQuadratic (l + 1) y = -sumSqBelow (l + 1) y + sumSqFrom (l + 1) y := by
  rw [CriticalValueRearrangement.normalFormQuadratic_eq_weightedSumSq, neg_sumSqBelow_add_sumSqFrom (k := l + 1)]
  rfl

lemma sumSqBelow_levelChartPoint (hz' : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width) (x : EuclideanSpace ℝ (Fin (l + 1))) :
    sumSqBelow (l + 1) (D.levelChartPoint p w z x) = ‖x‖ ^ 2 := by
  have hx : sumSqBelow (l + 1) (D.levelChartPoint p w z x) = sumSqBelow (l + 1) (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank x) := by
    unfold sumSqBelow; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [D.levelChartPoint_apply_of_lt p w z hz' x hi, stableCoordEmbedding_apply_of_lt (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank x hi]
    · rfl
  rw [hx, stableCoordEmbedding_eq_extendByZero, sumSqBelow_extendByZero (by have := D.index_add_succ_eq_finrank; omega), EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma sumSqFrom_levelChartPoint (hz' : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width) (x : EuclideanSpace ℝ (Fin (l + 1))) :
    sumSqFrom (l + 1) (D.levelChartPoint p w z x) = D.levelScale p w x ^ 2 * w.width := by
  have h0 : sumSqBelow (l + 1) ((D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z)) = 0 := by
    unfold sumSqBelow; refine Finset.sum_eq_zero fun i _ => ?_; split_ifs with hi
    · rw [hz'.2.1 i hi]; ring
    · rfl
  have hη : sumSqFrom (l + 1) ((D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z)) = w.width := by
    have := sumSq_eq_sumSqBelow_add_sumSqFrom (l + 1) ((D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z)); rw [hz'.2.2, h0, zero_add] at this; exact this.symm
  rw [← hη]
  unfold sumSqFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · ring
  · rw [D.levelChartPoint_apply_of_le p w z x (not_lt.1 hi)]; ring

lemma normalFormQuadratic_levelChartPoint (hz' : D.unstableSphereFoot p w z ∈ D.unstableSphere p w.width) (x : EuclideanSpace ℝ (Fin (l + 1))) :
    CriticalValueRearrangement.normalFormQuadratic (l + 1) (D.levelChartPoint p w z x) = w.width := by
  rw [normalFormQuadratic_eq_neg_sumSqBelow_add_sumSqFrom, D.sumSqBelow_levelChartPoint p w z hz', D.sumSqFrom_levelChartPoint p w z hz', D.levelScale_sq p w]
  have := w.width_pos
  field_simp
  ring

lemma contDiff_levelChartPoint : ContDiff ℝ ∞ (D.levelChartPoint p w z) :=
  (stableCoordEmbedding (l + 1) (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank).contDiff.add ((D.contDiff_levelScale p w).smul contDiff_const)

lemma levelChartPoint_zero : D.levelChartPoint p w z 0 = (D.unstableAdaptedChart p).chart (D.unstableSphereFoot p w z) := by simp [levelChartPoint, levelScale_zero]

end

section

variable (z : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel})) (hz : z.1 ∈ D.unstableSphereFlowOut p w.width)

def goodParameterSet : Set (EuclideanSpace ℝ (Fin (l + 1))) :=
  D.levelChartPoint p w z ⁻¹' ((D.unstableAdaptedChart p).chart.target ∩ (D.unstableAdaptedChart p).chart.symm ⁻¹' D.gradientSlabData.orbitsMeetingLevel D.upperLevel)

lemma isOpen_goodParameterSet : IsOpen (D.goodParameterSet p w z) :=
  ((D.unstableAdaptedChart p).chart.continuousOn_symm.isOpen_inter_preimage (D.unstableAdaptedChart p).chart.open_target (D.regularInteriorLevel_upperLevel).isOpen_orbitsMeetingLevel).preimage
    (D.contDiff_levelChartPoint p w z).continuous

include hz in
lemma zero_mem_goodParameterSet : (0 : EuclideanSpace ℝ (Fin (l + 1))) ∈ D.goodParameterSet p w z := by
  have hσ := D.unstableSphereFoot_mem_unstableSphere p w z hz
  refine ⟨by rw [D.levelChartPoint_zero]; exact (D.unstableAdaptedChart p).chart.map_source hσ.1, ?_⟩
  show (D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w z 0) ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel
  rw [D.levelChartPoint_zero, (D.unstableAdaptedChart p).chart.left_inv hσ.1]
  exact D.unstableSphere_subset_orbitsMeetingWindowLevel p w hσ

def levelSectionPoint (x : EuclideanSpace ℝ (Fin (l + 1))) : ManifoldInterior n C.total := (D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w z x)

include hz in
lemma heightFunction_levelSectionPoint {x : EuclideanSpace ℝ (Fin (l + 1))} (hx : x ∈ D.goodParameterSet p w z) : D.gradientSlabData.heightFunction (D.levelSectionPoint p w z x) = D.sphereLevel p w := by
  unfold levelSectionPoint sphereLevel NondegenerateHeightFunction.CocoreData.sphereLevel
  rw [(D.unstableAdaptedChart p).eq_add_normalFormQuadratic _ ((D.unstableAdaptedChart p).chart.map_target hx.1), (D.unstableAdaptedChart p).chart.right_inv hx.1, D.normalFormQuadratic_levelChartPoint p w z (D.unstableSphereFoot_mem_unstableSphere p w z hz)]

def upperLevelSection (x : EuclideanSpace ℝ (Fin (l + 1))) : ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) := by
  classical
  exact if h : x ∈ D.goodParameterSet p w z then ⟨D.gradientSlabData.levelProjection D.upperLevel (D.levelSectionPoint p w z x), D.gradientSlabData.heightFunction_levelProjection h.2⟩ else z

lemma coe_upperLevelSection_of_mem {x : EuclideanSpace ℝ (Fin (l + 1))} (hx : x ∈ D.goodParameterSet p w z) :
    (D.upperLevelSection p w z x).1 = D.gradientSlabData.levelProjection D.upperLevel (D.levelSectionPoint p w z x) := by
  classical
  unfold upperLevelSection; rw [dif_pos hx]

include hz in
lemma upperLevelSection_zero : D.upperLevelSection p w z 0 = z := by
  apply Subtype.ext
  rw [D.coe_upperLevelSection_of_mem p w z (D.zero_mem_goodParameterSet p w z hz), levelSectionPoint, D.levelChartPoint_zero, (D.unstableAdaptedChart p).chart.left_inv (D.unstableSphereFoot_mem_unstableSphere p w z hz).1]
  exact D.levelProjection_unstableSphereFoot p w z hz

include hz in
theorem sphereLevelCoord_upperLevelSection {x : EuclideanSpace ℝ (Fin (l + 1))} (hx : x ∈ D.goodParameterSet p w z) : D.sphereLevelCoord p w (D.upperLevelSection p w z x) = x := by
  unfold sphereLevelCoord
  rw [D.coe_upperLevelSection_of_mem p w z hx]
  have hF := D.heightFunction_levelSectionPoint p w z hz hx
  have hSatℓ : D.levelSectionPoint p w z x ∈ D.gradientSlabData.orbitsMeetingLevel (D.sphereLevel p w) := ⟨0, by rw [D.gradientSlabData.cutoffFlow_zero]; exact hF⟩
  rw [show D.gradientSlabData.levelProjection D.upperLevel (D.levelSectionPoint p w z x) = D.gradientSlabData.cutoffFlow (D.gradientSlabData.crossingTime D.upperLevel (D.levelSectionPoint p w z x)) (D.levelSectionPoint p w z x) from rfl,
    (D.regularInteriorLevel_sphereLevel p w).levelProjection_flow hSatℓ, (D.regularInteriorLevel_sphereLevel p w).levelProjection_eq_self hF, levelSectionPoint, (D.unstableAdaptedChart p).chart.right_inv hx.1]
  exact D.leadingCoords_levelChartPoint p w z (D.unstableSphereFoot_mem_unstableSphere p w z hz) x

include hz in
theorem contMDiffAt_upperLevelSection : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) ∞ (D.upperLevelSection p w z) 0 := by
  rw [RegularValuePreimage.contMDiffAt_iff_comp_subtype_val le_rfl]
  have hev : (Subtype.val ∘ D.upperLevelSection p w z) =ᶠ[𝓝 0] fun x => D.gradientSlabData.levelProjection D.upperLevel ((D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w z x)) := by
    filter_upwards [(D.isOpen_goodParameterSet p w z).mem_nhds (D.zero_mem_goodParameterSet p w z hz)] with x hx
    exact D.coe_upperLevelSection_of_mem p w z hx
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have h0 := D.zero_mem_goodParameterSet p w z hz
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))
      𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) ∞ (D.levelChartPoint p w z) 0 :=
    (D.contDiff_levelChartPoint p w z).contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) (𝓡 (n + 1)) ∞
      (D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w z 0) :=
    (D.unstableAdaptedChart p).contMDiffOn_symm.contMDiffAt ((D.unstableAdaptedChart p).chart.open_target.mem_nhds h0.1)
  have h3 : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (D.gradientSlabData.levelProjection D.upperLevel) ((D.unstableAdaptedChart p).chart.symm (D.levelChartPoint p w z 0)) :=
    (D.regularInteriorLevel_upperLevel).contMDiffOn_levelProjection.contMDiffAt ((D.regularInteriorLevel_upperLevel).isOpen_orbitsMeetingLevel.mem_nhds h0.2)
  exact h3.comp 0 (h2.comp 0 h1)

include hz in
theorem mfderiv_sphereLevelCoord_surjective :
    Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z) := by
  have hzN : z.1 ∈ D.upperFlowBox p w := D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w hz
  have hL := (D.contMDiffAt_sphereLevelCoord p w z hzN).mdifferentiableAt (by simp)
  have hS := (D.contMDiffAt_upperLevelSection p w z hz).mdifferentiableAt (by simp)
  rw [← D.upperLevelSection_zero p w z hz] at hL
  have hcomp := hL.hasMFDerivAt.comp 0 hS.hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w ∘ D.upperLevelSection p w z) 0
      (ContinuousLinearMap.id ℝ _) := by
    refine (hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))) 0).congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_goodParameterSet p w z).mem_nhds (D.zero_mem_goodParameterSet p w z hz)] with x hx
    exact D.sphereLevelCoord_upperLevelSection p w z hz hx
  have heq := hcomp.mfderiv.symm.trans hid.mfderiv
  rw [D.upperLevelSection_zero p w z hz] at heq
  have hsurj : Function.Surjective
      ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) z).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 n) (D.upperLevelSection p w z) 0)) := by
    rw [heq]; exact Function.surjective_id
  intro t
  obtain ⟨s, hs⟩ := hsurj t
  exact ⟨_, hs⟩

end

section

lemma sphereLevelCoord_unstableSphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) : D.sphereLevelCoord p w (D.sphereToLevelSet p u) = 0 := by
  rw [← D.flowBoxCoord_val_eq_sphereLevelCoord p w]
  have hA := D.criticalPointBelowLevel_unstableSphere_mem_ascendingPiece p w u
  exact (D.flowBoxCoord_eq_zero_iff p w (D.ascendingPiece_subset_flowBox p w hA) (le_of_eq (D.sphereToLevelSet p u).2)).2 hA

lemma mfderiv_sphereLevelCoord_comp_mfderiv_unstableSphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (hz : (D.sphereToLevelSet p u).1 ∈ D.unstableSphereFlowOut p w.width) :
    (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.sphereToLevelSet p u)).comp
      (mfderiv (𝓡 D.unstableSphereDim) (𝓡 n) (D.sphereToLevelSet p) u) = 0 := by
  have hL := (D.contMDiffAt_sphereLevelCoord p w (D.sphereToLevelSet p u) (D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w hz)).mdifferentiableAt (by simp)
  have hR := (((D.criticalPointBelowLevel p).contMDiff_unstableSphere (Ψ := D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p)).contMDiffAt (x := u)).mdifferentiableAt (by simp)
  have hcomp := hL.hasMFDerivAt.comp u hR.hasMFDerivAt
  have hfun : D.sphereLevelCoord p w ∘ D.sphereToLevelSet p = fun _ => (0 : EuclideanSpace ℝ (Fin (l + 1))) := funext fun u => D.sphereLevelCoord_unstableSphere p w u
  rw [hfun] at hcomp
  exact hasMFDerivAt_unique hcomp (hasMFDerivAt_const _ _)

lemma unstableSphere_mem_unstableSphereFlowOut (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) : (D.sphereToLevelSet p u).1 ∈ D.unstableSphereFlowOut p w.width := by
  rcases D.criticalPointBelowLevel_unstableSphere_mem_ascendingPiece p w u with h | h
  · exact absurd (D.heightFunction_mem_of_mem_chartCocore p w h).2 (by rw [show D.gradientSlabData.heightFunction (D.sphereToLevelSet p u).1 = D.upperLevel from (D.sphereToLevelSet p u).2]; exact not_le.2 (D.sphereLevel_lt_upperLevel p w))
  · exact h

theorem mfderiv_sphereLevelCoord_comp_stableSphere_surjective (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (x : Sphere l)
    (hux : D.sphereToLevelSet p u = D.stableSphere q x) :
    Function.Surjective ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp
      (mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x)) := by
  intro t
  have hz : (D.stableSphere q x).1 ∈ D.unstableSphereFlowOut p w.width := hux ▸ D.unstableSphere_mem_unstableSphereFlowOut p w u
  obtain ⟨ξ, hξ⟩ := D.mfderiv_sphereLevelCoord_surjective p w (D.stableSphere q x) hz t
  have h := Submodule.eq_top_iff'.1 (D.isTransverse_unstableSphere_stableSphere p q u x hux)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h ξ)
  obtain ⟨α, hα⟩ := LinearMap.mem_range.1 ha
  obtain ⟨β, hβ⟩ := LinearMap.mem_range.1 hb
  refine ⟨β, ?_⟩
  have hRS := D.mfderiv_sphereLevelCoord_comp_mfderiv_unstableSphere p w u (D.unstableSphere_mem_unstableSphereFlowOut p w u)
  have h0' : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.sphereToLevelSet p u) (mfderiv (𝓡 D.unstableSphereDim) (𝓡 n) (D.sphereToLevelSet p) u α) = 0 := by
    have := congrArg (fun f : TangentSpace (𝓡 D.unstableSphereDim) u →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) => f α) hRS
    simp only [zero_apply] at this
    exact this
  have h0 : mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x) a = 0 := by
    rw [← hα]; rw [hux] at h0'; exact h0'
  calc (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp (mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x) β
        = mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x) b := by
          rw [ContinuousLinearMap.comp_apply, ← hβ]; rfl
    _ = mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x) a +
          mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x) b := by rw [h0, zero_add]
    _ = mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x) ξ := by rw [← map_add, hab]
    _ = t := hξ

theorem exists_hasFDerivAt_localFlowBoxCoord_equiv (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    ∃ L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1)),
      HasFDerivAt (D.localFlowBoxCoord p w q x₀) (L : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)))
        ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) := by
  set e := chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀
  have hxs := D.mem_chartAt_source p q i hx₀
  have hd := D.hasFDerivAt_localFlowBoxCoord_of_mem_hitSet p w q i hx₀
  set Lf := fderiv ℝ (D.localFlowBoxCoord p w q x₀) (e i.1)
  obtain ⟨⟨u, x⟩, hc, hxi⟩ := i.2
  have hxi' : (i : Sphere l) = x := hxi.symm
  rw [hxi'] at hd hxs ⊢
  have hzA : (D.stableSphere q x).1 ∈ D.unstableSphereFlowOut p w.width := hc ▸ D.unstableSphere_mem_unstableSphereFlowOut p w u
  have hLC := (D.contMDiffAt_sphereLevelCoord p w (D.stableSphere q x) (D.mem_upperFlowBox_of_mem_unstableSphereFlowOut p w hzA)).mdifferentiableAt (by simp)
  have hLS := (((D.criticalPointAboveLevel q).contMDiff_stableSphere (Ψ' := D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)).contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hE : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) e.symm (e x) :=
    ((contMDiffOn_chart_symm (I := 𝓡 (l + 1)) (n := ∞)).contMDiffAt (e.open_target.mem_nhds (e.map_source hxs))).mdifferentiableAt
      (by simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)))
      (D.sphereLevelCoord p w ∘ D.stableSphere q ∘ e.symm) (e x)
      ((mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp
        ((mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) e.symm (e x)))) := by
    have h1 := hE.hasMFDerivAt
    rw [← e.left_inv hxs] at hLS hLC
    have h2 := hLS.hasMFDerivAt.comp (e x) h1
    have h3 := hLC.hasMFDerivAt.comp (e x) h2
    rw [e.left_inv hxs] at h3
    exact h3
  have hgerm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.localFlowBoxCoord p w q x₀) (e x) Lf :=
    hd.hasMFDerivAt
  rw [D.localFlowBoxCoord_eq p w q x₀] at hgerm
  have hLf : Lf = (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (D.sphereLevelCoord p w) (D.stableSphere q x)).comp
      ((mfderiv (𝓡 (l + 1)) (𝓡 n) (D.stableSphere q) x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) (𝓡 (l + 1)) e.symm (e x))) :=
    (hasMFDerivAt_unique hgerm hcomp :)
  have hsurj : Function.Surjective Lf := by
    rw [hLf]
    intro t
    obtain ⟨β, hβ⟩ := D.mfderiv_sphereLevelCoord_comp_stableSphere_surjective p w q u x hc t
    obtain ⟨v, hv⟩ := (mdifferentiable_chart (I := 𝓡 (l + 1)) x₀).symm.mfderiv_surjective (e.map_source hxs) β
    refine ⟨v, ?_⟩
    subst hv
    exact hβ
  have hbij : Function.Bijective Lf :=
    ⟨(LinearMap.injective_iff_surjective (f := (Lf : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1))))).2 hsurj, hsurj⟩
  refine ⟨ContinuousLinearEquiv.ofBijective Lf ?_ ?_, ?_⟩
  · exact LinearMap.ker_eq_bot.2 hbij.1
  · exact LinearMap.range_eq_top.2 hbij.2
  · rw [ContinuousLinearEquiv.coe_ofBijective]; exact hd

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
