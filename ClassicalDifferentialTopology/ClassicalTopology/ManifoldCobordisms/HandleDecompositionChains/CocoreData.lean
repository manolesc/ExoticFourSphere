import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CriticalLayerBasis

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} (T : C.NondegenerateHeightFunction) (lam : ℕ)

structure NondegenerateHeightFunction.CocoreData where
  slabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  heightFunction_eq : slabData.heightFunction = T.toFun ∘ Subtype.val
  regularLevel : ℝ
  [instIsRegularValue : RegularValuePreimage.IsRegularValue n slabData.heightFunction regularLevel]
  criticalPoint : T.CriticalPointOfIndex lam
  coindexPred : ℕ
  index_add_coindex : lam + (coindexPred + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  flowBoxBelow : slabData.CriticalPointBelowLevel criticalPoint.toInterior regularLevel
  adaptedChart : slabData.AdaptedChart criticalPoint.toInterior lam
  chartRadius : ℝ
  innerRadius : ℝ
  unstableSphereRadii : adaptedChart.UnstableSphereRadii regularLevel chartRadius innerRadius

attribute [instance] NondegenerateHeightFunction.CocoreData.instIsRegularValue

variable {T} {lam}

namespace NondegenerateHeightFunction.CocoreData

variable (P : T.CocoreData lam)

lemma heightFunction_toInterior_eq : P.slabData.heightFunction P.criticalPoint.toInterior = T.toFun P.criticalPoint.1 := by
  have := congrFun P.heightFunction_eq P.criticalPoint.toInterior
  simpa using this

lemma index_eq_negativeIndex_secondDerivative : lam = negativeIndex (secondDeriv (𝓡 (n + 1)) P.slabData.heightFunction P.criticalPoint.toInterior) := by
  rw [P.heightFunction_eq]; exact P.criticalPoint.index_eq.symm

lemma regularInteriorLevel_regularLevel : P.slabData.RegularInteriorLevel P.regularLevel := P.flowBoxBelow.regularInteriorLevel

lemma toFun_criticalPoint_lt_regularLevel : T.toFun P.criticalPoint.1 < P.regularLevel := by
  rw [← P.heightFunction_toInterior_eq]; exact P.flowBoxBelow.value_lt_level

lemma heightFunction_eq_toFun (z : ↥(T.toFun ⁻¹' Iic P.regularLevel)) (h : z.1 ∈ (𝓡∂ (n + 1)).interior C.total) : P.slabData.heightFunction ⟨z.1, h⟩ = T.toFun z.1 := by
  have := congrFun P.heightFunction_eq ⟨z.1, h⟩
  simpa using this

structure BandWidth (a : ℝ) where
  halfWidth : ℝ
  halfWidth_pos : 0 < halfWidth
  sumSq_le_subset_target : {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ | sumSq y ≤ 2 * halfWidth} ⊆ P.adaptedChart.chart.target
  lower_lt_critValue_sub : a < T.toFun P.criticalPoint.1 - halfWidth
  criticalValue_add_lt_level : T.toFun P.criticalPoint.1 + halfWidth < P.regularLevel
  add_halfWidth_lt_one : T.toFun P.criticalPoint.1 + halfWidth < 1
  two_mul_lt_abs_sub_criticalValue : ∀ z ∈ T.criticalSet, z ≠ P.criticalPoint.1 → 2 * halfWidth < |T.toFun z - T.toFun P.criticalPoint.1|

structure CollarLevel where
  value : ℝ
  value_pos : 0 < value
  regularInteriorLevel : P.slabData.RegularInteriorLevel value
  lower_add_two_mul_margin_le : P.slabData.lower + 2 * P.slabData.margin ≤ value
  criticalPointAboveLevel : P.slabData.CriticalPointAboveLevel P.criticalPoint.toInterior value

namespace BandWidth

variable {P} {a : ℝ} (w : P.BandWidth a)

lemma eq_criticalPoint_of_mem_criticalSet (z : C.total) (hz : z ∈ T.criticalSet) (hfz : T.toFun z ∈ Icc (T.toFun P.criticalPoint.1 - w.halfWidth) (T.toFun P.criticalPoint.1 + w.halfWidth)) : z = P.criticalPoint.1 := by
  by_contra h
  have := w.two_mul_lt_abs_sub_criticalValue z hz h
  have hle : |T.toFun z - T.toFun P.criticalPoint.1| ≤ w.halfWidth := abs_sub_le_iff.2 ⟨by linarith [hfz.2], by linarith [hfz.1]⟩
  linarith [w.halfWidth_pos]

lemma eq_toInterior_of_isCriticalPoint (x : ManifoldInterior n C.total) (hx : IsCriticalPoint (𝓡 (n + 1)) P.slabData.heightFunction x)
    (hfx : P.slabData.heightFunction x ∈ Icc (P.slabData.heightFunction P.criticalPoint.toInterior - w.halfWidth) (P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth)) : x = P.criticalPoint.toInterior := by
  have hx' : (x : C.total) ∈ T.criticalSet := by
    rw [P.heightFunction_eq] at hx; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet x).1 hx
  have hFx : P.slabData.heightFunction x = T.toFun x.1 := by
    have := congrFun P.heightFunction_eq x
    simpa using this
  rw [P.heightFunction_toInterior_eq, hFx] at hfx
  exact Subtype.ext (w.eq_criticalPoint_of_mem_criticalSet x.1 hx' hfx)

lemma add_halfWidth_le_regularLevel : P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth ≤ P.regularLevel := by
  rw [P.heightFunction_toInterior_eq]; exact w.criticalValue_add_lt_level.le

end BandWidth

namespace BandWidth

variable {P} (L : P.CollarLevel) (w : P.BandWidth L.value)

lemma value_lt_sub_halfWidth : L.value < P.slabData.heightFunction P.criticalPoint.toInterior - w.halfWidth := by
  rw [P.heightFunction_toInterior_eq]; exact w.lower_lt_critValue_sub

def descendingDisc : C(ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam, ↥(T.toFun ⁻¹' Iic (P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth))) :=
  NondegenerateHeightFunction.descendingDiscMapToSublevel T P.adaptedChart P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target P.heightFunction_eq L.criticalPointAboveLevel L.regularInteriorLevel (w.value_lt_sub_halfWidth L)

lemma descendingDisc_mapsTo {s : ℝ} (hs : L.value ≤ s) :
    MapsTo (w.descendingDisc L) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.diskBoundary lam) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s)) := fun u hu => by
  show T.toFun (P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target L.value u.1).1 ≤ s
  have h := P.adaptedChart.heightFunction_descendingDisc_of_norm_eq_one P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target L.criticalPointAboveLevel (u := u.1) hu
  have hFx := congrFun P.heightFunction_eq (P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target L.value u.1)
  simp only [Function.comp] at hFx
  rw [← hFx, h]; exact hs

def discInSublevel (t : ℝ) (ht : P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth ≤ t) : C(ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam, ↥(T.toFun ⁻¹' Iic t)) :=
  (T.sublevelInclusion ht).comp (w.descendingDisc L)

@[simp] lemma discInSublevel_apply_coe (t : ℝ) (ht : P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth ≤ t) (u : ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam) :
    ((w.discInSublevel L t ht u : ↥(T.toFun ⁻¹' Iic t)) : C.total) = ((w.descendingDisc L u : ↥(T.toFun ⁻¹' Iic (P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth))) : C.total) := rfl

lemma discInSublevel_mapsTo (t : ℝ) (ht : P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth ≤ t) {s : ℝ} (hs : L.value ≤ s) :
    MapsTo (w.discInSublevel L t ht) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.diskBoundary lam) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic s)) :=
  fun _ hu => w.descendingDisc_mapsTo L hs hu

end BandWidth

end NondegenerateHeightFunction.CocoreData

namespace IndexWindowData

variable {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : IndexWindowData T ξ lam0)

@[reducible] def cocorePoint (p : T.CriticalPointOfIndex lam0) : T.CocoreData lam0 where
  slabData := D.gradientSlabData
  heightFunction_eq := D.heightFunction_eq
  regularLevel := D.upperLevel
  instIsRegularValue := D.instIsRegularValueUpperLevel
  criticalPoint := p
  coindexPred := D.unstableSphereDim
  index_add_coindex := D.index_add_succ_eq_finrank
  flowBoxBelow := D.criticalPointBelowLevel p
  adaptedChart := D.unstableAdaptedChart p
  chartRadius := D.unstableChartRadius p
  innerRadius := D.unstableSphereRadius p
  unstableSphereRadii := D.unstableSphereRadii p

@[reducible] def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.DescendingDiscData.BandWidth.toCocorePointWidth {D : IndexWindowData T ξ lam0} {a : ℝ} {p : T.CriticalPointOfIndex lam0}
    (w : D.toDiscFamily.BandWidth a p) : (D.cocorePoint p).BandWidth a :=
  ⟨w.width, w.width_pos, w.sumSq_le_subset_target, w.lt_sub_width, w.add_width_lt_topLevel, w.heightFunction_add_width_lt_one, w.two_mul_width_lt_abs_sub⟩

@[reducible] def _root_.ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.NondegenerateHeightFunction.DescendingDiscData.CollarLevel.toCollarLevel {D : IndexWindowData T ξ lam0} (L : D.toDiscFamily.CollarLevel) (p : T.CriticalPointOfIndex lam0) :
    (D.cocorePoint p).CollarLevel :=
  ⟨L.value, L.value_pos, L.regularInteriorLevel, L.lower_add_two_mul_margin_le, L.criticalPointAboveLevel p⟩

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
