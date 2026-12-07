import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DescendingDiscData
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexWindowData

noncomputable section

open Set Function Filter Topology Metric CategoryTheory
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ}
  (D : IndexWindowData T ξ lam0)

namespace IndexWindowData

lemma heightFunction_toInterior_eq (p : T.CriticalPointOfIndex lam0) : D.gradientSlabData.heightFunction p.toInterior = T.toFun p.1 := by
  have h := congrFun D.heightFunction_eq p.toInterior; simpa using h

lemma toFun_lt_upperLevel (p : T.CriticalPointOfIndex lam0) : T.toFun p.1 < D.upperLevel := D.toFun_lt_upperLevel_of_index_eq p.mem_criticalSet p.index_eq

def toDiscFamily : T.DescendingDiscData lam0 where
  slabData := D.gradientSlabData
  heightFunction_eq := D.heightFunction_eq
  topLevel := D.upperLevel
  lt_topLevel := D.toFun_lt_upperLevel
  adaptedChart := D.unstableAdaptedChart
  radius := D.unstableChartRadius
  radius_pos p := (D.unstableSphereRadii p).radius_pos.trans (D.unstableSphereRadii p).radius_lt_chartRadius
  closedBall_subset_target p := (D.unstableSphereRadii p).closedBall_subset_target

structure LowerRegularLevel where
  level : ℝ
  level_pos : 0 < level
  regularInteriorLevel : D.gradientSlabData.RegularInteriorLevel level
  lower_add_two_mul_margin_le : D.gradientSlabData.lower + 2 * D.gradientSlabData.margin ≤ level
  level_lt_criticalValue : ∀ p : T.CriticalPointOfIndex lam0, level < T.toFun p.1
  lowerLevel_le : D.lowerLevel ≤ level

include D in
lemma index_eq_of_lowerLevel_le_of_lt_toFun {z : C.total} (hz : z ∈ T.criticalSet) (ha : D.lowerLevel ≤ T.toFun z) {p : T.CriticalPointOfIndex lam0} (h : T.toFun z < T.toFun p.1) :
    T.index z hz = lam0 := by
  by_contra hne
  have h1 : lam0 ≤ T.index z hz := D.le_index_of_lowerLevel_le hz ha
  have h2 : lam0 < T.index z hz := lt_of_le_of_ne h1 (Ne.symm hne)
  have := D.criticalValue_lt_of_index_lt p.1 p.mem_criticalSet z hz (by rw [p.index_eq]; exact h2)
  linarith

lemma eq_negativeIndex_secondDeriv (p : T.CriticalPointOfIndex lam0) : lam0 = negativeIndex (secondDeriv (𝓡 (n + 1)) D.gradientSlabData.heightFunction p.toInterior) := by
  rw [D.heightFunction_eq]; exact p.index_eq.symm

theorem criticalPointAboveLevel_lowerRegularLevel (L : D.LowerRegularLevel) (p : T.CriticalPointOfIndex lam0) : D.gradientSlabData.CriticalPointAboveLevel p.toInterior L.level := by
  have hpm := (D.criticalPointBelowLevel p).value_mem_Ioo
  refine GradientSlabData.criticalPointAboveLevel_of_forall_criticalPointBelowLevel (D.criticalPointBelowLevel p).isCriticalPoint hpm ?_ L.lower_add_two_mul_margin_le L.regularInteriorLevel.not_isCriticalPoint (D.criticalPointBelowLevel p).value_lt_level ?_
  · rw [D.heightFunction_toInterior_eq]; exact L.level_lt_criticalValue p
  · intro c hc hcI
    have hc' : (c : C.total) ∈ T.criticalSet := by
      have h := hc; rw [D.heightFunction_eq] at h; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet c).1 h
    have hFc : D.gradientSlabData.heightFunction c = T.toFun c.1 := by have h := congrFun D.heightFunction_eq c; simpa using h
    have hlt : T.toFun c.1 < T.toFun p.1 := by rw [← hFc, ← D.heightFunction_toInterior_eq]; exact hcI.2
    have hidx : T.index c.1 hc' = lam0 := D.index_eq_of_lowerLevel_le_of_lt_toFun hc' (by rw [← hFc]; exact L.lowerLevel_le.trans hcI.1.le) hlt
    have := D.criticalPointBelowLevel ⟨c.1, hc', hidx⟩
    exact this

lemma index_eq_of_lowerLevel_le_of_le_upperLevel {z : C.total} (hz : z ∈ T.criticalSet) (ha : D.lowerLevel ≤ T.toFun z) (h : T.toFun z ≤ D.upperLevel) : T.index z hz = lam0 :=
  D.index_eq_of_mem_Icc hz ⟨ha, h⟩

def LowerRegularLevel.toCollarLevel {D : IndexWindowData T ξ lam0} (L : D.LowerRegularLevel) : D.toDiscFamily.CollarLevel where
  value := L.level
  value_pos := L.level_pos
  regularInteriorLevel := L.regularInteriorLevel
  lower_add_two_mul_margin_le := L.lower_add_two_mul_margin_le
  value_lt_criticalValue := L.level_lt_criticalValue
  le_topLevel := by obtain ⟨p⟩ := D.nonempty_criticalPointOfIndex; exact ((L.level_lt_criticalValue p).trans (D.toFun_lt_upperLevel p)).le
  index_eq_of_mem_Icc z hz h1 h := D.index_eq_of_lowerLevel_le_of_le_upperLevel hz (L.lowerLevel_le.trans h1) h
  criticalPointAboveLevel p := D.criticalPointAboveLevel_lowerRegularLevel L p

structure NextIndexUpperLevel where
  level : ℝ
  upperLevel_le : D.upperLevel ≤ level
  criticalValue_lt : ∀ q : T.CriticalPointOfIndex (lam0 + 1), T.toFun q.1 < level
  lt_criticalValue_of_index_ge : ∀ z (hz : z ∈ T.criticalSet), lam0 + 2 ≤ T.index z hz → level < T.toFun z

def nextIndexDescendingDiscData (U : D.NextIndexUpperLevel) : T.DescendingDiscData (lam0 + 1) where
  slabData := D.gradientSlabData
  heightFunction_eq := D.heightFunction_eq
  topLevel := U.level
  lt_topLevel := U.criticalValue_lt
  adaptedChart := D.stableAdaptedChart
  radius := D.stableChartRadius
  radius_pos q := (D.stableSphereRadii q).radius_pos.trans (D.stableSphereRadii q).radius_lt_chartRadius
  closedBall_subset_target q := (D.stableSphereRadii q).closedBall_subset_target

def nextIndexCollarLevel (U : D.NextIndexUpperLevel) : (D.nextIndexDescendingDiscData U).CollarLevel where
  value := D.upperLevel
  value_pos := by obtain ⟨p⟩ := D.nonempty_criticalPointOfIndex; exact (T.toFun_pos_of_mem_criticalSet p.mem_criticalSet).trans (D.toFun_lt_upperLevel p)
  regularInteriorLevel := by
    obtain ⟨p⟩ := D.nonempty_criticalPointOfIndex
    have h1 := (D.criticalPointBelowLevel p).value_mem_Ioo.1; have h2 := (D.criticalPointBelowLevel p).value_lt_level; have h3 := D.gradientSlabData.margin_pos
    exact show D.gradientSlabData.RegularInteriorLevel D.upperLevel from ⟨⟨by linarith, (D.criticalPointBelowLevel p).level_lt_upper_sub_margin⟩, (D.criticalPointBelowLevel p).not_isCriticalPoint_of_eq_level⟩
  lower_add_two_mul_margin_le := by
    obtain ⟨p⟩ := D.nonempty_criticalPointOfIndex
    have h1 := (D.criticalPointBelowLevel p).value_mem_Ioo.1; have h2 := (D.criticalPointBelowLevel p).value_lt_level
    show D.gradientSlabData.lower + 2 * D.gradientSlabData.margin ≤ D.upperLevel; linarith
  value_lt_criticalValue q := D.upperLevel_lt_toFun_of_index_gt q.mem_criticalSet (by rw [q.index_eq]; omega)
  le_topLevel := U.upperLevel_le
  index_eq_of_mem_Icc z hz h1 h2 := by
    have h0 : lam0 ≤ T.index z hz := D.le_index_of_lowerLevel_le hz (D.lowerLevel_lt_upperLevel.le.trans h1)
    have hne : T.index z hz ≠ lam0 := fun h => absurd h1 (not_le.2 (D.toFun_lt_upperLevel_of_index_eq hz h))
    have hlt : T.index z hz < lam0 + 2 := by
      by_contra h; exact absurd h2 (not_le.2 (U.lt_criticalValue_of_index_ge z hz (not_lt.1 h)))
    omega
  criticalPointAboveLevel q := D.criticalPointAboveLevel q

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
