import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexWindowData
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ReversedHeightFunction

open scoped Manifold Topology ContDiff
open Set Function
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{u} n}

open NondegenerateHeightFunction

structure HandleDecompositionData (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)) where
  gradientSlabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  heightFunction_eq : gradientSlabData.heightFunction = T.toFun ∘ Subtype.val
  vectorField_eq : gradientSlabData.vectorField = ξ.vectorField
  regularLevel : ℕ → ℝ
  regularLevel_strictMonoOn : StrictMonoOn regularLevel (Set.Iic (n + 2))
  regularLevel_pos : ∀ k, k ≤ n + 2 → 0 < regularLevel k
  regularLevel_lt_one : ∀ k, k ≤ n + 2 → regularLevel k < 1
  isRegularValue_regularLevel : ∀ k, k ≤ n + 2 → RegularValuePreimage.IsRegularValue n gradientSlabData.heightFunction (regularLevel k)
  regularLevel_mem_Icc : ∀ k, k ≤ n + 2 → regularLevel k ∈ Icc (gradientSlabData.lower + 2 * gradientSlabData.margin) (gradientSlabData.upper - 2 * gradientSlabData.margin)
  criticalValue_between_regularLevels : ∀ z (hz : z ∈ T.criticalSet), regularLevel (T.index z hz) < T.toFun z ∧ T.toFun z < regularLevel (T.index z hz + 1)
  criticalValue_lt_of_index_lt : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z'
  rightSphereDim : ℕ → ℕ
  index_add_rightSphereDim_succ_eq_finrank : ∀ k, k ≤ n → k + (rightSphereDim k + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  index_succ_add_rightSphereDim_eq_finrank : ∀ k, k ≤ n → (k + 1) + rightSphereDim k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  rightSphereDim_add_index : ∀ k, k ≤ n → rightSphereDim k + k = n
  adaptedChart : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), gradientSlabData.AdaptedChart p.toInterior k
  chartRadius : ∀ {k : ℕ}, T.CriticalPointOfIndex k → ℝ
  radiusTolerance : ∀ {k : ℕ}, T.CriticalPointOfIndex k → ℝ
  criticalPointBelowLevel_succ : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), gradientSlabData.CriticalPointBelowLevel p.toInterior (regularLevel (k + 1))
  criticalPointAboveLevel : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), gradientSlabData.CriticalPointAboveLevel p.toInterior (regularLevel k)
  unstableSphereRadii_succ : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (adaptedChart p).UnstableSphereRadii (regularLevel (k + 1)) (chartRadius p) (radiusTolerance p)
  stableSphereRadii : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (adaptedChart p).StableSphereRadii (regularLevel k) (chartRadius p) (radiusTolerance p)
  isTransverse_unstableSphere_stableSphere : ∀ (k : ℕ) (hkn : k ≤ n) (p : T.CriticalPointOfIndex k) (q : T.CriticalPointOfIndex (k + 1)),
    haveI := isRegularValue_regularLevel (k + 1) (by omega)
    IsTransverse (𝓡 (rightSphereDim k)) (𝓡 k) (𝓡 n) ((criticalPointBelowLevel_succ p).unstableSphere (adaptedChart p) (index_add_rightSphereDim_succ_eq_finrank k hkn) (unstableSphereRadii_succ p))
      ((criticalPointAboveLevel q).stableSphere (adaptedChart q) (index_succ_add_rightSphereDim_eq_finrank k hkn) (stableSphereRadii q))

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total)}
  (D : HandleDecompositionData T ξ oW)

lemma regularLevel_lt_regularLevel {k l : ℕ} (h : k < l) (hl : l ≤ n + 2) : D.regularLevel k < D.regularLevel l := D.regularLevel_strictMonoOn (show k ≤ n + 2 by omega) hl h

lemma regularLevel_le_regularLevel {k l : ℕ} (h : k ≤ l) (hl : l ≤ n + 2) : D.regularLevel k ≤ D.regularLevel l :=
  D.regularLevel_strictMonoOn.monotoneOn (show k ≤ n + 2 by omega) hl h

lemma toFun_ne_regularLevel_of_mem_criticalSet {z : C.total} (hz : z ∈ T.criticalSet) {j : ℕ} (hj : j ≤ n + 2) : T.toFun z ≠ D.regularLevel j := by
  intro h
  obtain ⟨h1, h2⟩ := D.criticalValue_between_regularLevels z hz
  have hi := T.index_le z hz
  rw [h] at h1 h2
  have a1 : T.index z hz < j := by
    by_contra hle; exact absurd (D.regularLevel_le_regularLevel (not_lt.1 hle) (by omega)) (not_le.2 h1)
  have a2 : j < T.index z hz + 1 := by
    by_contra hle; exact absurd (D.regularLevel_le_regularLevel (not_lt.1 hle) (by omega)) (not_le.2 h2)
  omega

lemma regularLevel_isRegular (k : ℕ) (hk : k ≤ n + 2) : D.gradientSlabData.RegularInteriorLevel (D.regularLevel k) := by
  refine ⟨⟨by linarith [(D.regularLevel_mem_Icc k hk).1, D.gradientSlabData.margin_pos], by linarith [(D.regularLevel_mem_Icc k hk).2, D.gradientSlabData.margin_pos]⟩, fun z hFz hz => ?_⟩
  have hzc : (z : C.total) ∈ T.criticalSet := by have h := hz; rw [D.heightFunction_eq] at h; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet z).1 h
  have hFz' : D.gradientSlabData.heightFunction z = T.toFun z := by rw [D.heightFunction_eq]; rfl
  exact D.toFun_ne_regularLevel_of_mem_criticalSet hzc hk (by rw [← hFz']; exact hFz)

lemma isRegularValue_regularLevel_succ {k : ℕ} (hkn : k ≤ n) : RegularValuePreimage.IsRegularValue n D.gradientSlabData.heightFunction (D.regularLevel (k + 1)) := D.isRegularValue_regularLevel (k + 1) (by omega)

abbrev unstableSphere {k : ℕ} (hkn : k ≤ n) (p : T.CriticalPointOfIndex k) :=
  haveI := D.isRegularValue_regularLevel_succ hkn; (D.criticalPointBelowLevel_succ p).unstableSphere (D.adaptedChart p) (D.index_add_rightSphereDim_succ_eq_finrank k hkn) (D.unstableSphereRadii_succ p)

abbrev stableSphere {k : ℕ} (hkn : k ≤ n) (q : T.CriticalPointOfIndex (k + 1)) :=
  haveI := D.isRegularValue_regularLevel_succ hkn; (D.criticalPointAboveLevel q).stableSphere (D.adaptedChart q) (D.index_succ_add_rightSphereDim_eq_finrank k hkn) (D.stableSphereRadii q)

def intersectionMatrix (k : ℕ) (hkn : k ≤ n) : Matrix (T.CriticalPointOfIndex k) (T.CriticalPointOfIndex (k + 1)) ℤ := fun p q =>
  haveI := D.isRegularValue_regularLevel_succ hkn
  intersectionNumber (standardSphereOrientation (D.rightSphereDim k)) (standardSphereOrientation k) (D.gradientSlabData.gradientLevelOrientation oW (D.regularLevel (k + 1)))
    (D.unstableSphere hkn p) (D.stableSphere hkn q) (D.rightSphereDim_add_index k hkn)

def degreeSign (n k : ℕ) : ℤˣ := (-1) ^ (k * (n + 1 - k))

def boundaryMatrix (k : ℕ) : Matrix (T.CriticalPointOfIndex k) (T.CriticalPointOfIndex (k + 1)) ℤ := fun p q =>
  if hkn : k ≤ n then (degreeSign n k : ℤ) * ((D.adaptedChart p).orientationSign oW : ℤ) * D.intersectionMatrix k hkn p q else 0

def indexWindowData (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)] : IndexWindowData T ξ k where
  gradientSlabData := D.gradientSlabData
  heightFunction_eq := D.heightFunction_eq
  gradientSlabData_vectorField_eq := D.vectorField_eq
  lowerLevel := D.regularLevel k
  upperLevel := D.regularLevel (k + 1)
  instIsRegularValueLowerLevel := D.isRegularValue_regularLevel k (by omega)
  instIsRegularValueUpperLevel := D.isRegularValue_regularLevel (k + 1) (by omega)
  lowerLevel_pos := D.regularLevel_pos k (by omega)
  lowerLevel_lt_upperLevel := D.regularLevel_lt_regularLevel (Nat.lt_succ_self k) (by omega)
  criticalValue_separated_by_index z hz := by
    obtain ⟨h1, h2⟩ := D.criticalValue_between_regularLevels z hz
    have hidx := T.index_le z hz
    refine ⟨fun h => h2.trans_le (D.regularLevel_le_regularLevel h (by omega)), fun h => ⟨by rw [← h]; exact h1, by rw [← h]; exact h2⟩,
      fun h => lt_of_le_of_lt (D.regularLevel_le_regularLevel h (by omega)) h1⟩
  criticalValue_lt_of_index_lt := D.criticalValue_lt_of_index_lt
  nonempty_criticalPointOfIndex := ‹_›
  unstableSphereDim := D.rightSphereDim k
  index_add_succ_eq_finrank := D.index_add_rightSphereDim_succ_eq_finrank k hkn
  succ_index_add_eq_finrank := D.index_succ_add_rightSphereDim_eq_finrank k hkn
  unstableSphereDim_add_index_eq := D.rightSphereDim_add_index k hkn
  criticalPointBelowLevel := D.criticalPointBelowLevel_succ
  unstableAdaptedChart := D.adaptedChart
  unstableChartRadius := D.chartRadius
  unstableSphereRadius := D.radiusTolerance
  unstableSphereRadii := D.unstableSphereRadii_succ
  criticalPointAboveLevel := D.criticalPointAboveLevel
  stableAdaptedChart := D.adaptedChart
  stableChartRadius := D.chartRadius
  stableSphereRadius := D.radiusTolerance
  stableSphereRadii := D.stableSphereRadii
  isTransverse_unstableSphere_stableSphere := D.isTransverse_unstableSphere_stableSphere k hkn
  unstableSphereOrientation _ := standardSphereOrientation (D.rightSphereDim k)
  stableSphereOrientation _ := standardSphereOrientation k
  levelOrientation := haveI := D.isRegularValue_regularLevel_succ hkn; D.gradientSlabData.gradientLevelOrientation oW (D.regularLevel (k + 1))

@[simp] lemma indexWindowData_lowerLevel (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)] : (D.indexWindowData k hkn).lowerLevel = D.regularLevel k := rfl
@[simp] lemma indexWindowData_upperLevel (k : ℕ) (hkn : k ≤ n) [Nonempty (T.CriticalPointOfIndex k)] : (D.indexWindowData k hkn).upperLevel = D.regularLevel (k + 1) := rfl

end HandleDecompositionData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
