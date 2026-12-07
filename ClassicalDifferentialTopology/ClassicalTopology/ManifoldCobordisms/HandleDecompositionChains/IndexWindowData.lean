import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.LowestIndexLayer

open scoped Manifold Topology ContDiff
open Set Function
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

variable {n : ℕ} {C : ManifoldTriad.{u} n}

open NondegenerateHeightFunction

structure IndexWindowData (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun) (lam0 : ℕ) where
  gradientSlabData : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)
  heightFunction_eq : gradientSlabData.heightFunction = T.toFun ∘ Subtype.val
  gradientSlabData_vectorField_eq : gradientSlabData.vectorField = ξ.vectorField
  lowerLevel : ℝ
  upperLevel : ℝ
  [instIsRegularValueLowerLevel : RegularValuePreimage.IsRegularValue n gradientSlabData.heightFunction lowerLevel]
  [instIsRegularValueUpperLevel : RegularValuePreimage.IsRegularValue n gradientSlabData.heightFunction upperLevel]
  lowerLevel_pos : 0 < lowerLevel
  lowerLevel_lt_upperLevel : lowerLevel < upperLevel
  criticalValue_separated_by_index : ∀ z (hz : z ∈ T.criticalSet), (T.index z hz < lam0 → T.toFun z < lowerLevel) ∧ (T.index z hz = lam0 → lowerLevel < T.toFun z ∧ T.toFun z < upperLevel) ∧
    (lam0 < T.index z hz → upperLevel < T.toFun z)
  criticalValue_lt_of_index_lt : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z'
  nonempty_criticalPointOfIndex : Nonempty (T.CriticalPointOfIndex lam0)
  unstableSphereDim : ℕ
  index_add_succ_eq_finrank : lam0 + (unstableSphereDim + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  succ_index_add_eq_finrank : (lam0 + 1) + unstableSphereDim = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  unstableSphereDim_add_index_eq : unstableSphereDim + lam0 = n
  criticalPointBelowLevel : ∀ p : T.CriticalPointOfIndex lam0, gradientSlabData.CriticalPointBelowLevel p.toInterior upperLevel
  unstableAdaptedChart : ∀ p : T.CriticalPointOfIndex lam0, gradientSlabData.AdaptedChart p.toInterior lam0
  unstableChartRadius : T.CriticalPointOfIndex lam0 → ℝ
  unstableSphereRadius : T.CriticalPointOfIndex lam0 → ℝ
  unstableSphereRadii : ∀ p, (unstableAdaptedChart p).UnstableSphereRadii upperLevel (unstableChartRadius p) (unstableSphereRadius p)
  criticalPointAboveLevel : ∀ q : T.CriticalPointOfIndex (lam0 + 1), gradientSlabData.CriticalPointAboveLevel q.toInterior upperLevel
  stableAdaptedChart : ∀ q : T.CriticalPointOfIndex (lam0 + 1), gradientSlabData.AdaptedChart q.toInterior (lam0 + 1)
  stableChartRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  stableSphereRadius : T.CriticalPointOfIndex (lam0 + 1) → ℝ
  stableSphereRadii : ∀ q, (stableAdaptedChart q).StableSphereRadii upperLevel (stableChartRadius q) (stableSphereRadius q)
  isTransverse_unstableSphere_stableSphere : ∀ p q, IsTransverse (𝓡 unstableSphereDim) (𝓡 lam0) (𝓡 n) ((criticalPointBelowLevel p).unstableSphere (unstableAdaptedChart p) index_add_succ_eq_finrank (unstableSphereRadii p))
    ((criticalPointAboveLevel q).stableSphere (stableAdaptedChart q) succ_index_add_eq_finrank (stableSphereRadii q))
  unstableSphereOrientation : T.CriticalPointOfIndex lam0 → ContinuousTangentOrientation unstableSphereDim (Metric.sphere (0 : EuclideanSpace ℝ (Fin (unstableSphereDim + 1))) 1)
  stableSphereOrientation : T.CriticalPointOfIndex (lam0 + 1) → ContinuousTangentOrientation lam0 (Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1)
  levelOrientation : ContinuousTangentOrientation n ↥(gradientSlabData.heightFunction ⁻¹' {upperLevel})

attribute [instance] IndexWindowData.instIsRegularValueLowerLevel IndexWindowData.instIsRegularValueUpperLevel

namespace IndexWindowData

variable {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : IndexWindowData T ξ lam0)

def intersectionMatrix : Matrix (T.CriticalPointOfIndex lam0) (T.CriticalPointOfIndex (lam0 + 1)) ℤ := fun p q =>
  intersectionNumber (D.unstableSphereOrientation p) (D.stableSphereOrientation q) D.levelOrientation ((D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p))
    ((D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)) D.unstableSphereDim_add_index_eq

lemma toFun_lt_upperLevel_of_index_eq {z : C.total} (hz : z ∈ T.criticalSet) (h : T.index z hz = lam0) : T.toFun z < D.upperLevel := ((D.criticalValue_separated_by_index z hz).2.1 h).2
lemma upperLevel_lt_toFun_of_index_gt {z : C.total} (hz : z ∈ T.criticalSet) (h : lam0 < T.index z hz) : D.upperLevel < T.toFun z := (D.criticalValue_separated_by_index z hz).2.2 h
lemma toFun_lt_lowerLevel_of_index_lt {z : C.total} (hz : z ∈ T.criticalSet) (h : T.index z hz < lam0) : T.toFun z < D.lowerLevel := (D.criticalValue_separated_by_index z hz).1 h

lemma le_index_of_lowerLevel_le {z : C.total} (hz : z ∈ T.criticalSet) (h : D.lowerLevel ≤ T.toFun z) : lam0 ≤ T.index z hz := by
  by_contra hlt
  exact absurd h (not_le.2 (D.toFun_lt_lowerLevel_of_index_lt hz (not_le.1 hlt)))

lemma index_eq_of_mem_Icc {z : C.total} (hz : z ∈ T.criticalSet) (h : T.toFun z ∈ Icc D.lowerLevel D.upperLevel) : T.index z hz = lam0 := by
  rcases lt_trichotomy (T.index z hz) lam0 with hlt | heq | hgt
  · exact absurd h.1 (not_le.2 (D.toFun_lt_lowerLevel_of_index_lt hz hlt))
  · exact heq
  · exact absurd h.2 (not_le.2 (D.upperLevel_lt_toFun_of_index_gt hz hgt))

end IndexWindowData

def LowestIndexLayer.toLevelWindow {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0)
    (a : ℝ) [RegularValuePreimage.IsRegularValue n D.interiorSetup.heightFunction a] (ha0 : 0 < a) (hab : a < D.level) (ha : ∀ z (_ : z ∈ T.criticalSet), a < T.toFun z) :
    IndexWindowData T ξ lam0 where
  gradientSlabData := D.interiorSetup
  heightFunction_eq := D.setup_fun_eq
  gradientSlabData_vectorField_eq := D.setup_field_eq
  lowerLevel := a
  upperLevel := D.level
  instIsRegularValueUpperLevel := D.isRegularValue_level
  lowerLevel_pos := ha0
  lowerLevel_lt_upperLevel := hab
  criticalValue_separated_by_index z hz := ⟨fun h => absurd (D.level_separates_lowest_index z hz).1 (not_le.2 h), fun h => ⟨ha z hz, (D.level_separates_lowest_index z hz).2.1 h⟩,
    fun h => (D.level_separates_lowest_index z hz).2.2 (Nat.ne_of_gt h)⟩
  criticalValue_lt_of_index_lt := D.value_lt_value_of_index_lt
  nonempty_criticalPointOfIndex := D.nonempty_critOfLowestIndex
  unstableSphereDim := D.unstableSphereDim
  index_add_succ_eq_finrank := D.lowestIndex_add_unstableSphereDim_succ_eq_finrank
  succ_index_add_eq_finrank := D.lowestIndex_succ_add_unstableSphereDim_eq_finrank
  unstableSphereDim_add_index_eq := D.unstableSphereDim_add_lowestIndex
  criticalPointBelowLevel := D.criticalPointBelowLevel
  unstableAdaptedChart := D.lowerIndexChart
  unstableChartRadius := D.lowerOuterRadius
  unstableSphereRadius := D.lowerInnerRadius
  unstableSphereRadii := D.unstableSphereRadii
  criticalPointAboveLevel := D.criticalPointAboveLevel
  stableAdaptedChart := D.upperIndexChart
  stableChartRadius := D.upperOuterRadius
  stableSphereRadius := D.upperInnerRadius
  stableSphereRadii := D.stableSphereRadii
  isTransverse_unstableSphere_stableSphere := D.isTransverse_unstableSphere
  unstableSphereOrientation := D.unstableSphereOrientation
  stableSphereOrientation := D.stableSphereOrientation
  levelOrientation := D.levelOrientation

@[simp] lemma LowestIndexLayer.toIndexWindowData_intersectionMatrix {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0)
    (a : ℝ) [RegularValuePreimage.IsRegularValue n D.interiorSetup.heightFunction a] (ha0 : 0 < a) (hab : a < D.level) (ha : ∀ z (_ : z ∈ T.criticalSet), a < T.toFun z) :
    (D.toLevelWindow a ha0 hab ha).intersectionMatrix = D.intersectionMatrix := rfl

theorem LowestIndexLayer.exists_regularLevel_below {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0) :
    ∃ a : ℝ, 0 < a ∧ a < D.level ∧ D.interiorSetup.lower + 2 * D.interiorSetup.margin ≤ a ∧ D.interiorSetup.RegularInteriorLevel a ∧ ∀ z (_ : z ∈ T.criticalSet), a < T.toFun z := by
  classical
  obtain ⟨p₀⟩ := D.nonempty_critOfLowestIndex
  have cval_eq : ∀ p : T.CriticalPointOfIndex lam0, D.interiorSetup.heightFunction p.toInterior = T.toFun p.1 := fun p => by have h := congrFun D.setup_fun_eq p.toInterior; simpa using h
  obtain ⟨pmin, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun p : T.CriticalPointOfIndex lam0 => T.toFun p.1) ⟨p₀, Finset.mem_univ _⟩
  set m := T.toFun pmin.1 with hm
  have hm_le : ∀ p : T.CriticalPointOfIndex lam0, m ≤ T.toFun p.1 := fun p => hmin p (Finset.mem_univ _)
  have hm_all : ∀ z (hz : z ∈ T.criticalSet), m ≤ T.toFun z := fun z hz => by
    rcases eq_or_lt_of_le (D.level_separates_lowest_index z hz).1 with h | h
    · exact hm_le ⟨z, hz, h.symm⟩
    · exact (hm_le pmin).trans (D.value_lt_value_of_index_lt pmin.1 pmin.mem_criticalSet z hz (by rw [pmin.index_eq]; exact h)).le
  have hm_pos : 0 < m := T.toFun_pos_of_mem_criticalSet pmin.mem_criticalSet
  have hm_b : m < D.level := (D.level_separates_lowest_index pmin.1 pmin.mem_criticalSet).2.1 pmin.index_eq
  have hwin := (D.criticalPointBelowLevel pmin).value_mem_Ioo
  rw [cval_eq] at hwin
  set lo := max (D.interiorSetup.lower + 2 * D.interiorSetup.margin) 0 with hlo
  have hlo_lt : lo < m := max_lt hwin.1 hm_pos
  obtain ⟨a, ha, hane⟩ := ((Ioo_infinite hlo_lt).sdiff (T.finite_criticalSet.image T.toFun)).nonempty
  have hreg : D.interiorSetup.RegularInteriorLevel a := by
    refine GradientSlabData.RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => hane ⟨z.1, ?_, ?_⟩
    · have := le_max_left (D.interiorSetup.lower + 2 * D.interiorSetup.margin) 0; linarith [D.interiorSetup.margin_pos, ha.1]
    · linarith [ha.2, hwin.2, D.interiorSetup.margin_pos, hm_le pmin]
    · have h := hz; rw [D.setup_fun_eq] at h; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet z).1 h
    · have h := congrFun D.setup_fun_eq z; simp only [Function.comp] at h; rw [← h]; exact hFz
  exact ⟨a, lt_of_le_of_lt (le_max_right _ _) ha.1, ha.2.trans hm_b, (le_max_left _ _).trans ha.1.le, hreg,
    fun z hz => ha.2.trans_le (hm_all z hz)⟩

def LowestIndexLayer.levelWindow {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0) :
    IndexWindowData T ξ lam0 :=
  haveI : RegularValuePreimage.IsRegularValue n D.interiorSetup.heightFunction D.exists_regularLevel_below.choose := D.exists_regularLevel_below.choose_spec.2.2.2.1.isRegularValue
  D.toLevelWindow D.exists_regularLevel_below.choose D.exists_regularLevel_below.choose_spec.1 D.exists_regularLevel_below.choose_spec.2.1
    D.exists_regularLevel_below.choose_spec.2.2.2.2

@[simp] lemma LowestIndexLayer.levelWindow_intersectionMatrix {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0) :
    D.levelWindow.intersectionMatrix = D.intersectionMatrix := rfl
@[simp] lemma LowestIndexLayer.levelWindow_upperLevel {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0) :
    D.levelWindow.upperLevel = D.level := rfl
@[simp] lemma LowestIndexLayer.levelWindow_unstableSphereDim {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : LowestIndexLayer T ξ lam0) :
    D.levelWindow.unstableSphereDim = D.unstableSphereDim := rfl

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
