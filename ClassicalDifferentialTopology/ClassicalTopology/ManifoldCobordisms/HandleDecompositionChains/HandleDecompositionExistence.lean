import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.HandleDecompositionData
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.GradientLikeFieldReplacement
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.UnorientedIndexLayer
set_option backward.isDefEq.respectTransparency false

open scoped Manifold Topology ContDiff
open Set Function Filter
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabData

variable {n : ℕ} {C : ManifoldTriad.{u} n}

open NondegenerateHeightFunction

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

open _root_.Classical in
def indexOrZero (z : C.total) : ℕ := if hz : z ∈ T.criticalSet then T.index z hz else 0

lemma idx_eq_index {z : C.total} (hz : z ∈ T.criticalSet) : T.indexOrZero z = T.index z hz := by simp only [indexOrZero, dif_pos hz]

def valuesBelowIndex (fl : ℝ) (k : ℕ) : Finset ℝ :=
  insert fl ((T.finite_criticalSet.toFinset.filter fun z => T.indexOrZero z < k).image T.toFun)

def valuesAtLeastIndex (ce : ℝ) (k : ℕ) : Finset ℝ :=
  insert ce ((T.finite_criticalSet.toFinset.filter fun z => k ≤ T.indexOrZero z).image T.toFun)

lemma lowerGapCandidates_nonempty (fl : ℝ) (k : ℕ) : (T.valuesBelowIndex fl k).Nonempty := Finset.insert_nonempty _ _
lemma upperGapCandidates_nonempty (ce : ℝ) (k : ℕ) : (T.valuesAtLeastIndex ce k).Nonempty := Finset.insert_nonempty _ _

def gapLower (fl : ℝ) (k : ℕ) : ℝ := (T.valuesBelowIndex fl k).max' (T.lowerGapCandidates_nonempty fl k)
def gapUpper (ce : ℝ) (k : ℕ) : ℝ := (T.valuesAtLeastIndex ce k).min' (T.upperGapCandidates_nonempty ce k)

lemma le_gapLower (fl : ℝ) (k : ℕ) : fl ≤ T.gapLower fl k := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
lemma gapUpper_le (ce : ℝ) (k : ℕ) : T.gapUpper ce k ≤ ce := Finset.min'_le _ _ (Finset.mem_insert_self _ _)

lemma toFun_le_gapLower_of_index_lt (fl : ℝ) {k : ℕ} {z : C.total} (hz : z ∈ T.criticalSet) (h : T.index z hz < k) : T.toFun z ≤ T.gapLower fl k :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, Finset.mem_filter.2
    ⟨T.finite_criticalSet.mem_toFinset.2 hz, by rw [T.idx_eq_index hz]; exact h⟩, rfl⟩))

lemma gapUpper_le_toFun_of_le_index (ce : ℝ) {k : ℕ} {z : C.total} (hz : z ∈ T.criticalSet) (h : k ≤ T.index z hz) : T.gapUpper ce k ≤ T.toFun z :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨z, Finset.mem_filter.2
    ⟨T.finite_criticalSet.mem_toFinset.2 hz, by rw [T.idx_eq_index hz]; exact h⟩, rfl⟩))

lemma gapLower_mono (fl : ℝ) {k l : ℕ} (h : k ≤ l) : T.gapLower fl k ≤ T.gapLower fl l := by
  refine Finset.max'_subset _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.monotone_filter_right _ ?_)))
  intro z _ hz; exact lt_of_lt_of_le hz h

lemma gapUpper_mono (ce : ℝ) {k l : ℕ} (h : k ≤ l) : T.gapUpper ce k ≤ T.gapUpper ce l := by
  refine Finset.min'_subset _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.monotone_filter_right _ ?_)))
  intro z _ hz; exact h.trans hz

lemma gapLower_eq_or_exists_critical (fl : ℝ) (k : ℕ) : T.gapLower fl k = fl ∨ ∃ z, ∃ hz : z ∈ T.criticalSet, T.index z hz < k ∧ T.gapLower fl k = T.toFun z := by
  have h := Finset.max'_mem _ (T.lowerGapCandidates_nonempty fl k)
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨z, hz, hfz⟩ := Finset.mem_image.1 h
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hz' := T.finite_criticalSet.mem_toFinset.1 hz1
    exact Or.inr ⟨z, hz', by rw [← T.idx_eq_index hz']; exact hz2, hfz.symm⟩

lemma gapUpper_eq_or_exists_critical (ce : ℝ) (k : ℕ) : T.gapUpper ce k = ce ∨ ∃ z, ∃ hz : z ∈ T.criticalSet, k ≤ T.index z hz ∧ T.gapUpper ce k = T.toFun z := by
  have h := Finset.min'_mem _ (T.upperGapCandidates_nonempty ce k)
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨z, hz, hfz⟩ := Finset.mem_image.1 h
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hz' := T.finite_criticalSet.mem_toFinset.1 hz1
    exact Or.inr ⟨z, hz', by rw [← T.idx_eq_index hz']; exact hz2, hfz.symm⟩

lemma gapLower_lt_gapUpper {fl ce : ℝ} (hflce : fl < ce) (hfl : ∀ z (_ : z ∈ T.criticalSet), fl < T.toFun z) (hce : ∀ z (_ : z ∈ T.criticalSet), T.toFun z < ce)
    (hord : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z') (k : ℕ) :
    T.gapLower fl k < T.gapUpper ce k := by
  rcases T.gapLower_eq_or_exists_critical fl k with h1 | ⟨z, hz, hzk, h1⟩ <;> rcases T.gapUpper_eq_or_exists_critical ce k with h2 | ⟨z', hz', hz'k, h2⟩ <;> rw [h1, h2]
  · exact hflce
  · exact hfl z' hz'
  · exact hce z hz
  · exact hord z hz z' hz' (lt_of_lt_of_le hzk hz'k)

def gapLevel (fl ce : ℝ) (k : ℕ) : ℝ := T.gapLower fl k + (T.gapUpper ce k - T.gapLower fl k) * ((k + 1 : ℝ) / (n + 4))

lemma gapLower_lt_gapLevel {fl ce : ℝ} (hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k) (k : ℕ) : T.gapLower fl k < T.gapLevel fl ce k := by
  have : (0 : ℝ) < (k + 1 : ℝ) / (n + 4) := by positivity
  have h := hgap k
  unfold gapLevel; nlinarith

lemma gapLevel_lt_gapUpper {fl ce : ℝ} (hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k) {k : ℕ} (hk : k ≤ n + 2) : T.gapLevel fl ce k < T.gapUpper ce k := by
  have h1 : ((k + 1 : ℝ) / (n + 4)) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (k : ℝ) ≤ n + 2 := by exact_mod_cast hk
    linarith
  have h := hgap k
  unfold gapLevel; nlinarith

lemma gapLevel_strictMonoOn {fl ce : ℝ} (hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k) : StrictMonoOn (T.gapLevel fl ce) (Set.Iic (n + 2)) := by
  intro k hk l hl hkl
  have hk' : k ≤ n + 2 := hk
  have h1 := T.gapLower_mono fl hkl.le
  have h2 := T.gapUpper_mono ce hkl.le
  have h3 := hgap k; have h4 := hgap l
  have h5 : ((k + 1 : ℝ) / (n + 4)) < ((l + 1 : ℝ) / (n + 4)) := by
    apply div_lt_div_of_pos_right _ (by positivity); exact_mod_cast Nat.succ_lt_succ hkl
  have h6 : ((l + 1 : ℝ) / (n + 4)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (l : ℝ) ≤ n + 2 := by exact_mod_cast (hl : l ≤ n + 2)
    linarith
  have h7 : (0 : ℝ) ≤ (k + 1 : ℝ) / (n + 4) := by positivity
  unfold gapLevel
  calc T.gapLower fl k + (T.gapUpper ce k - T.gapLower fl k) * ((k + 1 : ℝ) / (n + 4))
      ≤ T.gapLower fl l + (T.gapUpper ce l - T.gapLower fl l) * ((k + 1 : ℝ) / (n + 4)) := by nlinarith
    _ < T.gapLower fl l + (T.gapUpper ce l - T.gapLower fl l) * ((l + 1 : ℝ) / (n + 4)) := by nlinarith

lemma gapLevel_lt_toFun_and_lt_gapLevel_succ {fl ce : ℝ} (hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k) {z : C.total} (hz : z ∈ T.criticalSet) (hk : T.index z hz ≤ n + 1) :
    T.gapLevel fl ce (T.index z hz) < T.toFun z ∧ T.toFun z < T.gapLevel fl ce (T.index z hz + 1) :=
  ⟨(T.gapLevel_lt_gapUpper hgap (by omega)).trans_le (T.gapUpper_le_toFun_of_le_index ce hz le_rfl),
    (T.toFun_le_gapLower_of_index_lt fl hz (Nat.lt_succ_self _)).trans_lt (T.gapLower_lt_gapLevel hgap _)⟩

lemma toFun_ne_gapLevel {fl ce : ℝ} (hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k) {k : ℕ} (hk : k ≤ n + 2) {z : C.total} (hz : z ∈ T.criticalSet) :
    T.toFun z ≠ T.gapLevel fl ce k := by
  intro h
  rcases Nat.lt_or_ge (T.index z hz) k with hlt | hge
  · exact absurd ((T.toFun_le_gapLower_of_index_lt fl hz hlt).trans_lt (T.gapLower_lt_gapLevel hgap k)) (by rw [h]; exact lt_irrefl _)
  · exact absurd ((T.gapLevel_lt_gapUpper hgap hk).trans_le (T.gapUpper_le_toFun_of_le_index ce hz hge)) (by rw [h]; exact lt_irrefl _)

end NondegenerateHeightFunction

namespace HandleDecompositionData

structure LevelChartData (T : C.NondegenerateHeightFunction) (S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)) where
  heightFunction_eq : S.heightFunction = T.toFun ∘ Subtype.val
  level : ℕ → ℝ
  level_strictMonoOn : StrictMonoOn level (Set.Iic (n + 2))
  level_pos : ∀ k, k ≤ n + 2 → 0 < level k
  level_lt_one : ∀ k, k ≤ n + 2 → level k < 1
  level_regular : ∀ k, k ≤ n + 2 → S.RegularInteriorLevel (level k)
  level_mem_Icc : ∀ k, k ≤ n + 2 → level k ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin)
  level_lt_toFun_lt_level_succ : ∀ z (hz : z ∈ T.criticalSet), level (T.index z hz) < T.toFun z ∧ T.toFun z < level (T.index z hz + 1)
  toFun_lt_of_index_lt : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z'
  coindex : ℕ → ℕ
  add_coindex_succ_eq_finrank : ∀ k, k ≤ n → k + (coindex k + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  succ_add_coindex_eq_finrank : ∀ k, k ≤ n → (k + 1) + coindex k = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))
  coindex_add_eq : ∀ k, k ≤ n → coindex k + k = n
  chart : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.AdaptedChart p.toInterior k
  chartRadius : ∀ {k : ℕ}, T.CriticalPointOfIndex k → ℝ
  sphereRadius : ∀ {k : ℕ}, T.CriticalPointOfIndex k → ℝ
  criticalPointBelowLevel : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.CriticalPointBelowLevel p.toInterior (level (k + 1))
  criticalPointAboveLevel : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.CriticalPointAboveLevel p.toInterior (level k)
  unstableSphereRadii_chart : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (chart p).UnstableSphereRadii (level (k + 1)) (chartRadius p) (sphereRadius p)
  chart_stableSphereRadii : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (chart p).StableSphereRadii (level k) (chartRadius p) (sphereRadius p)
  value_add_finrank_mul_sq_lt_level_succ : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.heightFunction p.toInterior + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * chartRadius p ^ 2 < level (k + 1)
  level_lt_value_sub_finrank_mul_sq : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), level k < S.heightFunction p.toInterior - (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * chartRadius p ^ 2

namespace LevelChartData

variable {T : C.NondegenerateHeightFunction} {S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)} (D : LevelChartData T S)

lemma isRegularValue_level (k : ℕ) (hk : k ≤ n + 2) : RegularValuePreimage.IsRegularValue n S.heightFunction (D.level k) := (D.level_regular k hk).isRegularValue

def toHandleDecompositionData {ξ : C.GradientLikeInteriorVectorField T.toFun} (hξ : S.vectorField = ξ.vectorField) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total))
    (htr : ∀ (k : ℕ) (hkn : k ≤ n) (p : T.CriticalPointOfIndex k) (q : T.CriticalPointOfIndex (k + 1)),
      haveI := D.isRegularValue_level (k + 1) (by omega)
      IsTransverse (𝓡 (D.coindex k)) (𝓡 k) (𝓡 n) ((D.criticalPointBelowLevel p).unstableSphere (D.chart p) (D.add_coindex_succ_eq_finrank k hkn) (D.unstableSphereRadii_chart p))
        ((D.criticalPointAboveLevel q).stableSphere (D.chart q) (D.succ_add_coindex_eq_finrank k hkn) (D.chart_stableSphereRadii q))) : HandleDecompositionData T ξ oW where
  gradientSlabData := S
  heightFunction_eq := D.heightFunction_eq
  vectorField_eq := hξ
  regularLevel := D.level
  regularLevel_strictMonoOn := D.level_strictMonoOn
  regularLevel_pos := D.level_pos
  regularLevel_lt_one := D.level_lt_one
  isRegularValue_regularLevel := D.isRegularValue_level
  regularLevel_mem_Icc := D.level_mem_Icc
  criticalValue_between_regularLevels := D.level_lt_toFun_lt_level_succ
  criticalValue_lt_of_index_lt := D.toFun_lt_of_index_lt
  rightSphereDim := D.coindex
  index_add_rightSphereDim_succ_eq_finrank := D.add_coindex_succ_eq_finrank
  index_succ_add_rightSphereDim_eq_finrank := D.succ_add_coindex_eq_finrank
  rightSphereDim_add_index := D.coindex_add_eq
  adaptedChart := D.chart
  chartRadius := D.chartRadius
  radiusTolerance := D.sphereRadius
  criticalPointBelowLevel_succ := D.criticalPointBelowLevel
  criticalPointAboveLevel := D.criticalPointAboveLevel
  unstableSphereRadii_succ := D.unstableSphereRadii_chart
  stableSphereRadii := D.chart_stableSphereRadii
  isTransverse_unstableSphere_stableSphere := htr

end LevelChartData

theorem exists_unstable_stable_sphereRadii {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] [SigmaCompactSpace M] {S : GradientSlabData (𝓡 (n + 1)) M} {p : M} {bm bp : ℝ}
    (Cb : S.CriticalPointBelowLevel p bp) (Ab : S.CriticalPointAboveLevel p bm) {lam : ℕ} (Ψ : S.AdaptedChart p lam) (d : ℕ) :
    ∃ R ε, Ψ.UnstableSphereRadii bp R ε ∧ Ψ.StableSphereRadii bm R ε ∧ S.heightFunction p + d * R ^ 2 < bp ∧ bm < S.heightFunction p - d * R ^ 2 := by
  obtain ⟨R₀, hR₀, hball⟩ := Ψ.exists_closedBall_subset_target
  obtain ⟨ρ, hρ0, hρc⟩ := exists_criticalValue_gap_above (S.finite_criticalPoints_innerWindow S.finite_criticalPoints_slab) Cb.heightFunction_mem_Ioo
  obtain ⟨ρ', hρ0', hρc'⟩ := exists_criticalValue_gap_below (S.finite_criticalPoints_innerWindow S.finite_criticalPoints_slab) Ab.heightFunction_mem_Ioo
  have hd : (0 : ℝ) < 4 * (d + 1) := by positivity
  have hup : 0 < bp - S.heightFunction p := by linarith [Cb.value_lt_level]
  have hdn : 0 < S.heightFunction p - bm := by linarith [Ab.level_lt_value]
  set g : ℝ := min (bp - S.heightFunction p) (min (S.heightFunction p - bm) (min ((bp - S.heightFunction p) / (4 * (d + 1))) (min ((S.heightFunction p - bm) / (4 * (d + 1))) (min ρ ρ'))))
    with hg
  have hg0 : 0 < g := lt_min hup (lt_min hdn (lt_min (div_pos hup hd) (lt_min (div_pos hdn hd) (lt_min hρ0 hρ0'))))
  set ε : ℝ := min (R₀ / 2) (min 1 (g / 2)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min one_pos (by linarith))
  have hεR : ε < R₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεg : ε ≤ g / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε2g : ε ^ 2 < g := by linarith
  have hg1 : g ≤ bp - S.heightFunction p := min_le_left _ _
  have hg2 : g ≤ S.heightFunction p - bm := (min_le_right _ _).trans (min_le_left _ _)
  have hg3 : g ≤ (bp - S.heightFunction p) / (4 * (d + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg_le : g ≤ (S.heightFunction p - bm) / (4 * (d + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg5 : g ≤ ρ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hg6 : g ≤ ρ' := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set R := min R₀ (2 * ε) with hR
  have hR0 : 0 ≤ R := le_min hR₀.le (by linarith)
  have h1 : R ^ 2 ≤ 4 * ε ^ 2 := by have := min_le_right R₀ (2 * ε); nlinarith
  have h2 : (d : ℝ) * R ^ 2 ≤ 4 * (d + 1) * ε ^ 2 := by
    have : (d : ℝ) ≤ d + 1 := by linarith
    nlinarith [sq_nonneg R]
  have h3 : 4 * (d + 1) * ε ^ 2 < bp - S.heightFunction p := by have := (lt_div_iff₀ hd).1 (hε2g.trans_le hg3); linarith
  have h4 : 4 * (d + 1) * ε ^ 2 < S.heightFunction p - bm := by have := (lt_div_iff₀ hd).1 (hε2g.trans_le hg_le); linarith
  refine ⟨R, ε, ⟨hε0, lt_min hεR (by linarith), (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball,
    by linarith, ?_⟩, ⟨hε0, lt_min hεR (by linarith), (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball,
    by linarith, ?_⟩, by linarith, by linarith⟩
  · refine RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => hρc z hz ⟨?_, ?_⟩
    · linarith [Cb.heightFunction_mem_Ioo.1, sq_nonneg ε]
    · linarith [Cb.level_mem_Ioo.2]
    · rw [hFz]; nlinarith
    · rw [hFz]; linarith
  · refine RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => hρc' z hz ⟨?_, ?_⟩
    · linarith [Ab.level_mem_Ioo.1]
    · linarith [Ab.heightFunction_mem_Ioo.2, sq_nonneg ε]
    · rw [hFz]; linarith
    · rw [hFz]; nlinarith

theorem exists_levelChartData (T : C.NondegenerateHeightFunction) (ξ : C.GradientLikeInteriorVectorField T.toFun)
    (hord : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z')
    (hgen : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz = T.index z' hz' → z ≠ z' →
      NoConnectingTrajectory ξ.vectorField ⟨z, T.criticalSet_subset_interior hz⟩ ⟨z', T.criticalSet_subset_interior hz'⟩)
    (hne : T.criticalSet.Nonempty) :
    ∃ S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total), S.vectorField = ξ.vectorField ∧ Nonempty (LevelChartData T S) := by
  classical
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  obtain ⟨S, hF, hSξ, hwin⟩ := T.exists_gradientSlabData ξ
  have hcritS : ∀ z : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction z ↔ (z : C.total) ∈ T.criticalSet := fun z => by
    rw [hF]; exact T.isCriticalPoint_comp_val_iff_mem_criticalSet z
  have hidxS : ∀ (z : ManifoldInterior n C.total) (hz : (z : C.total) ∈ T.criticalSet), negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction z) = T.index z hz :=
    fun z hz => by rw [hF]; rfl
  have hFval : ∀ x : ManifoldInterior n C.total, S.heightFunction x = T.toFun x := fun x => by rw [hF]; rfl
  obtain ⟨z₀, hz₀⟩ := hne
  set fl := max (S.lower + 2 * S.margin) 0 with hfl
  set ce := min (S.upper - 2 * S.margin) 1 with hce
  have hflv : ∀ z (hz : z ∈ T.criticalSet), fl < T.toFun z := fun z hz => max_lt (hwin z hz).1 (T.toFun_pos_of_mem_criticalSet hz)
  have hcev : ∀ z (hz : z ∈ T.criticalSet), T.toFun z < ce := fun z hz => lt_min (hwin z hz).2 (T.toFun_lt_one_of_mem_criticalSet hz)
  have hflce : fl < ce := (hflv z₀ hz₀).trans (hcev z₀ hz₀)
  have hgap : ∀ k, T.gapLower fl k < T.gapUpper ce k := T.gapLower_lt_gapUpper hflce hflv hcev hord
  set c := T.gapLevel fl ce with hc
  have hc_lo : ∀ k, fl < c k := fun k => (T.le_gapLower fl k).trans_lt (T.gapLower_lt_gapLevel hgap k)
  have hc_hi : ∀ k, k ≤ n + 2 → c k < ce := fun k hk => (T.gapLevel_lt_gapUpper hgap hk).trans_le (T.gapUpper_le ce k)
  have hc_win : ∀ k, k ≤ n + 2 → c k ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) := fun k hk =>
    ⟨(le_max_left _ _).trans (hc_lo k).le, (hc_hi k hk).le.trans (min_le_left _ _)⟩
  have hreg : ∀ k, k ≤ n + 2 → S.RegularInteriorLevel (c k) := fun k hk =>
    RegularInteriorLevel.of_forall_heightFunction_ne ⟨by linarith [(hc_win k hk).1, S.margin_pos], by linarith [(hc_win k hk).2, S.margin_pos]⟩ fun z hz hFz =>
      T.toFun_ne_gapLevel hgap hk ((hcritS z).1 hz) (by rw [← hFval]; exact hFz)
  have hsep : ∀ z (hz : z ∈ T.criticalSet), c (T.index z hz) < T.toFun z ∧ T.toFun z < c (T.index z hz + 1) := fun z hz =>
    T.gapLevel_lt_toFun_and_lt_gapLevel_succ hgap hz (T.index_le z hz)
  have hidx_of_mem : ∀ z (hz : z ∈ T.criticalSet) (k : ℕ), k ≤ n + 1 → T.toFun z ∈ Ioo (c k) (c (k + 1)) → T.index z hz = k := by
    intro z hz k hk h
    have h1 := hsep z hz
    have hi := T.index_le z hz
    have hmono := T.gapLevel_strictMonoOn hgap
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : c (T.index z hz + 1) ≤ c k := hmono.monotoneOn (show T.index z hz + 1 ≤ n + 2 by omega) (show k ≤ n + 2 by omega) hlt
      linarith [h.1, h1.2]
    · have : c (k + 1) ≤ c (T.index z hz) := hmono.monotoneOn (show k + 1 ≤ n + 2 by omega) (show T.index z hz ≤ n + 2 by omega) hgt
      linarith [h.2, h1.1]
  have Cb : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.CriticalPointBelowLevel p.toInterior (c (k + 1)) := fun {k} p => by
    have hkp : k ≤ n + 1 := by have := T.index_le p.1 p.mem_criticalSet; rw [p.index_eq] at this; exact this
    refine CriticalPointBelowLevel.of_noConnectingTrajectory ((hcritS p.toInterior).2 p.mem_criticalSet) (by rw [hFval]; exact hwin p.1 p.mem_criticalSet)
      (by rw [hFval]; have := (hsep p.1 p.mem_criticalSet).2; rw [p.index_eq] at this; exact this) (hc_win (k + 1) (by omega)).2
      (hreg (k + 1) (by omega)).not_isCriticalPoint fun z hz hzI => ?_
    have hzc := (hcritS z).1 hz
    rw [hFval, hFval] at hzI
    have hpk := (hsep p.1 p.mem_criticalSet).1; rw [p.index_eq] at hpk
    have hzk : T.index z hzc = k := hidx_of_mem z hzc k hkp ⟨hpk.trans hzI.1, hzI.2⟩
    have hne' : (p.toInterior : ManifoldInterior n C.total) ≠ z := fun h => by
      have : T.toFun (p.toInterior : C.total) = T.toFun z := by rw [← h]
      exact absurd hzI.1 (by rw [this]; exact lt_irrefl _)
    have := hgen p.1 p.mem_criticalSet z hzc (p.index_eq.trans hzk.symm) (fun h => hne' (Subtype.ext h))
    exact hSξ ▸ this
  have Ab : ∀ {k : ℕ} (q : T.CriticalPointOfIndex k), S.CriticalPointAboveLevel q.toInterior (c k) := fun {k} q => by
    have hkq : k ≤ n + 1 := by have := T.index_le q.1 q.mem_criticalSet; rw [q.index_eq] at this; exact this
    refine CriticalPointAboveLevel.of_noConnectingTrajectory ((hcritS q.toInterior).2 q.mem_criticalSet) (by rw [hFval]; exact hwin q.1 q.mem_criticalSet)
      (by rw [hFval]; have := (hsep q.1 q.mem_criticalSet).1; rw [q.index_eq] at this; exact this) (hc_win k (by omega)).1
      (hreg k (by omega)).not_isCriticalPoint fun z hz hzI => ?_
    have hzc := (hcritS z).1 hz
    rw [hFval, hFval] at hzI
    have hqk := (hsep q.1 q.mem_criticalSet).2; rw [q.index_eq] at hqk
    have hzk : T.index z hzc = k := hidx_of_mem z hzc k hkq ⟨hzI.1, hzI.2.trans hqk⟩
    have hne' : z ≠ q.toInterior := fun h => by
      have : T.toFun z = T.toFun (q.toInterior : C.total) := by rw [h]
      exact absurd hzI.2 (by rw [this]; exact lt_irrefl _)
    have := hgen z hzc q.1 q.mem_criticalSet (hzk.trans q.index_eq.symm) (fun h => hne' (Subtype.ext h))
    exact hSξ ▸ this
  have hΨ : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), Nonempty (S.AdaptedChart p.toInterior k) := fun {k} p => by
    obtain ⟨Ψ⟩ := S.nonempty_adaptedChart_of_isCriticalPoint ((hcritS p.toInterior).2 p.mem_criticalSet) (by rw [hFval]; exact hwin p.1 p.mem_criticalSet)
    rw [hidxS p.toInterior p.mem_criticalSet, show T.index (p.toInterior : C.total) p.mem_criticalSet = k from p.index_eq] at Ψ; exact ⟨Ψ⟩
  let Ψ : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S.AdaptedChart p.toInterior k := fun p => (hΨ p).some
  have hRε : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), ∃ R ε, (Ψ p).UnstableSphereRadii (c (k + 1)) R ε ∧ (Ψ p).StableSphereRadii (c k) R ε ∧
      S.heightFunction p.toInterior + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * R ^ 2 < c (k + 1) ∧
      c k < S.heightFunction p.toInterior - (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℕ) * R ^ 2 :=
    fun p => exists_unstable_stable_sphereRadii (Cb p) (Ab p) (Ψ p) _
  refine ⟨S, hSξ, ⟨{
    heightFunction_eq := hF, level := c, level_strictMonoOn := T.gapLevel_strictMonoOn hgap,
    level_pos := fun k _ => (le_max_right _ _).trans_lt (hc_lo k),
    level_lt_one := fun k hk => (hc_hi k hk).trans_le (min_le_right _ _),
    level_regular := hreg, level_mem_Icc := hc_win, level_lt_toFun_lt_level_succ := hsep, toFun_lt_of_index_lt := hord,
    coindex := fun k => n - k,
    add_coindex_succ_eq_finrank := fun k hk => by rw [hd]; omega, succ_add_coindex_eq_finrank := fun k hk => by rw [hd]; omega, coindex_add_eq := fun k hk => by omega,
    chart := Ψ, chartRadius := fun p => (hRε p).choose, sphereRadius := fun p => (hRε p).choose_spec.choose,
    criticalPointBelowLevel := Cb, criticalPointAboveLevel := Ab,
    unstableSphereRadii_chart := fun p => (hRε p).choose_spec.choose_spec.1, chart_stableSphereRadii := fun p => (hRε p).choose_spec.choose_spec.2.1,
    value_add_finrank_mul_sq_lt_level_succ := fun p => (hRε p).choose_spec.choose_spec.2.2.1, level_lt_value_sub_finrank_mul_sq := fun p => (hRε p).choose_spec.choose_spec.2.2.2 }⟩⟩

end HandleDecompositionData

namespace HandleDecompositionData

variable {T : C.NondegenerateHeightFunction}

def replaceAtIndexAndSucc {β : ∀ k, T.CriticalPointOfIndex k → Sort*} (K : ℕ) (fK : ∀ p : T.CriticalPointOfIndex K, β K p)
    (fK1 : ∀ q : T.CriticalPointOfIndex (K + 1), β (K + 1) q) (f : ∀ {k}, k ≠ K → k ≠ K + 1 → ∀ p : T.CriticalPointOfIndex k, β k p) {k : ℕ}
    (p : T.CriticalPointOfIndex k) : β k p :=
  if h : k = K then by subst h; exact fK p else if h' : k = K + 1 then by subst h'; exact fK1 p else f h h' p

lemma replaceAtIndexAndSucc_apply_index {β : ∀ k, T.CriticalPointOfIndex k → Sort*} (K : ℕ) (fK : ∀ p : T.CriticalPointOfIndex K, β K p)
    (fK1 : ∀ q : T.CriticalPointOfIndex (K + 1), β (K + 1) q) (f : ∀ {k}, k ≠ K → k ≠ K + 1 → ∀ p : T.CriticalPointOfIndex k, β k p)
    (p : T.CriticalPointOfIndex K) : replaceAtIndexAndSucc K fK fK1 f p = fK p := by
  simp only [replaceAtIndexAndSucc, dif_pos]

lemma replaceAtIndexAndSucc_apply_succ {β : ∀ k, T.CriticalPointOfIndex k → Sort*} (K : ℕ) (fK : ∀ p : T.CriticalPointOfIndex K, β K p)
    (fK1 : ∀ q : T.CriticalPointOfIndex (K + 1), β (K + 1) q) (f : ∀ {k}, k ≠ K → k ≠ K + 1 → ∀ p : T.CriticalPointOfIndex k, β k p)
    (q : T.CriticalPointOfIndex (K + 1)) : replaceAtIndexAndSucc K fK fK1 f q = fK1 q := by
  simp only [replaceAtIndexAndSucc, dif_neg (Nat.succ_ne_self K), dif_pos]

namespace LevelChartData

variable {S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)} (D : LevelChartData T S) (ξ' : (x : ManifoldInterior n C.total) → TangentSpace (𝓡 (n + 1)) x)
  (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) (ManifoldInterior n C.total))))
  (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ') {lo hi : ℝ} (hagree : ∀ y, S.heightFunction y ∈ Ioo lo hi → ξ' y = S.vectorField y)

include D in
lemma heightFunction_toInterior_eq_toFun {k : ℕ} (p : T.CriticalPointOfIndex k) : S.heightFunction p.toInterior = T.toFun p.1 := by rw [D.heightFunction_eq]; rfl

lemma index_le {k : ℕ} (p : T.CriticalPointOfIndex k) : k ≤ n + 1 := by have := T.index_le p.1 p.mem_criticalSet; rw [p.index_eq] at this; exact this

lemma level_lt_heightFunction {k : ℕ} (p : T.CriticalPointOfIndex k) : D.level k < S.heightFunction p.toInterior := by
  rw [D.heightFunction_toInterior_eq_toFun]; have := (D.level_lt_toFun_lt_level_succ p.1 p.mem_criticalSet).1; rw [p.index_eq] at this; exact this

lemma level_le_level {k l : ℕ} (h : k ≤ l) (hl : l ≤ n + 2) : D.level k ≤ D.level l :=
  D.level_strictMonoOn.monotoneOn (show k ≤ n + 2 by omega) hl h

lemma heightFunction_lt_level_succ {k : ℕ} (p : T.CriticalPointOfIndex k) : S.heightFunction p.toInterior < D.level (k + 1) := by
  rw [D.heightFunction_toInterior_eq_toFun]; have := (D.level_lt_toFun_lt_level_succ p.1 p.mem_criticalSet).2; rw [p.index_eq] at this; exact this

def adaptedChartOfAgreement {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo ≤ D.level k) (hhi : D.level (k + 1) ≤ hi) : (S.withGradientLikeField ξ' hξ' hgl).AdaptedChart p.toInterior k :=
  ((D.chart p).restrOpen (S.heightFunction ⁻¹' Ioo lo hi) (isOpen_Ioo.preimage S.contMDiff_heightFunction.continuous)
    ⟨hlo.trans_lt (D.level_lt_heightFunction p), (D.heightFunction_lt_level_succ p).trans_le hhi⟩).withFieldOfEqOnSource ξ' hξ' hgl
    fun x hx => hagree x (by rw [AdaptedChart.restrOpen_source] at hx; exact hx.2)

@[simp] lemma adaptedChartOfAgreement_chart_symm {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo ≤ D.level k) (hhi : D.level (k + 1) ≤ hi) :
    ⇑(D.adaptedChartOfAgreement ξ' hξ' hgl hagree p hlo hhi).chart.symm = ⇑(D.chart p).chart.symm := rfl

lemma heightFunction_chart_symm_mem_Ioo {k : ℕ} (p : T.CriticalPointOfIndex k) {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ}
    (hy : y ∈ Metric.closedBall 0 (D.chartRadius p)) : S.heightFunction ((D.chart p).chart.symm y) ∈ Ioo (D.level k) (D.level (k + 1)) := by
  exact ⟨(D.level_lt_value_sub_finrank_mul_sq p).trans_le ((D.chart p).le_heightFunction_chart_symm (D.chart_stableSphereRadii p).closedBall_subset_target hy), ((D.chart p).heightFunction_chart_symm_le (D.unstableSphereRadii_chart p).closedBall_subset_target hy).trans_lt (D.value_add_finrank_mul_sq_lt_level_succ p)⟩

lemma adaptedChartOfAgreement_unstableSphereRadii {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo ≤ D.level k) (hhi : D.level (k + 1) ≤ hi) :
    (D.adaptedChartOfAgreement ξ' hξ' hgl hagree p hlo hhi).UnstableSphereRadii (D.level (k + 1)) (D.chartRadius p) (D.sphereRadius p) := by
  refine ⟨(D.unstableSphereRadii_chart p).radius_pos, (D.unstableSphereRadii_chart p).radius_lt_chartRadius, fun y hy => ?_, (D.unstableSphereRadii_chart p).value_add_sq_lt_level,
    (S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 (D.unstableSphereRadii_chart p).regularInteriorLevel_value_add_sq⟩
  rw [adaptedChartOfAgreement, AdaptedChart.withFieldOfEqOnSource_target, AdaptedChart.restrOpen_target]
  have hm := D.heightFunction_chart_symm_mem_Ioo p hy
  exact ⟨(D.unstableSphereRadii_chart p).closedBall_subset_target hy, ⟨hlo.trans_lt hm.1, hm.2.trans_le hhi⟩⟩

lemma adaptedChartOfAgreement_stableSphereRadii {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo ≤ D.level k) (hhi : D.level (k + 1) ≤ hi) :
    (D.adaptedChartOfAgreement ξ' hξ' hgl hagree p hlo hhi).StableSphereRadii (D.level k) (D.chartRadius p) (D.sphereRadius p) := by
  refine ⟨(D.chart_stableSphereRadii p).radius_pos, (D.chart_stableSphereRadii p).radius_lt_chartRadius, fun y hy => ?_, (D.chart_stableSphereRadii p).level_lt_value_sub_sq,
    (S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 (D.chart_stableSphereRadii p).regularInteriorLevel_value_sub_sq⟩
  rw [adaptedChartOfAgreement, AdaptedChart.withFieldOfEqOnSource_target, AdaptedChart.restrOpen_target]
  have hm := D.heightFunction_chart_symm_mem_Ioo p hy
  exact ⟨(D.chart_stableSphereRadii p).closedBall_subset_target hy, ⟨hlo.trans_lt hm.1, hm.2.trans_le hhi⟩⟩

include hagree in
lemma criticalPointBelowLevel_withGradientLikeField {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo ≤ D.level k) (hhi : D.level (k + 1) < hi) :
    (S.withGradientLikeField ξ' hξ' hgl).CriticalPointBelowLevel p.toInterior (D.level (k + 1)) :=
  (D.criticalPointBelowLevel p).withGradientLikeField S ξ' hξ' hgl hagree (hlo.trans_lt (D.level_lt_heightFunction p)) hhi

include hagree in
lemma criticalPointAboveLevel_withGradientLikeField {k : ℕ} (p : T.CriticalPointOfIndex k) (hlo : lo < D.level k) (hhi : D.level (k + 1) ≤ hi) :
    (S.withGradientLikeField ξ' hξ' hgl).CriticalPointAboveLevel p.toInterior (D.level k) :=
  (D.criticalPointAboveLevel p).withGradientLikeField S ξ' hξ' hgl hagree hlo ((D.heightFunction_lt_level_succ p).trans_le hhi)

end LevelChartData

end HandleDecompositionData

namespace HandleDecompositionData.LevelChartData

variable {T : C.NondegenerateHeightFunction} {S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)}

def SpheresTransverseAtLevel (D : LevelChartData T S) (k : ℕ) (hkn : k ≤ n) : Prop :=
  ∀ (p : T.CriticalPointOfIndex k) (q : T.CriticalPointOfIndex (k + 1)),
    haveI := D.isRegularValue_level (k + 1) (by omega)
    IsTransverse (𝓡 (D.coindex k)) (𝓡 k) (𝓡 n) ((D.criticalPointBelowLevel p).unstableSphere (D.chart p) (D.add_coindex_succ_eq_finrank k hkn) (D.unstableSphereRadii_chart p))
      ((D.criticalPointAboveLevel q).stableSphere (D.chart q) (D.succ_add_coindex_eq_finrank k hkn) (D.chart_stableSphereRadii q))

theorem exists_spheresTransverseAtLevel_preserving (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) (D : LevelChartData T S) (K : ℕ) (hKn : K ≤ n) :
    ∃ (S₂ : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)) (D₂ : LevelChartData T S₂),
      (∀ k (hkn : k ≤ n), k ≠ K → D.SpheresTransverseAtLevel k hkn → D₂.SpheresTransverseAtLevel k hkn) ∧ D₂.SpheresTransverseAtLevel K hKn := by
  classical
  by_cases hP : IsEmpty (T.CriticalPointOfIndex K)
  · exact ⟨S, D, fun _ _ _ h => h, fun p => (hP.false p).elim⟩
  by_cases hQ : IsEmpty (T.CriticalPointOfIndex (K + 1))
  · exact ⟨S, D, fun _ _ _ h => h, fun _ q => (hQ.false q).elim⟩
  rw [not_isEmpty_iff] at hP hQ
  have hPne : Nonempty (T.CriticalPointOfIndex K) := hP
  have hQne : Nonempty (T.CriticalPointOfIndex (K + 1)) := hQ
  set d : ℕ := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) with hd
  set b := D.level (K + 1) with hb
  have hbreg : RegularValuePreimage.IsRegularValue n S.heightFunction b := D.isRegularValue_level (K + 1) (by omega)
  set vtop := Finset.univ.sup' Finset.univ_nonempty (fun p : T.CriticalPointOfIndex K => S.heightFunction p.toInterior + (d : ℝ) * D.chartRadius p ^ 2) with hvtop
  set vbot := Finset.univ.inf' Finset.univ_nonempty (fun q : T.CriticalPointOfIndex (K + 1) => S.heightFunction q.toInterior - (d : ℝ) * D.chartRadius q ^ 2) with hvbot
  have hvtop_le : ∀ p : T.CriticalPointOfIndex K, S.heightFunction p.toInterior + (d : ℝ) * D.chartRadius p ^ 2 ≤ vtop := fun p =>
    Finset.le_sup' (fun p : T.CriticalPointOfIndex K => S.heightFunction p.toInterior + (d : ℝ) * D.chartRadius p ^ 2) (Finset.mem_univ p)
  have hvbot_le : ∀ q : T.CriticalPointOfIndex (K + 1), vbot ≤ S.heightFunction q.toInterior - (d : ℝ) * D.chartRadius q ^ 2 := fun q =>
    Finset.inf'_le (fun q : T.CriticalPointOfIndex (K + 1) => S.heightFunction q.toInterior - (d : ℝ) * D.chartRadius q ^ 2) (Finset.mem_univ q)
  have hvtop_lt : vtop < b := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := T.CriticalPointOfIndex K))
      (fun p : T.CriticalPointOfIndex K => S.heightFunction p.toInterior + (d : ℝ) * D.chartRadius p ^ 2)
    rw [hvtop, hp]; exact D.value_add_finrank_mul_sq_lt_level_succ p
  have hvbot_gt : b < vbot := by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := T.CriticalPointOfIndex (K + 1)))
      (fun q : T.CriticalPointOfIndex (K + 1) => S.heightFunction q.toInterior - (d : ℝ) * D.chartRadius q ^ 2)
    rw [hvbot, hq]; exact D.level_lt_value_sub_finrank_mul_sq q
  have hFp_lt : ∀ p : T.CriticalPointOfIndex K, S.heightFunction p.toInterior < vtop := fun p =>
    lt_of_lt_of_le (by nlinarith [(D.unstableSphereRadii_chart p).radius_pos, (D.unstableSphereRadii_chart p).radius_lt_chartRadius, show (1 : ℝ) ≤ d by rw [hd, finrank_euclideanSpace_fin]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)]) (hvtop_le p)
  have hFq_gt : ∀ q : T.CriticalPointOfIndex (K + 1), vbot < S.heightFunction q.toInterior := fun q =>
    lt_of_le_of_lt (hvbot_le q) (by nlinarith [(D.chart_stableSphereRadii q).radius_pos, (D.chart_stableSphereRadii q).radius_lt_chartRadius, show (1 : ℝ) ≤ d by rw [hd, finrank_euclideanSpace_fin]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)])
  obtain ⟨p₀⟩ := hP
  obtain ⟨q₀⟩ := hQ
  have hcK_lt : D.level K < vtop := (D.level_lt_heightFunction p₀).trans (hFp_lt p₀)
  have hcK2_gt : vbot < D.level (K + 2) := (hFq_gt q₀).trans (D.heightFunction_lt_level_succ q₀)
  set lo := (vtop + b) / 2 with hlo
  set hi := (b + vbot) / 2 with hhi
  have hlo1 : vtop < lo := by rw [hlo]; linarith
  have hlo2 : lo < b := by rw [hlo]; linarith
  have hhi1 : b < hi := by rw [hhi]; linarith
  have hhi2 : hi < vbot := by rw [hhi]; linarith
  have hloW : S.lower + 2 * S.margin ≤ lo := ((D.level_mem_Icc K (by omega)).1.trans hcK_lt.le).trans hlo1.le
  have hhiW : hi ≤ S.upper - 2 * S.margin := (hhi2.le.trans hcK2_gt.le).trans (D.level_mem_Icc (K + 2) (by omega)).2
  have hcrit_out : ∀ z, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction z → S.heightFunction z ∉ Ioo lo hi := by
    intro z hz hzI
    have hzc : (z : C.total) ∈ T.criticalSet := by have h := hz; rw [D.heightFunction_eq] at h; exact (T.isCriticalPoint_comp_val_iff_mem_criticalSet z).1 h
    have hFz : S.heightFunction z = T.toFun z := by rw [D.heightFunction_eq]; rfl
    set j := T.index z hzc with hj
    let zz : T.CriticalPointOfIndex j := ⟨z, hzc, rfl⟩
    have hzz : (zz.toInterior : ManifoldInterior n C.total) = z := rfl
    rcases Nat.lt_or_ge j (K + 1) with hjK | hjK
    · have : S.heightFunction z < lo := by
        rcases Nat.lt_or_ge j K with hjK' | hjK'
        · have h1 := D.heightFunction_lt_level_succ zz; rw [hzz] at h1
          exact (h1.trans_le (D.level_le_level hjK' (by omega))).trans (hcK_lt.trans hlo1)
        · have hjK'' : T.index z hzc = K := by omega
          have h1 := hFp_lt ⟨z, hzc, hjK''⟩
          exact h1.trans hlo1
      exact absurd hzI.1 (not_lt.2 this.le)
    · have : hi < S.heightFunction z := by
        rcases Nat.lt_or_ge (K + 1) j with hjK' | hjK'
        · have h1 := D.level_lt_heightFunction zz; rw [hzz] at h1
          exact (hhi2.trans hcK2_gt).trans ((D.level_le_level (show K + 2 ≤ j by omega) (by have := T.index_le z hzc; omega)).trans_lt h1)
        · have hjK'' : T.index z hzc = K + 1 := by omega
          have h1 := hFq_gt ⟨z, hzc, hjK''⟩
          exact hhi2.trans h1
      exact absurd hzI.2 (not_lt.2 this.le)
  have hreg : ∀ c ∈ Ioo lo hi, S.RegularInteriorLevel c := fun c hc =>
    RegularInteriorLevel.of_forall_heightFunction_ne ⟨by linarith [hc.1, S.margin_pos], by linarith [hc.2, S.margin_pos]⟩ fun z hz hFz => hcrit_out z hz (hFz ▸ hc)
  have hpinj : Injective (fun p : T.CriticalPointOfIndex K => p.toInterior) := fun p p' h =>
    Subtype.ext (congrArg Subtype.val h : (p.toInterior : C.total) = p'.toInterior)
  have hqinj : Injective (fun q : T.CriticalPointOfIndex (K + 1) => q.toInterior) := fun q q' h =>
    Subtype.ext (congrArg Subtype.val h : (q.toInterior : C.total) = q'.toInterior)
  obtain ⟨ξ', hξ', hgl, hfix, Cp', Aq', Ψp', Ψq', hRp', hRq', -, -, hsyP, hsyQ, htrK⟩ :=
    exists_gradientLikeField_spheres_transverse (S := S) (b := b) htrans hloW hhiW ⟨hlo2, hhi1⟩ hreg (D.add_coindex_succ_eq_finrank K hKn) (D.succ_add_coindex_eq_finrank K hKn)
      (by have := D.coindex_add_eq K hKn; omega)
      (fun p : T.CriticalPointOfIndex K => p.toInterior) (fun p => D.criticalPointBelowLevel p) hpinj (fun p => D.chart p) (fun p => D.chartRadius p) (fun p => D.sphereRadius p)
      (fun p => D.unstableSphereRadii_chart p) (fun p => D.value_add_finrank_mul_sq_lt_level_succ p)
      (fun q : T.CriticalPointOfIndex (K + 1) => q.toInterior) (fun q => D.criticalPointAboveLevel q) hqinj (fun q => D.chart q) (fun q => D.chartRadius q) (fun q => D.sphereRadius q)
      (fun q => D.chart_stableSphereRadii q) (fun q => D.level_lt_value_sub_finrank_mul_sq q)
  let S₂ := S.withGradientLikeField ξ' hξ' hgl
  have hdown : ∀ y, S.heightFunction y ∈ Ioo (S.lower) lo → ξ' y = S.vectorField y := fun y hy => hfix y fun h => (lt_irrefl _) (hy.2.trans h.1)
  have hup : ∀ y, S.heightFunction y ∈ Ioo b (S.upper) → ξ' y = S.vectorField y := fun y hy => hfix y fun h => (lt_irrefl _) (h.2.trans hy.1)
  have hdn_lo : ∀ k, k ≤ n + 2 → S.lower ≤ D.level k := fun k hk => by linarith [(D.level_mem_Icc k hk).1, S.margin_pos]
  have hdn_lo' : ∀ k, k ≤ n + 2 → S.lower < D.level k := fun k hk => by linarith [(D.level_mem_Icc k hk).1, S.margin_pos]
  have hdn_hi : ∀ k, k < K → D.level (k + 1) ≤ lo := fun k hk => ((D.level_le_level (Nat.succ_le_of_lt hk) (by omega)).trans hcK_lt.le).trans hlo1.le
  have hup_lo : ∀ k, K + 1 < k → k ≤ n + 2 → b ≤ D.level k := fun k hk hk2 => D.level_le_level hk.le hk2
  have hup_hi : ∀ k, k ≤ n + 1 → D.level (k + 1) ≤ S.upper := fun k hk => by linarith [(D.level_mem_Icc (k + 1) (by omega)).2, S.margin_pos]
  have hup_hi' : ∀ k, k ≤ n + 1 → D.level (k + 1) < S.upper := fun k hk => by linarith [(D.level_mem_Icc (k + 1) (by omega)).2, S.margin_pos]
  let Ψn : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S₂.AdaptedChart p.toInterior k :=
    replaceAtIndexAndSucc K Ψp' Ψq' fun {k} hk hk1 p =>
      if hlt : k < K then D.adaptedChartOfAgreement ξ' hξ' hgl hdown p (hdn_lo k (by omega)) (hdn_hi k hlt)
      else D.adaptedChartOfAgreement ξ' hξ' hgl hup p (hup_lo k (by omega) (by have := LevelChartData.index_le p; omega)) (hup_hi k (LevelChartData.index_le p))
  have hsyN : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), ⇑(Ψn p).chart.symm = ⇑(D.chart p).chart.symm := by
    intro k p
    by_cases hk : k = K
    · revert p; rw [hk]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_index]; exact hsyP p
    by_cases hk1 : k = K + 1
    · revert p; rw [hk1]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_succ]; exact hsyQ p
    dsimp only [Ψn]
    simp only [replaceAtIndexAndSucc, dif_neg hk, dif_neg hk1]
    split_ifs <;> rfl
  have hdn_hi' : ∀ k, k < K → D.level (k + 1) < lo := fun k hk => ((D.level_le_level (Nat.succ_le_of_lt hk) (by omega)).trans_lt hcK_lt).trans hlo1
  have hup_lo' : ∀ k, K + 1 < k → k ≤ n + 2 → b < D.level k := fun k hk hk2 => D.level_strictMonoOn (show K + 1 ≤ n + 2 by omega) hk2 hk
  have CbN : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S₂.CriticalPointBelowLevel p.toInterior (D.level (k + 1)) := by
    intro k p
    by_cases hk : k = K
    · revert p; rw [hk]; intro p; exact Cp' p
    by_cases hk1 : k = K + 1
    · revert p; rw [hk1]; intro p
      exact (D.criticalPointBelowLevel p).withGradientLikeField S ξ' hξ' hgl hup ((hhi1.trans hhi2).trans (hFq_gt p)) (hup_hi' _ (by have := LevelChartData.index_le p; omega))
    rcases Nat.lt_or_ge k K with hlt | hge
    · exact D.criticalPointBelowLevel_withGradientLikeField ξ' hξ' hgl hdown p (hdn_lo k (by omega)) (hdn_hi' k hlt)
    · exact D.criticalPointBelowLevel_withGradientLikeField ξ' hξ' hgl hup p (hup_lo k (by omega) (by have := LevelChartData.index_le p; omega)) (hup_hi' k (LevelChartData.index_le p))
  have AbN : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), S₂.CriticalPointAboveLevel p.toInterior (D.level k) := by
    intro k p
    by_cases hk1 : k = K + 1
    · revert p; rw [hk1]; intro p; exact Aq' p
    by_cases hk : k = K
    · revert p; rw [hk]; intro p; exact (D.criticalPointAboveLevel p).withGradientLikeField S ξ' hξ' hgl hdown (hdn_lo' K (by omega)) ((hFp_lt p).trans hlo1)
    rcases Nat.lt_or_ge k K with hlt | hge
    · exact D.criticalPointAboveLevel_withGradientLikeField ξ' hξ' hgl hdown p (hdn_lo' k (by omega)) (hdn_hi k hlt)
    · exact D.criticalPointAboveLevel_withGradientLikeField ξ' hξ' hgl hup p (hup_lo' k (by omega) (by have := LevelChartData.index_le p; omega)) (hup_hi k (LevelChartData.index_le p))
  have hRN : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (Ψn p).UnstableSphereRadii (D.level (k + 1)) (D.chartRadius p) (D.sphereRadius p) := by
    intro k p
    by_cases hk : k = K
    · revert p; rw [hk]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_index]; exact hRp' p
    by_cases hk1 : k = K + 1
    · revert p; rw [hk1]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_succ]
      exact ⟨(D.unstableSphereRadii_chart p).radius_pos, (D.unstableSphereRadii_chart p).radius_lt_chartRadius, (hRq' p).closedBall_subset_target, (D.unstableSphereRadii_chart p).value_add_sq_lt_level,
        (S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 (D.unstableSphereRadii_chart p).regularInteriorLevel_value_add_sq⟩
    dsimp only [Ψn]
    simp only [replaceAtIndexAndSucc, dif_neg hk, dif_neg hk1]
    split_ifs with hlt
    · exact D.adaptedChartOfAgreement_unstableSphereRadii ξ' hξ' hgl hdown p _ _
    · exact D.adaptedChartOfAgreement_unstableSphereRadii ξ' hξ' hgl hup p _ _
  have hR'N : ∀ {k : ℕ} (p : T.CriticalPointOfIndex k), (Ψn p).StableSphereRadii (D.level k) (D.chartRadius p) (D.sphereRadius p) := by
    intro k p
    by_cases hk : k = K
    · revert p; rw [hk]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_index]
      exact ⟨(D.chart_stableSphereRadii p).radius_pos, (D.chart_stableSphereRadii p).radius_lt_chartRadius, (hRp' p).closedBall_subset_target, (D.chart_stableSphereRadii p).level_lt_value_sub_sq,
        (S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 (D.chart_stableSphereRadii p).regularInteriorLevel_value_sub_sq⟩
    by_cases hk1 : k = K + 1
    · revert p; rw [hk1]; intro p; dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_succ]; exact hRq' p
    dsimp only [Ψn]
    simp only [replaceAtIndexAndSucc, dif_neg hk, dif_neg hk1]
    split_ifs with hlt
    · exact D.adaptedChartOfAgreement_stableSphereRadii ξ' hξ' hgl hdown p _ _
    · exact D.adaptedChartOfAgreement_stableSphereRadii ξ' hξ' hgl hup p _ _
  let D₂ : LevelChartData T S₂ :=
    { heightFunction_eq := D.heightFunction_eq, level := D.level, level_strictMonoOn := D.level_strictMonoOn, level_pos := D.level_pos, level_lt_one := D.level_lt_one,
      level_regular := fun k hk => (S.withGradientLikeField_regularInteriorLevel_iff ξ' hξ' hgl).2 (D.level_regular k hk), level_mem_Icc := D.level_mem_Icc,
      level_lt_toFun_lt_level_succ := D.level_lt_toFun_lt_level_succ, toFun_lt_of_index_lt := D.toFun_lt_of_index_lt, coindex := D.coindex, add_coindex_succ_eq_finrank := D.add_coindex_succ_eq_finrank, succ_add_coindex_eq_finrank := D.succ_add_coindex_eq_finrank, coindex_add_eq := D.coindex_add_eq,
      chart := Ψn, chartRadius := D.chartRadius, sphereRadius := D.sphereRadius, criticalPointBelowLevel := CbN, criticalPointAboveLevel := AbN, unstableSphereRadii_chart := hRN, chart_stableSphereRadii := hR'N,
      value_add_finrank_mul_sq_lt_level_succ := D.value_add_finrank_mul_sq_lt_level_succ, level_lt_value_sub_finrank_mul_sq := D.level_lt_value_sub_finrank_mul_sq }
  have hSR : ∀ (k : ℕ) (hkn : k ≤ n), k ≠ K → ∀ p : T.CriticalPointOfIndex k,
      haveI := D₂.isRegularValue_level (k + 1) (by omega); haveI := D.isRegularValue_level (k + 1) (by omega)
      (D₂.criticalPointBelowLevel p).unstableSphere (D₂.chart p) (D₂.add_coindex_succ_eq_finrank k hkn) (D₂.unstableSphereRadii_chart p) = (D.criticalPointBelowLevel p).unstableSphere (D.chart p) (D.add_coindex_succ_eq_finrank k hkn) (D.unstableSphereRadii_chart p) := by
    intro k hkn hk p
    rcases Nat.lt_or_ge k K with hlt | hge
    · exact (D.criticalPointBelowLevel p).unstableSphere_withGradientLikeField S ξ' hξ' hgl hdown (D.add_coindex_succ_eq_finrank k hkn) (D.unstableSphereRadii_chart p) ((hdn_lo' k (by omega)).trans (D.level_lt_heightFunction p))
        (hdn_hi' k hlt) _ _ (hsyN p) _
    · have hgt : K < k := lt_of_le_of_ne hge (Ne.symm hk)
      refine (D.criticalPointBelowLevel p).unstableSphere_withGradientLikeField S ξ' hξ' hgl hup (D.add_coindex_succ_eq_finrank k hkn) (D.unstableSphereRadii_chart p) ?_ (hup_hi' k (by omega)) _ _ (hsyN p) _
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h | h
      · obtain ⟨z, hz, hidx⟩ := p
        subst h; exact (hhi1.trans hhi2).trans (hFq_gt ⟨z, hz, hidx⟩)
      · exact (hup_lo' k h (by omega)).trans (D.level_lt_heightFunction p)
  have hSL : ∀ (k : ℕ) (hkn : k ≤ n), k ≠ K → ∀ q : T.CriticalPointOfIndex (k + 1),
      haveI := D₂.isRegularValue_level (k + 1) (by omega); haveI := D.isRegularValue_level (k + 1) (by omega)
      (D₂.criticalPointAboveLevel q).stableSphere (D₂.chart q) (D₂.succ_add_coindex_eq_finrank k hkn) (D₂.chart_stableSphereRadii q) = (D.criticalPointAboveLevel q).stableSphere (D.chart q) (D.succ_add_coindex_eq_finrank k hkn) (D.chart_stableSphereRadii q) := by
    intro k hkn hk q
    rcases Nat.lt_or_ge k K with hlt | hge
    · refine (D.criticalPointAboveLevel q).stableSphere_withGradientLikeField S ξ' hξ' hgl hdown (D.succ_add_coindex_eq_finrank k hkn) (D.chart_stableSphereRadii q) (hdn_lo' (k + 1) (by omega)) ?_ _ _ (hsyN q) _
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with h | h
      · obtain ⟨z, hz, hidx⟩ := q
        subst h; exact (hFp_lt ⟨z, hz, hidx⟩).trans hlo1
      · exact (D.heightFunction_lt_level_succ q).trans ((D.level_le_level (show k + 1 + 1 ≤ K by omega) (by omega)).trans_lt (hcK_lt.trans hlo1))
    · have hgt : K < k := lt_of_le_of_ne hge (Ne.symm hk)
      exact (D.criticalPointAboveLevel q).stableSphere_withGradientLikeField S ξ' hξ' hgl hup (D.succ_add_coindex_eq_finrank k hkn) (D.chart_stableSphereRadii q) (hup_lo' (k + 1) (by omega) (by omega))
        ((D.heightFunction_lt_level_succ q).trans_le (by linarith [(D.level_mem_Icc (k + 1 + 1) (by omega)).2, S.margin_pos])) _ _ (hsyN q) _
  refine ⟨S₂, D₂, fun k hkn hk hold p q => ?_, fun p q => ?_⟩
  · have e1 := hSR k hkn hk p
    have e2 := hSL k hkn hk q
    have := hold p q
    rw [e1, e2]; exact this
  · have e1 : haveI := D₂.isRegularValue_level (K + 1) (by omega)
        (D₂.criticalPointBelowLevel p).unstableSphere (D₂.chart p) (D₂.add_coindex_succ_eq_finrank K hKn) (D₂.unstableSphereRadii_chart p) = (Cp' p).unstableSphere (Ψp' p) (D.add_coindex_succ_eq_finrank K hKn) (hRp' p) := by
      funext u; apply Subtype.ext
      show S₂.levelProjection b ((Ψn p).unstableChartMap (D.add_coindex_succ_eq_finrank K hKn) (D.sphereRadius p) u) = S₂.levelProjection b ((Ψp' p).unstableChartMap (D.add_coindex_succ_eq_finrank K hKn) (D.sphereRadius p) u)
      simp only [AdaptedChart.unstableChartMap]
      rw [show ⇑(Ψn p).chart.symm = ⇑(Ψp' p).chart.symm from by dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_index]]
    have e2 : haveI := D₂.isRegularValue_level (K + 1) (by omega)
        (D₂.criticalPointAboveLevel q).stableSphere (D₂.chart q) (D₂.succ_add_coindex_eq_finrank K hKn) (D₂.chart_stableSphereRadii q) = (Aq' q).stableSphere (Ψq' q) (D.succ_add_coindex_eq_finrank K hKn) (hRq' q) := by
      funext u; apply Subtype.ext
      show S₂.levelProjection b ((Ψn q).stableChartMap (D.succ_add_coindex_eq_finrank K hKn) (D.sphereRadius q) u) = S₂.levelProjection b ((Ψq' q).stableChartMap (D.succ_add_coindex_eq_finrank K hKn) (D.sphereRadius q) u)
      simp only [AdaptedChart.stableChartMap]
      rw [show ⇑(Ψn q).chart.symm = ⇑(Ψq' q).chart.symm from by dsimp only [Ψn]; rw [replaceAtIndexAndSucc_apply_succ]]
    rw [e1, e2]; exact htrK p q

theorem exists_spheresTransverseAtLevel_of_lt (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) (D : LevelChartData T S) :
    ∀ K : ℕ, ∃ (S₂ : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total)) (D₂ : LevelChartData T S₂), ∀ k (hkn : k ≤ n), k < K → D₂.SpheresTransverseAtLevel k hkn
  | 0 => ⟨S, D, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | K + 1 => by
    obtain ⟨S₁, D₁, h₁⟩ := exists_spheresTransverseAtLevel_of_lt htrans D K
    by_cases hKn : K ≤ n
    · obtain ⟨S₂, D₂, hpres, hK⟩ := D₁.exists_spheresTransverseAtLevel_preserving htrans K hKn
      refine ⟨S₂, D₂, fun k hkn hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | heq
      · exact hpres k hkn (Nat.ne_of_lt hlt) (h₁ k hkn hlt)
      · subst heq; exact hK
    · exact ⟨S₁, D₁, fun k hkn _ => h₁ k hkn (by omega)⟩

end HandleDecompositionData.LevelChartData

theorem exists_handleDecompositionData (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) (T : C.NondegenerateHeightFunction)
    (ξ : C.GradientLikeInteriorVectorField T.toFun) (oW : ContinuousTangentOrientation (n + 1) (ManifoldInterior n C.total))
    (hord : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz < T.index z' hz' → T.toFun z < T.toFun z')
    (hgen : ∀ z (hz : z ∈ T.criticalSet) z' (hz' : z' ∈ T.criticalSet), T.index z hz = T.index z' hz' → z ≠ z' →
      NoConnectingTrajectory ξ.vectorField ⟨z, T.criticalSet_subset_interior hz⟩ ⟨z', T.criticalSet_subset_interior hz'⟩)
    (hne : T.criticalSet.Nonempty) : ∃ ξ₁ : C.GradientLikeInteriorVectorField T.toFun, Nonempty (HandleDecompositionData T ξ₁ oW) := by
  obtain ⟨S, -, ⟨D⟩⟩ := HandleDecompositionData.exists_levelChartData T ξ hord hgen hne
  obtain ⟨S₂, D₂, htr⟩ := D.exists_spheresTransverseAtLevel_of_lt htrans (n + 1)
  have hgl : IsGradientAdaptedField (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) S₂.vectorField := D₂.heightFunction_eq ▸ S₂.isGradientLike
  exact ⟨⟨S₂.vectorField, S₂.contMDiff_vectorField, hgl⟩, ⟨D₂.toHandleDecompositionData rfl oW fun k hkn p q => htr k hkn (by omega) p q⟩⟩

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
