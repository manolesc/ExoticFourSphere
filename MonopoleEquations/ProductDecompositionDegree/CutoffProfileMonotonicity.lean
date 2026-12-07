import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffProfileMonotonicity

lemma strictAntiOn_decreasingProfile (f : InterpolationProfile) : StrictAntiOn f.decreasingProfile (Iic f.transitionPoint) := by
  have hc : Continuous f.decreasingProfile := f.contDiff_profiles.1.continuous
  apply strictAntiOn_of_deriv_neg (convex_Iic _) hc.continuousOn
  intro x hx
  rw [interior_Iic] at hx
  exact f.deriv_profile_neg_of_lt x hx

lemma decreasingProfile_nonneg (f : InterpolationProfile) (x : ℝ) : 0 ≤ f.decreasingProfile x := by
  rcases le_or_gt f.transitionPoint x with h | h
  · rw [f.profile_eq_zero_of_le x h]
  · have := strictAntiOn_decreasingProfile f (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
    rw [f.profile_eq_zero_of_le _ le_rfl] at this
    exact this.le

lemma unitLevelPoint_le_of_decreasingProfile_le_one (f : InterpolationProfile) {x : ℝ} (h : f.decreasingProfile x ≤ 1) : f.unitLevelPoint ≤ x := by
  by_contra hx
  push Not at hx
  have h2 : f.unitLevelPoint < f.transitionPoint := f.thresholds_pos_lt.2.1.trans f.thresholds_pos_lt.2.2.1
  have := strictAntiOn_decreasingProfile f (mem_Iic.2 (hx.le.trans h2.le)) (mem_Iic.2 h2.le) hx
  rw [f.profile_values_at_thresholds.1] at this
  linarith

lemma eq_unitLevelPoint_of_decreasingProfile_eq_one (f : InterpolationProfile) {x : ℝ} (h : f.decreasingProfile x = 1) : x = f.unitLevelPoint := by
  have h2 : f.unitLevelPoint < f.transitionPoint := f.thresholds_pos_lt.2.1.trans f.thresholds_pos_lt.2.2.1
  have hx : x ≤ f.transitionPoint := by
    by_contra hx
    push Not at hx
    rw [f.profile_eq_zero_of_le x hx.le] at h
    norm_num at h
  exact (strictAntiOn_decreasingProfile f).injOn (mem_Iic.2 hx) (mem_Iic.2 h2.le) (h.trans f.profile_values_at_thresholds.1.symm)

lemma increasingCutoff_eq_zero_of_le (f : InterpolationProfile) {x : ℝ} (h : x ≤ f.transitionPoint) : f.increasingCutoff x = 0 := by
  obtain ⟨h0, -, hiff, -⟩ := f.increasingCutoff_mem_unitInterval x
  exact le_antisymm (not_lt.1 fun h' => (not_lt.2 h) (hiff.1 h')) h0

lemma toBlockWeightedExtension_blockWeight_nonneg {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : InterpolationProfile)
    (π : Fin 3 → V →L[ℝ] V) (Ω : Set (ℝ × (Fin 3 → ℝ))) (n : Fin 3 → ℝ) (β : Fin 3) :
    0 ≤ (f.toBlockWeightedExtension π Ω).blockWeight n β := by
  fin_cases β
  · simp [InterpolationProfile.toBlockWeightedExtension]
  · exact mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1
  · exact mul_nonneg (f.increasingCutoff_mem_unitInterval _).1 (f.decreasingCutoff_mem_unitInterval _).1

lemma apply_sum_smul_of_orthogonal_idempotents {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {π : Fin 3 → V →L[ℝ] V}
    (hid : ∀ β, π β * π β = π β) (hπ : ∀ β β', β ≠ β' → π β * π β' = 0) (g : Fin 3 → ℝ) (β : Fin 3)
    (v : V) : π β ((∑ β', g β' • π β') v) = g β • π β v := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul]
  refine (Finset.sum_eq_single β ?_ ?_).trans ?_
  · intro b _ hb
    rw [← ContinuousLinearMap.mul_apply, hπ β b (Ne.symm hb), ContinuousLinearMap.zero_apply, smul_zero]
  · simp
  · rw [← ContinuousLinearMap.mul_apply, hid β]

end CutoffProfileMonotonicity
end MonopoleEquations

namespace MonopoleEquations
open CutoffProfileMonotonicity

theorem interpolationSolutions_rescale_and_restrict [Fact WeightedSolutionRescalesToUnweighted] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact MetricNotionsCongrOfFrameEqOn] : InterpolationSolutionsRescaleAndRestrict := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P π f Ω B M τ c hV hB hsol n hn w hw Φ hΦ
  have hκ : f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1 = 0 := by
    have := congrFun hsol.constraint_eq_zero (show Fin (f.toBlockWeightedExtension π Ω).numConstraints from (0 : Fin 1))
    rw [← hn] at this
    simpa [InterpolationProfile.toBlockWeightedExtension] using this
  have hw1 : w 1 = f.increasingCutoff (n 1) * f.decreasingCutoff (n 2) := by rw [hw]; rfl
  have hw2 : w 2 = f.increasingCutoff (n 2) * f.decreasingCutoff (n 1) := by rw [hw]; rfl
  have hwn : ∀ β, 0 ≤ w β := fun β => by rw [hw]; exact toBlockWeightedExtension_blockWeight_nonneg f π Ω n β
  have hE := @Fact.out WeightedSolutionRescalesToUnweighted _
  have hEP := hE M (f.toBlockWeightedExtension π Ω) hV hB (toBlockWeightedExtension_blockWeight_nonneg f π Ω)
  have hπ : ∀ β β', β ≠ β' → π β * π β' = 0 := hEP.1
  have h7 : ∀ β a x, π β (Φ a x) = √(w β) • π β (c.matterField a x) := by
    intro β a x
    have hrt : (f.toBlockWeightedExtension π Ω).sqrtWeightOperator n = ∑ β', √(w β') • π β' := by rw [hw]; rfl
    rw [hΦ]
    show π β ((f.toBlockWeightedExtension π Ω).sqrtWeightOperator n (c.matterField a x)) = _
    rw [hrt]
    exact apply_sum_smul_of_orthogonal_idempotents (fun β => (hB.isEquivariantProjection β).1) hπ _ β _
  have hsol0 : M.IsSolution τ 0 ⟨c.potential, Φ⟩ := by
    rw [hΦ, hn]
    exact hEP.2.2.2.1 τ 0 c hsol
  have h2lt : f.unitLevelPoint ≤ f.halfLevelPoint := f.thresholds_pos_lt.2.1.le
  refine ⟨unitLevelPoint_le_of_decreasingProfile_le_one f (by linarith [decreasingProfile_nonneg f (n 2)]), unitLevelPoint_le_of_decreasingProfile_le_one f (by linarith [decreasingProfile_nonneg f (n 1)]),
    fun h => by rw [hw1, increasingCutoff_eq_zero_of_le f h, zero_mul], fun h => by rw [hw2, increasingCutoff_eq_zero_of_le f h, zero_mul], ?_, ?_, ?_,
    h7, ?_, hsol0, ?_⟩
  · intro h
    have h2 : n 2 = f.unitLevelPoint := eq_unitLevelPoint_of_decreasingProfile_eq_one f (by rw [f.profile_eq_zero_of_le _ h] at hκ; linarith)
    exact ⟨h2, by rw [hw1, h2, (f.decreasingCutoff_mem_unitInterval _).2.2.1 h2lt, mul_one]⟩
  · intro h
    exact eq_unitLevelPoint_of_decreasingProfile_eq_one f (by rw [f.profile_eq_zero_of_le _ h] at hκ; linarith)
  · intro β hβ
    by_contra hne
    push Not at hne
    apply hβ.ne'
    have hnβ : n β = M.frameGeometry.integral (fun a x => ‖π β (c.matterField a x)‖ ^ 2) := by rw [hn]; rfl
    rw [hnβ]
    have : (fun p => 𝒜.globalize (fun a x => ‖π β (c.matterField a x)‖ ^ 2) p) = fun _ => (0 : ℝ) := by
      funext p
      simp only [FiniteAtlas.globalize]
      rw [hne _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec)]
      simp
    simp only [OrthonormalFrameMetric.integral]
    rw [this]
    simp
  · intro β
    have hnβ : n β = M.frameGeometry.integral (fun a x => ‖π β (c.matterField a x)‖ ^ 2) := by rw [hn]; rfl
    have : (fun a x => ‖π β (Φ a x)‖ ^ 2) = fun a x => w β * ‖π β (c.matterField a x)‖ ^ 2 := by
      funext a x
      rw [h7, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hwn β)]
    rw [this, hnβ]
    simp only [OrthonormalFrameMetric.integral, FiniteAtlas.globalize]
    rw [MeasureTheory.integral_const_mul]
  · intro s' V' _ _ _ P' σ ι ρ B' M' i j hV' hsub hres he hij hιρ hwj
    have hsum : ∀ v, π 0 v + π 1 v + π 2 v = v := by
      intro v
      have := congrArg (fun T : V →L[ℝ] V => T v) hB.sum_eq_one
      simpa [Fin.sum_univ_three] using this
    have hj0 : ∀ a x, π j (Φ a x) = 0 := by
      intro a x
      rw [h7, hwj, Real.sqrt_zero, zero_smul]
    have hfix : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ι (ρ (Φ a x)) = Φ a x := by
      intro a x _
      rw [← ContinuousLinearMap.comp_apply, hιρ, ContinuousLinearMap.add_apply]
      have := hsum (Φ a x)
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hj0 a x, add_zero] at this
      · rwa [hj0 a x, add_zero] at this
    have hRB := @Fact.out BundlesRestrictAndExtend _
    have hRS0 := @Fact.out SolutionsRestrictToSubrepresentation _
    have hMC0 := @Fact.out MetricNotionsCongrOfFrameEqOn _
    obtain ⟨M'', hM''⟩ := ((hRB hV hV' hsub).2.2 B B' hres).1 M
    have hRS := hRS0 hV hV' hsub M M'' hres hM''
    have heq : 𝒜.EqOnTargets M''.frame M'.frame := by
      rw [hM'']
      intro a x hx
      exact (he a hx).symm
    have hMC := hMC0 X 𝒜 r s' V' P' B' M'' M' hV' heq
    have hs'' := (hRS.2.2.2.2.2.2 τ 0 ⟨c.potential, Φ⟩ hsol0.isSmoothConfiguration hfix).1 hsol0
    have h0 : (fun a x => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) ((0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x)) = 0 := by
      funext a x
      simp
    rw [h0] at hs''
    refine ⟨hMC.2.1 _ _ _ hs''.1, fun φ => ?_⟩
    have hp := hRS.1 c.potential hsol0.isSmoothConfiguration.isConnection
    rw [← hp.2 φ]
    exact (hMC.1 _ hp.1).2 φ

instance instFactInterpolationSolutionsRescaleAndRestrict [Fact WeightedSolutionRescalesToUnweighted] [Fact SolutionsRestrictToSubrepresentation]
    [Fact BundlesRestrictAndExtend] [Fact MetricNotionsCongrOfFrameEqOn] : Fact InterpolationSolutionsRescaleAndRestrict := ⟨interpolationSolutions_rescale_and_restrict⟩

end MonopoleEquations
