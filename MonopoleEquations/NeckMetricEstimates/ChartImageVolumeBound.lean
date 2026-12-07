import MonopoleEquations.NeckMetricEstimates.ChartVolumeDensity
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ChartVolumeDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem exists_injOn_measurable_partition [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X}
    {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (hL : G.IsLocalIsometry Ω W ψ e O) {D : Set RealFourSpace} (hD : MeasurableSet D) (hDW : D ⊆ W) :
    ∃ P : Fin 𝒜.numCharts × ℕ → Set RealFourSpace, Pairwise (Function.onFun Disjoint P) ∧ (∀ i, MeasurableSet (P i)) ∧
      D = ⋃ i, P i ∧ (∀ i, P i ⊆ W ∩ ψ ⁻¹' (𝒜.chart i.1).source) ∧ ∀ i, InjOn (𝒜.chart i.1 ∘ ψ) (P i) := by
  have hW : IsOpen W := hL.frame_isSmoothOn.isOpen
  set Db : Fin 𝒜.numCharts → Set RealFourSpace := fun b => D ∩ (W ∩ ψ ⁻¹' 𝒜.disjointPiece b) with hDbdef
  have hDb : ∀ b, MeasurableSet (Db b) := fun b =>
    hD.inter (measurableSet_inter_preimage hW hL.continuousOn (DisjointPieceVolume.measurableSet_disjointPiece 𝒜 b))
  have hDbs : ∀ b, Db b ⊆ W ∩ ψ ⁻¹' (𝒜.chart b).source := fun b x hx =>
    ⟨hx.2.1, DisjointPieceVolume.disjointPiece_subset_source 𝒜 b hx.2.2⟩
  have hder : ∀ b, ∀ x ∈ Db b,
      HasFDerivWithinAt (𝒜.chart b ∘ ψ) (fderiv ℝ (𝒜.chart b ∘ ψ) x) (Db b) x := fun b x hx =>
    (hasFDerivAt_chart_comp hL b (hDbs b hx)).hasFDerivWithinAt
  choose t A ht using fun b => exists_partition_approximatesLinearOn_of_hasFDerivWithinAt
    (𝒜.chart b ∘ ψ) (Db b) (fun x => fderiv ℝ (𝒜.chart b ∘ ψ) x) (hder b) inverseStabilityRadius inverseStabilityRadius_ne_zero
  refine ⟨fun i => Db i.1 ∩ t i.1 i.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨b, k⟩ ⟨c, l⟩ hne
    by_cases hbc : b = c
    · subst hbc
      have hkl : k ≠ l := fun h => hne (by rw [h])
      exact ((ht b).1 hkl).mono inter_subset_right inter_subset_right
    · rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      exact Set.disjoint_left.1 (DisjointPieceVolume.pairwise_disjoint_disjointPiece 𝒜 hbc) hx.1.2.2 hx'.1.2.2
  · exact fun i => (hDb _).inter ((ht _).2.1 _)
  · ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := DisjointPieceVolume.exists_mem_disjointPiece 𝒜 (ψ x)
      have hxD : x ∈ Db b := ⟨hx, hDW hx, hb⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((ht b).2.2.1 hxD)
      exact mem_iUnion.2 ⟨(b, k), hxD, hk⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hi.1.1
  · exact fun i x hx => hDbs i.1 hx.1
  · rintro ⟨b, k⟩
    rcases (Db b).eq_empty_or_nonempty with h | h
    · intro x hx; simp only [h, empty_inter] at hx; exact hx.elim
    · obtain ⟨y, hy, hyA⟩ := (ht b).2.2.2.2 h k
      apply injOn_of_approximatesLinearOn (A := A b k)
      · rw [hyA]; exact fderiv_chart_comp_isInvertible hL b (hDbs b hy)
      · exact (ht b).2.2.2.1 k

theorem lintegral_image_eq_lintegral_volumeDensity [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [Fact VolumeRestrictChartEq] {𝒜 : FiniteAtlas X}
    (G : OrthonormalFrameMetric 𝒜) {Ω : Set X}
    {W : Set RealFourSpace} {ψ : RealFourSpace → X} {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (hL : G.IsLocalIsometry Ω W ψ e O) (b : Fin 𝒜.numCharts) {P : Set RealFourSpace} (hP : MeasurableSet P)
    (hPs : P ⊆ W ∩ ψ ⁻¹' (𝒜.chart b).source) (hinj : InjOn (𝒜.chart b ∘ ψ) P) {u : X → ℝ≥0∞}
    (hu : Measurable u) :
    MeasurableSet (ψ '' P) ∧
      ∫⁻ p in ψ '' P, u p ∂G.frameVolumeMeasure = ∫⁻ x in P, u (ψ x) * ENNReal.ofReal (e.volumeDensity x) := by
  have hψinj : InjOn ψ P := fun x hx y hy h => hinj hx hy (by simp only [Function.comp, h])
  have hS : MeasurableSet (ψ '' P) :=
    hP.image_of_continuousOn_injOn (hL.continuousOn.mono fun x hx => (hPs hx).1) hψinj
  have hSs : ψ '' P ⊆ (𝒜.chart b).source := by rintro _ ⟨x, hx, rfl⟩; exact (hPs hx).2
  refine ⟨hS, ?_⟩
  rw [ChartMeasureIntegration.setLIntegral_eq_lintegral_chart_image G b hu hS hSs, ← image_comp,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP
      (fun x hx => (hasFDerivAt_chart_comp hL b (hPs hx)).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun hP (fun x hx => ?_)
  simp only [Function.comp]
  rw [(𝒜.chart b).left_inv (hPs hx).2, volumeDensity_eq_abs_det_mul hL b (hPs hx), ENNReal.ofReal_mul (abs_nonneg _)]
  simp only [Function.comp]
  ring

theorem tsum_indicator_image_le_mul {ι : Type} {P : ι → Set RealFourSpace} (hdisj : Pairwise (Function.onFun Disjoint P))
    {D : Set RealFourSpace} (hPD : ∀ i, P i ⊆ D) {ψ : RealFourSpace → X} {m : ℕ} (hm : MultiplicityLe ψ D m)
    (u : X → ℝ≥0∞) (p : X) : ∑' i, (ψ '' P i).indicator u p ≤ m * u p := by
  classical
  have h1 : ∀ i, (ψ '' P i).indicator u p = (if p ∈ ψ '' P i then (1 : ℝ≥0∞) else 0) * u p := by
    intro i; by_cases h : p ∈ ψ '' P i <;> simp [h]
  simp_rw [h1, ENNReal.tsum_mul_right]
  gcongr
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [Finset.sum_boole]
  have hc : (((s.filter fun i => p ∈ ψ '' P i).card : ℕ) : ℕ∞) ≤ m := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine le_trans (Set.encard_le_encard_of_injOn (t := D ∩ ψ ⁻¹' {p})
      (f := fun i => if h : p ∈ ψ '' P i then h.choose else 0) ?_ ?_) (hm p)
    · intro i hi
      have hi' : p ∈ ψ '' P i := (Finset.mem_filter.1 hi).2
      simp only [dif_pos hi']
      exact ⟨hPD i hi'.choose_spec.1, hi'.choose_spec.2⟩
    · intro i hi j hj hij
      have hi' : p ∈ ψ '' P i := (Finset.mem_filter.1 hi).2
      have hj' : p ∈ ψ '' P j := (Finset.mem_filter.1 hj).2
      simp only [dif_pos hi', dif_pos hj'] at hij
      by_contra hne
      have := hdisj hne
      rw [Function.onFun, Set.disjoint_left] at this
      exact this hi'.choose_spec.1 (hij ▸ hj'.choose_spec.1)
  have hc' : (s.filter fun i => p ∈ ψ '' P i).card ≤ m := by exact_mod_cast hc
  exact_mod_cast hc'

end ChartVolumeDecomposition
end MonopoleEquations
