import MonopoleEquations.BubblingCompactness.StarConvexVisibleSet
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace LocalDataLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

theorem exists_convex_nhds_segment_of_starConvex {U : Set RealFourSpace} (hU : IsOpen U) {q x : RealFourSpace} (hst : StarConvex ℝ q U) (hx : x ∈ U) :
    ∃ ρ > 0, ∃ (W K : Set RealFourSpace) (R : ℝ), IsOpen W ∧ StarConvex ℝ q W ∧ q ∈ W ∧ Convex ℝ W ∧
      ball x ρ ⊆ W ∧ W ⊆ K ∧ IsCompact K ∧ K ⊆ U ∧ W ⊆ ball q R := by
  have hc := isCompact_segment q x
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hU (hst.segment_subset hx)
  have hq : q ∈ thickening δ (segment ℝ q x) :=
    self_subset_thickening hδ _ (left_mem_segment ℝ q x)
  have hcv := (convex_segment q x).thickening δ
  obtain ⟨R, hR⟩ := (hc.cthickening (r := δ)).isBounded.subset_ball q
  exact ⟨δ, hδ, thickening δ (segment ℝ q x), cthickening δ (segment ℝ q x), R, isOpen_thickening,
    hcv.starConvex hq, hq, hcv, ball_subset_thickening (right_mem_segment ℝ q x) δ,
    thickening_subset_cthickening _ _, hc.cthickening, hsub,
    (thickening_subset_cthickening _ _).trans hR⟩

theorem tendstoSmoothLocally_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {U : Set RealFourSpace} (hU : IsOpen U) : TendstoSmoothLocally l U (fun _ => (0 : RealFourSpace → W)) 0 := by
  refine ⟨hU, contDiffOn_const, fun x _ k => ⟨1, one_pos, fun ε hε => ?_⟩⟩
  exact Eventually.of_forall fun _ => ⟨contDiffOn_const, fun j _ y _ => by simp [hε.le]⟩

theorem tendstoSmoothLocally_coframe [Fact EquationsPassToSmoothLimit] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)
    (hP : P.IsQuaternionicUnitary) {l : Ultrafilter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (he' : e'.IsSmoothOn U) (he : TendstoSmoothLocally (l : Filter ι) U e e') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).coframe) e'.coframe :=
  ((Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ι l (fun n => (⟨U, e n, 0, 0⟩ : LocalConfiguration r s V))
    ⟨U, e', 0, 0⟩ he' he (tendstoSmoothLocally_zero he'.isOpen) (tendstoSmoothLocally_zero he'.isOpen)).2.2.2.2.2.2.1

theorem uniformlyBoundedFrames_of_tendstoSmoothLocally {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (he : TendstoSmoothLocally l U e e') (hco : TendstoSmoothLocally l U (fun n => (e n).coframe) e'.coframe)
    {W K : Set RealFourSpace} (hWK : W ⊆ K) (hK : IsCompact K) (hKU : K ⊆ U)
    (hsm : ∀ᶠ n in l, (e n).IsSmoothOn W) : UniformlyBoundedFrames l (fun _ => W) e := by
  intro k
  obtain ⟨O, hO, hKO, C, hC⟩ := he.locallyUniformContDiffBounded.exists_isOpen_uniformContDiffBound_of_isCompact hKU hK k
  obtain ⟨O', hO', hKO', C', hC'⟩ := hco.locallyUniformContDiffBounded.exists_isOpen_uniformContDiffBound_of_isCompact hKU hK 0
  refine ⟨max C C', ?_⟩
  filter_upwards [hC, hC', hsm] with n hn hn' hs
  refine ⟨hs, fun y hy => ⟨?_, fun j hj => ?_⟩⟩
  · have h0 := hn'.2.2 0 le_rfl y (hKO' (hWK hy))
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (le_max_right _ _)
  · exact (hn.2.2 j hj y (hKO (hWK hy))).trans (le_max_left _ _)

theorem sum_smul_cotangentTensorMap_eq_zero_of_tendsto {l : Filter ι} [l.NeBot] {c : ι → RealFourSpace →L[ℝ] RealFourSpace} {c' : RealFourSpace →L[ℝ] RealFourSpace}
    {a : ι → CotangentTensor (InfinitesimalGaugeAlgebra r s)} {a' : CotangentTensor (InfinitesimalGaugeAlgebra r s)} (hc : Tendsto c l (𝓝 c'))
    (ha : Tendsto a l (𝓝 a')) (v : RealFourSpace)
    (h : ∀ᶠ n in l, ∑ m, v m • pullbackTensorMap (c n) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (a n) m = 0) :
    ∑ m, v m • pullbackTensorMap c' (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) a' m = 0 := by
  have key : ∀ (c : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)),
      ∑ m, v m • pullbackTensorMap c (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) a m =
        ∑ m, v m • ∑ j, (c (EuclideanSpace.single m 1) j) • a j := by
    intro c a
    simp [pullbackTensorMap]
  have hcont : Continuous fun p : (RealFourSpace →L[ℝ] RealFourSpace) × CotangentTensor (InfinitesimalGaugeAlgebra r s) =>
      ∑ m, v m • ∑ j, (p.1 (EuclideanSpace.single m 1) j) • p.2 j := by
    fun_prop
  have ht := (hcont.tendsto (c', a')).comp (hc.prodMk_nhds ha)
  simp only [key] at h ⊢
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h.mono fun n hn => ?_))
  exact hn.symm

end LocalDataLimit
end MonopoleEquations
