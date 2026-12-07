import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UltrafilterSmoothLimit

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def ultrafilterPointwiseLimit {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Ultrafilter ι) (f : ι → E → W)
    (y : E) : W := limUnder (l : Filter ι) (fun n => f n y)

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem tendsto_ultrafilterPointwiseLimit (l : Ultrafilter ι) (U : Set E) (f : ι → E → W) (hf : LocallyUniformContDiffBounded (l : Filter ι) U f)
    {y : E} (hy : y ∈ U) : Tendsto (fun n => f n y) (l : Filter ι) (𝓝 (ultrafilterPointwiseLimit l f y)) := by
  obtain ⟨ρ, hρ, C, hC⟩ := hf y hy 0
  have hev : ∀ᶠ n in (l : Filter ι), f n y ∈ closedBall (0 : W) C := by
    filter_upwards [hC] with n hn
    have := hn.2.2 0 le_rfl y (mem_ball_self hρ)
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : W) C).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => f n y) l) (by
      rw [Ultrafilter.coe_map, le_principal_iff]; exact hev)
  rw [Ultrafilter.coe_map] at ha
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem locallyUniformContDiffBounded_fderiv (l : Ultrafilter ι) (U : Set E) (f : ι → E → W)
    (hf : LocallyUniformContDiffBounded (l : Filter ι) U f) : LocallyUniformContDiffBounded (l : Filter ι) U (fun n => fderiv ℝ (f n)) := by
  intro x hx k
  obtain ⟨ρ, hρ, C, hC⟩ := hf x hx (k + 1)
  refine ⟨ρ, hρ, C, ?_⟩
  filter_upwards [hC] with n hn
  refine ⟨hn.1, hn.2.1.fderiv_of_isOpen hn.1 (by simp), fun j hj y hy => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hn.2.2 (j + 1) (by omega) y hy

theorem exists_ball_tendstoUniformlyOn_ultrafilterPointwiseLimit (l : Ultrafilter ι) (U : Set E) (f : ι → E → W) (hU : IsOpen U)
    (hf : LocallyUniformContDiffBounded (l : Filter ι) U f) {x : E} (hx : x ∈ U) :
    ∃ ρ > 0, ball x ρ ⊆ U ∧ TendstoUniformlyOn f (ultrafilterPointwiseLimit l f) (l : Filter ι) (ball x ρ) := by
  obtain ⟨ρ1, hρ1, C, hC⟩ := hf x hx 1
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  set R := min ρ1 δ with hR
  have hRpos : 0 < R := lt_min hρ1 hδ
  have hRU : ball x R ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hδU
  have hR1 : ball x R ⊆ ball x ρ1 := ball_subset_ball (min_le_left _ _)
  have hlip : ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R, ∀ z ∈ ball x R,
      ‖f n y - f n z‖ ≤ |C| * ‖y - z‖ := by
    filter_upwards [hC] with n hn
    intro y hy z hz
    have hd : ∀ w ∈ ball x ρ1, DifferentiableAt ℝ (f n) w := fun w hw =>
      ((hn.2.1.differentiableOn (by simp)) w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    have hb : ∀ w ∈ ball x ρ1, ‖fderiv ℝ (f n) w‖ ≤ C := fun w hw => by
      rw [← norm_iteratedFDeriv_one]; exact hn.2.2 1 le_rfl w hw
    exact ((convex_ball x ρ1).norm_image_sub_le_of_norm_fderiv_le hd hb (hR1 hz) (hR1 hy)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hlipL : ∀ y ∈ ball x R, ∀ z ∈ ball x R, ‖ultrafilterPointwiseLimit l f y - ultrafilterPointwiseLimit l f z‖ ≤ |C| * ‖y - z‖ := by
    intro y hy z hz
    have ht := ((tendsto_ultrafilterPointwiseLimit l U f hf (hRU hy)).sub (tendsto_ultrafilterPointwiseLimit l U f hf (hRU hz))).norm
    exact le_of_tendsto ht (by filter_upwards [hlip] with n hn using hn y hy z hz)
  refine ⟨R / 2, half_pos hRpos, (ball_subset_ball (by linarith)).trans hRU, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η := ε / (3 * (|C| + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hCη : |C| * η ≤ ε / 3 := by
    have : |C| * η ≤ (|C| + 1) * η := by
      apply mul_le_mul_of_nonneg_right _ hηpos.le; linarith
    have h2 : (|C| + 1) * η = ε / 3 := by rw [hη]; field_simp
    linarith
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall x (R / 2)) hηpos
  have hsub : closedBall x (R / 2) ⊆ ball x R := closedBall_subset_ball (by linarith)
  have hpt : ∀ᶠ n in (l : Filter ι), ∀ z ∈ t, dist (f n z) (ultrafilterPointwiseLimit l f z) < ε / 3 := by
    rw [htf.eventually_all]
    intro z hz
    exact (Metric.tendsto_nhds.1 (tendsto_ultrafilterPointwiseLimit l U f hf (hRU (hsub (hts hz))))) _ (by positivity)
  filter_upwards [hpt, hlip] with n hn hn'
  intro y hy
  have hyc : y ∈ closedBall x (R / 2) := ball_subset_closedBall hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov hyc)
  have hzR := hsub (hts hz)
  have hyR := hsub hyc
  have h1 := hlipL y hyR z hzR
  have h2 := hn' z hzR y hyR
  have h3 := hn z hz
  have hyz' : ‖y - z‖ < η := by rw [← dist_eq_norm]; exact hyz
  have hzy' : ‖z - y‖ < η := by rw [norm_sub_rev]; exact hyz'
  have e1 : |C| * ‖y - z‖ ≤ |C| * η := mul_le_mul_of_nonneg_left hyz'.le (abs_nonneg C)
  have e2 : |C| * ‖z - y‖ ≤ |C| * η := by rw [norm_sub_rev]; exact e1
  rw [dist_eq_norm] at h3 ⊢
  calc ‖ultrafilterPointwiseLimit l f y - f n y‖ = ‖(ultrafilterPointwiseLimit l f y - ultrafilterPointwiseLimit l f z) + (ultrafilterPointwiseLimit l f z - f n z) + (f n z - f n y)‖ := by
        congr 1; abel
    _ ≤ ‖ultrafilterPointwiseLimit l f y - ultrafilterPointwiseLimit l f z‖ + ‖ultrafilterPointwiseLimit l f z - f n z‖ + ‖f n z - f n y‖ := norm_add₃_le
    _ < ε := by rw [norm_sub_rev (ultrafilterPointwiseLimit l f z)]; linarith

theorem hasFDerivAt_ultrafilterPointwiseLimit (l : Ultrafilter ι) (U : Set E) (f : ι → E → W) (hU : IsOpen U)
    (hf : LocallyUniformContDiffBounded (l : Filter ι) U f) {y : E} (hy : y ∈ U) :
    HasFDerivAt (ultrafilterPointwiseLimit l f) (ultrafilterPointwiseLimit l (fun n => fderiv ℝ (f n)) y) y := by
  set F : ι → E → (E →L[ℝ] W) := fun n => fderiv ℝ (f n)
  have hF : LocallyUniformContDiffBounded (l : Filter ι) U F := locallyUniformContDiffBounded_fderiv l U f hf
  obtain ⟨ρ, hρ, -, hu⟩ := exists_ball_tendstoUniformlyOn_ultrafilterPointwiseLimit l U F hU hF hy
  obtain ⟨ρ1, hρ1, C, hC⟩ := hf y hy 1
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := f) (f' := F) (g' := ultrafilterPointwiseLimit l F)
    (hu.tendstoUniformlyOnFilter.mono_right (le_principal_iff.2 (ball_mem_nhds y hρ))) ?_ ?_
  · have h1 : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (f n) (ball y ρ1) := by
      filter_upwards [hC] with n hn using hn.2.1
    filter_upwards [h1.prod_mk (ball_mem_nhds y hρ1)] with p hp
    exact (((hp.1.differentiableOn (by simp)) p.2 hp.2).differentiableAt
      (isOpen_ball.mem_nhds hp.2)).hasFDerivAt
  · filter_upwards [hU.mem_nhds hy] with z hz using tendsto_ultrafilterPointwiseLimit l U f hf hz
end

theorem norm_iteratedFDeriv_zero_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (a b : E → W) (y : E) :
    ‖iteratedFDeriv ℝ 0 a y - iteratedFDeriv ℝ 0 b y‖ = ‖a y - b y‖ := by
  rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem contDiffOn_limit_and_iteratedFDeriv_converge (l : Ultrafilter ι) (k : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (U : Set E) (f : ι → E → W), IsOpen U → LocallyUniformContDiffBounded (l : Filter ι) U f →
    ContDiffOn ℝ k (ultrafilterPointwiseLimit l f) U ∧ ∀ x ∈ U, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ n in (l : Filter ι),
      ∀ j ≤ k, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j (ultrafilterPointwiseLimit l f) y‖ ≤ ε := by
  induction k with
  | zero =>
    intro W _ _ _ U f hU hf
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      exact fun y hy => (hasFDerivAt_ultrafilterPointwiseLimit l U f hU hf hy).continuousAt.continuousWithinAt
    · obtain ⟨ρ, hρ, -, hu⟩ := exists_ball_tendstoUniformlyOn_ultrafilterPointwiseLimit l U f hU hf hx
      refine ⟨ρ, hρ, fun ε hε => ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn
      intro j hj y hy
      obtain rfl : j = 0 := by omega
      rw [norm_iteratedFDeriv_zero_sub]
      have := hn y hy
      rw [dist_eq_norm, norm_sub_rev] at this
      exact this.le
  | succ k ih =>
    intro W _ _ _ U f hU hf
    set F : ι → E → (E →L[ℝ] W) := fun n => fderiv ℝ (f n) with hFdef
    have hF : LocallyUniformContDiffBounded (l : Filter ι) U F := locallyUniformContDiffBounded_fderiv l U f hf
    obtain ⟨ihc, ihconv⟩ := ih (E →L[ℝ] W) U F hU hF
    have hder : ∀ y ∈ U, HasFDerivAt (ultrafilterPointwiseLimit l f) (ultrafilterPointwiseLimit l F y) y := fun y hy =>
      hasFDerivAt_ultrafilterPointwiseLimit l U f hU hf hy
    have hfd : EqOn (fderiv ℝ (ultrafilterPointwiseLimit l f)) (ultrafilterPointwiseLimit l F) U := fun y hy => (hder y hy).fderiv
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, fun h => ?_,
        ihc.congr hfd⟩
      exact absurd h (by simp)
    · obtain ⟨ρ0, hρ0, hρ0U, hu⟩ := exists_ball_tendstoUniformlyOn_ultrafilterPointwiseLimit l U f hU hf hx
      obtain ⟨ρ1, hρ1, h1⟩ := ihconv x hx
      refine ⟨min ρ0 ρ1, lt_min hρ0 hρ1, fun ε hε => ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε, h1 ε hε] with n hn0 hn1
      intro j hj y hy
      have hy0 : y ∈ ball x ρ0 := ball_subset_ball (min_le_left _ _) hy
      have hy1 : y ∈ ball x ρ1 := ball_subset_ball (min_le_right _ _) hy
      rcases j with _ | i
      · rw [norm_iteratedFDeriv_zero_sub]
        have := hn0 y hy0
        rw [dist_eq_norm, norm_sub_rev] at this
        exact this.le
      · rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
          Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
        have heq : iteratedFDeriv ℝ i (fun z => fderiv ℝ (ultrafilterPointwiseLimit l f) z) y =
            iteratedFDeriv ℝ i (ultrafilterPointwiseLimit l F) y := by
          have : (fun z => fderiv ℝ (ultrafilterPointwiseLimit l f) z) =ᶠ[𝓝 y] ultrafilterPointwiseLimit l F := by
            filter_upwards [hU.mem_nhds (hρ0U hy0)] with z hz using hfd hz
          exact (Filter.EventuallyEq.iteratedFDeriv ℝ this i).eq_of_nhds
        rw [heq]
        exact hn1 i (by omega) y hy1

end UltrafilterSmoothLimit

open UltrafilterSmoothLimit in
theorem smoothLocalCompactness : SmoothLocalCompactness := by
  intro ι E W _ _ _ _ _ _ l U f hU hf
  refine ⟨ultrafilterPointwiseLimit l f, hU, contDiffOn_infty.2 fun k => (contDiffOn_limit_and_iteratedFDeriv_converge l k W U f hU hf).1, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := (contDiffOn_limit_and_iteratedFDeriv_converge l k W U f hU hf).2 x hx
  obtain ⟨ρ', hρ', C, hC⟩ := hf x hx k
  refine ⟨min ρ ρ', lt_min hρ hρ', fun ε hε => ?_⟩
  filter_upwards [h ε hε, hC] with n hn hn'
  refine ⟨hn'.2.1.mono (ball_subset_ball (min_le_right _ _)), fun j hj y hy => ?_⟩
  exact hn j hj y (ball_subset_ball (min_le_left _ _) hy)

instance instFactSmoothLocalCompactness : Fact SmoothLocalCompactness := ⟨smoothLocalCompactness⟩

end MonopoleEquations
