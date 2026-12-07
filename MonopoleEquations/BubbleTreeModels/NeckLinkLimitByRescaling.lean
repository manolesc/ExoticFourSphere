import MonopoleEquations.BubbleTreeModels.NeckRescalingMap
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ}

theorem add_apply_smul_eq_rescalingMap {e : Frame} {w y Y : RealFourSpace} {μ lm sc : ℝ} {p1 : ℍ × ℍ} [Fact LeftRightMulIsDoubleCover] (hp1 : ‖p1.1‖ = 1)
    (hp2 : ‖p1.2‖ = 1) (hw : (e w).IsInvertible) (hμ : μ ≠ 0) (hy : y = rescalingMap e w μ p1 Y) (h : ℍ) (zz : RealFourSpace) :
    y + (lm • (e y ∘L leftRightMulCLM h 1)) (sc • zz) = rescalingMap e w μ p1
      (Y + (lm / μ) • leftRightMulCLM p1.1 p1.2 ((e w).inverse (e y (leftRightMulCLM h 1 (sc • zz))))) := by
  have e1 : ∀ v, leftRightMulCLM (star p1.1) (star p1.2) (leftRightMulCLM p1.1 p1.2 v) = v := leftRightMulCLM_star_apply_leftRightMulCLM hp1 hp2
  have e2 : rescalingMap e w μ p1 (Y + (lm / μ) • leftRightMulCLM p1.1 p1.2 ((e w).inverse (e y (leftRightMulCLM h 1 (sc • zz))))) =
      rescalingMap e w μ p1 Y + lm • e y (leftRightMulCLM h 1 (sc • zz)) := by
    simp only [rescalingMap, map_add, map_smul, e1, hw.self_apply_inverse, smul_add, smul_smul, add_assoc]
    congr 3; field_simp
  rw [e2, ← hy]
  simp [smul_comm sc lm]

variable [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat]

theorem tendsto_linkAtPoint_of_rescalingMap {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} (hU : IsOpen U) (hUc : Convex ℝ U) {e : ι → Frame}
    {e' : Frame} (he' : e'.IsSmoothOn U) (hen : ∀ n, (e n).IsSmoothOn U) (hsc : TendstoSmoothLocally (l : Filter ι) U e e')
    {A : ι → GaugePotential r s} (hAs : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (coordinatePotential (e n) (A n)) U)
    {w : ι → RealFourSpace} {x₀ : RealFourSpace} (hx₀ : x₀ ∈ U) (hw : Tendsto w (l : Filter ι) (𝓝 x₀)) {μ : ι → ℝ}
    (hμ0 : ∀ n, 0 < μ n) (hμ : Tendsto μ (l : Filter ι) (𝓝 0)) {p1 : ℍ × ℍ} (hp1 : ‖p1.1‖ = 1)
    (hp2 : ‖p1.2‖ = 1) {O : Set RealFourSpace} {G : ι → RealFourSpace → GaugeAmbientAlgebra r s} {A0 : GaugePotential r s}
    (hA : TendstoSmoothLocally (l : Filter ι) O (fun n => gaugeTransform (rescaledFrame (e n) (w n) (μ n) p1) (G n)
      (rescaledPotential (e n) (A n) (w n) (μ n) p1)) A0) (hG : EventuallyUnitaryLocally (l : Filter ι) G O) (hA0 : ContDiff ℝ ∞ A0)
    {rt : RealFourSpace → ℝ} (hrt : ∀ᶠ x in 𝓝 x₀, rt x = 1) {Y Y' : ι → RealFourSpace} {Y₀ Y'₀ : RealFourSpace}
    (hY : Tendsto Y (l : Filter ι) (𝓝 Y₀)) (hY' : Tendsto Y' (l : Filter ι) (𝓝 Y'₀)) {y py : ι → RealFourSpace}
    (hyY : ∀ᶠ n in (l : Filter ι), y n = rescalingMap (e n) (w n) (μ n) p1 (Y n))
    (hpyY : ∀ᶠ n in (l : Filter ι), py n = rescalingMap (e n) (w n) (μ n) p1 (Y' n))
    {lm : ι → ℝ} {r₀ : ℝ} (hlm : Tendsto (fun n => lm n / μ n) (l : Filter ι) (𝓝 r₀))
    {h : ι → ℍ} {h₀ : ℍ} (hh : Tendsto h (l : Filter ι) (𝓝 h₀)) {sc : ι → ℝ} {s₀ : ℝ}
    (hs : Tendsto sc (l : Filter ι) (𝓝 s₀)) {zs : ι → RealFourSpace} {z₀ : RealFourSpace} (hz : Tendsto zs (l : Filter ι) (𝓝 z₀))
    (hs1 : segment ℝ (Y₀ + (r₀ • (leftRightMulCLM p1.1 p1.2 ∘L leftRightMulCLM h₀ 1)) (s₀ • z₀)) Y₀ ⊆ O)
    (hs2 : segment ℝ Y'₀ (Y₀ + (r₀ • (leftRightMulCLM p1.1 p1.2 ∘L leftRightMulCLM h₀ 1)) (s₀ • z₀)) ⊆ O)
    {g pg : ι → GaugeAmbientAlgebra r s} {g₀ pg₀ : GaugeAmbientAlgebra r s} (hg : Tendsto (fun n => G n (Y n) * g n) (l : Filter ι) (𝓝 g₀))
    (hpg : Tendsto (fun n => G n (Y' n) * pg n) (l : Filter ι) (𝓝 pg₀)) :
    Tendsto (fun n => linkAtPoint (coordinatePotential (e n) (A n)) rt (y n) (g n) (py n) (pg n)
      (y n + (lm n • (e n (y n) ∘L leftRightMulCLM (h n) 1)) (sc n • zs n))) (l : Filter ι)
      (𝓝 (linkAtPoint A0 (fun _ => 1) Y₀ g₀ Y'₀ pg₀ (Y₀ + (r₀ • (leftRightMulCLM p1.1 p1.2 ∘L leftRightMulCLM h₀ 1)) (s₀ • z₀)))) := by
  rw [show (r₀ • (leftRightMulCLM p1.1 p1.2 ∘L leftRightMulCLM h₀ 1)) (s₀ • z₀) = r₀ • leftRightMulCLM p1.1 p1.2 (leftRightMulCLM h₀ 1 (s₀ • z₀))
    from rfl] at hs1 hs2 ⊢
  have hEw := tendsto_apply_of_tendstoSmoothLocally hsc hx₀ hw
  obtain ⟨hEwi, hEwev⟩ := tendsto_inverse_and_eventually_isInvertible (he'.isInvertible x₀ hx₀) hEw
  have hyx : Tendsto y (l : Filter ι) (𝓝 x₀) :=
    (tendsto_rescalingMap hsc hx₀ hw hμ p1 hY).congr' (hyY.mono fun n h => h.symm)
  have hpyx : Tendsto py (l : Filter ι) (𝓝 x₀) :=
    (tendsto_rescalingMap hsc hx₀ hw hμ p1 hY').congr' (hpyY.mono fun n h => h.symm)
  have hEy := tendsto_apply_of_tendstoSmoothLocally hsc hx₀ hyx
  have hUn : Tendsto (fun n => Y n + (lm n / μ n) • leftRightMulCLM p1.1 p1.2 ((e n (w n)).inverse
      (e n (y n) (leftRightMulCLM (h n) 1 (sc n • zs n))))) (l : Filter ι)
      (𝓝 (Y₀ + r₀ • leftRightMulCLM p1.1 p1.2 (leftRightMulCLM h₀ 1 (s₀ • z₀)))) := by
    have := hY.add (hlm.smul (((leftRightMulCLM p1.1 p1.2).continuous.tendsto _).comp (tendsto_apply_of_tendsto hEwi
      (tendsto_apply_of_tendsto hEy (tendsto_apply_of_tendsto ((continuous_leftRightMulCLM_one.tendsto _).comp hh) (hs.smul hz))))))
    rw [(he'.isInvertible x₀ hx₀).inverse_apply_self] at this
    exact this
  have hueq : ∀ᶠ n in (l : Filter ι), y n + (lm n • (e n (y n) ∘L leftRightMulCLM (h n) 1)) (sc n • zs n) =
      rescalingMap (e n) (w n) (μ n) p1 (Y n + (lm n / μ n) • leftRightMulCLM p1.1 p1.2 ((e n (w n)).inverse
        (e n (y n) (leftRightMulCLM (h n) 1 (sc n • zs n))))) := by
    filter_upwards [hEwev, hyY] with n h1 h2
    exact add_apply_smul_eq_rescalingMap hp1 hp2 h1 (hμ0 n).ne' h2 _ _
  have hux : Tendsto (fun n => y n + (lm n • (e n (y n) ∘L leftRightMulCLM (h n) 1)) (sc n • zs n)) (l : Filter ι)
      (𝓝 x₀) := (tendsto_rescalingMap hsc hx₀ hw hμ p1 hUn).congr' (hueq.mono fun n h => h.symm)
  have hrt1 : Tendsto (fun n => rt (y n + (lm n • (e n (y n) ∘L leftRightMulCLM (h n) 1)) (sc n • zs n)))
      (l : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' ((hux.eventually hrt).mono fun n h => h.symm)
  have hO := hA.isOpen
  have hBF := ((Fact.out : BlowUpFrameTendstoFlat).1 ι l e e' U w x₀ μ (fun _ => leftRightMulCLM (star p1.1) (star p1.2)) he' hx₀
    hsc hw hμ (fun _ v => norm_leftRightMulCLM_apply (norm_star_eq_one hp1) (norm_star_eq_one hp2) v)).1
  have hsc' : TendstoSmoothLocally (l : Filter ι) O (fun n => rescaledFrame (e n) (w n) (μ n) p1) Frame.flat :=
    tendstoSmoothLocally_mono hBF hO (subset_univ _)
  have hflat : Frame.flat.IsSmoothOn O :=
    ⟨hO, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  have P4 := ((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.1 ι l O (fun n => rescaledFrame (e n) (w n) (μ n) p1) Frame.flat
    (fun n => rescaledPotential (e n) (A n) (w n) (μ n) p1) A0 G
  have T1 := P4 _ Y _ Y₀ hflat hsc' hA hG hs1 hUn hY
  have T2 := P4 Y' _ Y'₀ _ hflat hsc' hA hG hs2 hY' hUn
  rw [coordinatePotential_flat] at T1 T2
  have hu0O := hs1 (left_mem_segment _ _ _)
  have hy0O := hs1 (right_mem_segment _ _ _)
  have hp0O := hs2 (left_mem_segment _ _ _)
  have hC := tendsto_smul_star_mul_mul_mul_of_unitary_conj hrt1 hg hpg T1 T2 (((eventually_mem_unitary hG hy0O hY).and (eventually_mem_unitary hG hu0O hUn)).and
    (eventually_mem_unitary hG hp0O hY') |>.mono fun n hn => ⟨hn.1.1, hn.1.2, hn.2⟩)
  unfold linkAtPoint
  rw [star_transport_mul_mul_transport_mul_eq isOpen_univ convex_univ hA0.contDiffOn (mem_univ _) (mem_univ _)]
  refine hC.congr' ?_
  filter_upwards [hAs, hyY, hpyY, hueq, hEwev, hyx (hU.mem_nhds hx₀), hpyx (hU.mem_nhds hx₀),
    hux (hU.mem_nhds hx₀)] with n hA' hy1 hpy1 hu1 hinv hyU hpyU huU
  simp only [Set.mem_preimage] at hyU hpyU huU
  rw [star_transport_mul_mul_transport_mul_eq hU hUc hA' huU hyU]
  generalize (Y n + (lm n / μ n) • leftRightMulCLM p1.1 p1.2 ((e n (w n)).inverse
    (e n (y n) (leftRightMulCLM (h n) 1 (sc n • zs n))))) = Un at hu1 ⊢
  rw [hu1] at huU ⊢
  rw [hy1] at hyU ⊢
  rw [hpy1] at hpyU ⊢
  rw [segmentParallelTransport_rescalingMap_eq (e n) (A n) (w n) (μ n) hp1 hp2 hinv fun x hx => (hen n).isInvertible x (hUc.segment_subset huU hyU hx),
    segmentParallelTransport_rescalingMap_eq (e n) (A n) (w n) (μ n) hp1 hp2 hinv fun x hx => (hen n).isInvertible x (hUc.segment_subset hpyU huU hx)]

end NeckTransitionConvergence
end MonopoleEquations
