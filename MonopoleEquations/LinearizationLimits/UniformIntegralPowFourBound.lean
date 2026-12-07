import MonopoleEquations.LinearizationLimits.UniformIntegralBoundBallCover
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformIntegralPowFourBound

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem exists_integral_pow_four_le_of_comparable [Fact CovariantBallEstimate] [Fact IntegralOfCompatibleFamily] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    {𝒜 : FiniteAtlas X} (G : ℝ → OrthonormalFrameMetric 𝒜)
    (hG : ∀ a, ContinuousOn (fun z : ℝ × RealFourSpace => (G z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (Cg : ℝ) (hCg : 0 < Cg) (hg : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ f, 𝒜.IsContinuous f →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) → (G t).integral f ≤ Cg * (G t').integral f) :
    ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2,
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W) Γ, κ.IsOrthogonalCocycle → κ.IsMetricConnection (G t) Γ → ∀ u, κ.IsSmoothSection u →
      (G t).integral (fun a x => ‖u a x‖ ^ 4) ≤ C * ((G t).integral (fun a x => ‖u a x‖ ^ 2) +
        (G t).integral fun a x => ‖covariantDeriv ((G t).frame a) (Γ a) (u a) x‖ ^ 2) ^ 2 := by
  have hAA := @Fact.out AtlasPropertiesHold _
  have hIS := @Fact.out IntegralOfCompatibleFamily _
  have hSB := @Fact.out CovariantBallEstimate _
  have hA := hAA 𝒜
  obtain ⟨K0, hK0, hK0c⟩ := hA.exists_compact_shrinking
  have hc : ∀ a, ∃ R > 0, ∃ F : Finset RealFourSpace, (∀ z ∈ F, z ∈ K0 a) ∧ K0 a ⊆ (⋃ z ∈ F, ball z R) ∧
      cthickening (3 * R) (K0 a) ⊆ 𝒜.chartTarget a :=
    fun a => exists_finite_ball_cover_cthickening_subset (hK0 a).1 (hA.isOpen_chartTarget a) (hK0 a).2
  choose R hR F hFK hFc hFU using hc
  have hfb : ∀ a, ∃ Kf : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ cthickening (3 * R a) (K0 a),
      ‖((G t).frame a x).inverse‖ ≤ Kf ∧ ‖(G t).frame a x‖ ≤ Kf := fun a =>
    exists_norm_inverse_le_and_norm_le_of_isCompact (fun z : ℝ × RealFourSpace => (G z.1).frame a z.2) (hG a) (fun t x hx => ((G t).frame_isSmoothOn a).isInvertible x hx)
      (hK0 a).1.cthickening (hFU a)
  choose Kfa hKfa using hfb
  set Kf := ∑ a, |Kfa a| with hKf
  have hKfle : ∀ a, Kfa a ≤ Kf := fun a => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun b => |Kfa b|) (fun b _ => abs_nonneg _) (Finset.mem_univ a))
  have hsb := fun a => hSB Kf (R a) (hR a)
  choose Cs hCs hSob using hsb
  let S0 : CompactShrinking 𝒜 := ⟨K0, fun a => (hK0 a).1, fun a => (hK0 a).2, hK0c⟩
  let S1 : CompactShrinking 𝒜 := ⟨fun a => cthickening (2 * R a) (K0 a), fun a => (hK0 a).1.cthickening,
    fun a => (cthickening_mono (by linarith [hR a]) _).trans (hFU a), fun p => by
      obtain ⟨a, hp, hi⟩ := hK0c p
      exact ⟨a, hp, interior_mono (self_subset_cthickening _) hi⟩⟩
  obtain ⟨-, -, -, hI⟩ := hIS X 𝒜 (G 0)
  obtain ⟨C0, hC0, hI0⟩ := hI S0
  obtain ⟨C1, hC1, hI1⟩ := hI S1
  refine ⟨Cg * C0 * (∑ a, ∑ _z ∈ F a, Cs a) * (C1 * Cg) ^ 2, fun t ht W _ _ _ κ Γ hκ hΓ u hu => ?_⟩
  have hMA := @Fact.out IntegralPropertiesHold _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hCN := @Fact.out HasMetricConnectionCalculus _
  have hmeas : (G t).IntegralProperties := hMA (G t)
  have hco : TransitionCocycle.SmoothSectionCalculus (G t) κ κ := hCA (G t) κ κ
  have hcn : TransitionCocycle.MetricConnectionCalculus (G t) κ Γ κ Γ := (hCN (G t)).2.2 κ Γ κ Γ hκ hΓ
  have hcov := hcn.isSmoothSection_covariantDeriv hu
  have hTv := hco.cotangentTensor_isOrthogonalCocycle hκ
  have hn := hco.isSmooth_norm_sq hκ hu
  have hn' := (hCA (G t) (κ.cotangentTensor (G t)) κ).isSmooth_norm_sq hTv hcov
  set q : 𝒜.LocalFamily ℝ := fun a x => ‖u a x‖ ^ 4 with hq
  set h : 𝒜.LocalFamily ℝ := fun a x => ‖u a x‖ ^ 2 + ‖covariantDeriv ((G t).frame a) (Γ a) (u a) x‖ ^ 2 with hh
  have hq0 : ∀ a x, 0 ≤ q a x := fun a x => by simp only [hq]; positivity
  have hh0 : ∀ a x, 0 ≤ h a x := fun a x => by simp only [hh]; positivity
  have hqc : 𝒜.IsContinuous q := isContinuous_comp hn.1 (continuous_pow 4)
  have hhc : 𝒜.IsContinuous h := isContinuous_add hn.2.1 hn'.2.1
  have hN : (G t).integral h = (G t).integral (fun a x => ‖u a x‖ ^ 2) +
      (G t).integral fun a x => ‖covariantDeriv ((G t).frame a) (Γ a) (u a) x‖ ^ 2 := hmeas.integral_add hn.2.1 hn'.2.1
  rw [← hN]
  set N := (G t).integral h with hNdef
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h5 : ∀ a, ∀ z ∈ F a, 0 ≤ ∫ x in ball z (2 * R a), h a x ∧
      ∫ x in ball z (2 * R a), h a x ≤ C1 * Cg * N := by
    intro a z hz
    refine ⟨setIntegral_nonneg measurableSet_ball fun x _ => hh0 a x, ?_⟩
    have hb : ball z (2 * R a) ⊆ S1.compactPiece a :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening (hFK a z hz) _)
    calc ∫ x in ball z (2 * R a), h a x ≤ ∫ x in S1.compactPiece a, h a x :=
          setIntegral_ball_le_of_subset (hhc.2 a) (hh0 a) (S1.isCompact a) (S1.subset_chartTarget a) hb
      _ ≤ ∑ b, ∫ x in S1.compactPiece b, h b x :=
          Finset.single_le_sum (f := fun b => ∫ x in S1.compactPiece b, h b x)
            (fun b _ => setIntegral_nonneg (S1.isCompact b).isClosed.measurableSet fun x _ => hh0 b x)
            (Finset.mem_univ a)
      _ ≤ C1 * (G 0).integral h := (hI1 h hhc.1 hhc.2 fun b x _ => hh0 b x).2
      _ ≤ C1 * (Cg * N) :=
          mul_le_mul_of_nonneg_left (hg 0 h0 t ht h hhc fun b x _ => hh0 b x) hC1.le
      _ = C1 * Cg * N := by ring
  have h3 : ∀ a, ∫ x in K0 a, q a x ≤ ∑ _z ∈ F a, Cs a * (C1 * Cg * N) ^ 2 := by
    intro a
    have hb3 : ∀ z ∈ F a, ball z (3 * R a) ⊆ cthickening (3 * R a) (K0 a) := fun z hz =>
      ball_subset_closedBall.trans (closedBall_subset_cthickening (hFK a z hz) _)
    refine (setIntegral_le_sum_integral_ball_of_subset_iUnion (hqc.2 a) (hq0 a) (hK0 a).1 (hK0 a).2 (hFc a) fun z hz => ?_).trans
      (Finset.sum_le_sum fun z hz => ?_)
    · exact ((closedBall_subset_cthickening (hFK a z hz) _).trans
        (cthickening_mono (by linarith [hR a]) _)).trans (hFU a)
    · have hB : ball z (3 * R a) ⊆ 𝒜.chartTarget a := (hb3 z hz).trans (hFU a)
      have hsm : ((G t).frame a).IsSmoothOn (ball z (3 * R a)) :=
        ⟨isOpen_ball, ((G t).frame_isSmoothOn a).contDiffOn.mono hB, fun x hx => ((G t).frame_isSmoothOn a).isInvertible x (hB hx)⟩
      have hfr : FrameBoundedOn ((G t).frame a) (ball z (3 * R a)) 0 Kf := fun x hx =>
        ⟨((hKfa a t ht x (hb3 z hz hx)).1).trans (hKfle a), fun j hj => by
          obtain rfl : j = 0 := by omega
          rw [norm_iteratedFDeriv_zero]; exact ((hKfa a t ht x (hb3 z hz hx)).2).trans (hKfle a)⟩
      have hmo : (Γ a).IsMetricOn (ball z (3 * R a)) :=
        ⟨(hΓ.isMetricOn a).contDiffOn.mono hB, fun x hx => (hΓ.isMetricOn a).inner_apply_eq_neg x (hB hx)⟩
      have := (hSob a W ((G t).frame a) (Γ a) (u a) z hsm hfr hmo ((hu.1 a).mono hB)).1
      obtain ⟨i0, i1⟩ := h5 a z hz
      exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ i0 i1 2) (hCs a).le)
  have h2 := (hI0 q hqc.1 hqc.2 fun b x _ => hq0 b x).1
  have h1 := hg t ht 0 h0 q hqc fun b x _ => hq0 b x
  have hsum : ∑ a, ∑ _z ∈ F a, Cs a * (C1 * Cg * N) ^ 2 =
      (∑ a, ∑ _z ∈ F a, Cs a) * (C1 * Cg * N) ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  calc (G t).integral q ≤ Cg * (G 0).integral q := h1
    _ ≤ Cg * (C0 * ∑ a, ∫ x in K0 a, q a x) := mul_le_mul_of_nonneg_left h2 hCg.le
    _ ≤ Cg * (C0 * ∑ a, ∑ _z ∈ F a, Cs a * (C1 * Cg * N) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => h3 a) hC0.le) hCg.le
    _ = Cg * C0 * (∑ a, ∑ _z ∈ F a, Cs a) * (C1 * Cg) ^ 2 * N ^ 2 := by rw [hsum]; ring

end UniformIntegralPowFourBound

theorem uniformL4Bound [Fact CovariantBallEstimate] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : UniformL4Bound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM
  have hGB := @Fact.out CurvatureVolumeBounded _
  obtain ⟨Cg, hCg, hg⟩ := hGB r s V X P 𝒜 B M hP hM
  obtain ⟨C, hC⟩ := UniformIntegralPowFourBound.exists_integral_pow_four_le_of_comparable (fun t => (M t).frameGeometry) (fun a => (hM a).continuousOn) Cg hCg
    (fun t ht t' ht' f hf hnn => (hg t ht).2.2.2 t' ht' f hf hnn)
  exact ⟨C, fun t ht W _ _ _ κ Γ hκ hΓ u hu => hC t ht W κ Γ hκ hΓ u hu⟩

instance instFactCovariantGlobalEstimate
    [Fact CovariantBallEstimate] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : Fact UniformL4Bound := ⟨uniformL4Bound⟩

end MonopoleEquations
