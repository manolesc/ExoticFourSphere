import MonopoleEquations.LinearizationLimits.MeanValueFrameRegularity
import MonopoleEquations.LinearizationLimits.FrameSecondDerivativeInequality
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SubsolutionSupBound

theorem exists_pos_le_of_forall_pos {n : ℕ} (δ : Fin n → ℝ) (h : ∀ a, 0 < δ a) : ∃ ρ > 0, ∀ a, ρ ≤ δ a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun a => a.elim0⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.inf' hne δ, ?_, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
    show 0 < _
    rw [Finset.lt_inf'_iff]; exact fun a _ => h a

theorem setIntegral_ball_le_setIntegral_of_subset {g : RealFourSpace → ℝ} {L U : Set RealFourSpace} {z : RealFourSpace} {ρ : ℝ}
    (hg : ContinuousOn g U) (hg0 : ∀ x, 0 ≤ g x) (hL : IsCompact L) (hLU : L ⊆ U)
    (hb : ball z ρ ⊆ L) : ∫ x in ball z ρ, g x ≤ ∫ x in L, g x :=
  setIntegral_mono_set ((hg.mono hLU).integrableOn_compact hL)
    (Eventually.of_forall fun x => hg0 x) hb.eventuallyLE

theorem le_two_mul_of_le_mul_add_absorbed {S I E Cm Bc ρ : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hCm : 0 < Cm)
    (hBc : 0 ≤ Bc) (hq : Cm * (Bc * ρ ^ 2 + ρ) ≤ 1 / 4) (hIE : I ≤ E)
    (hMV : S ≤ Cm * (I / ρ ^ 4 + Bc * (1 + S) * ρ ^ 2 + ρ * S)) :
    S ≤ 2 * (Cm * (|E| / ρ ^ 4 + Bc)) := by
  have hρ4 : 0 < ρ ^ 4 := by positivity
  have h1 : I / ρ ^ 4 ≤ |E| / ρ ^ 4 := div_le_div_of_nonneg_right (hIE.trans (le_abs_self E)) hρ4.le
  have h2 : ρ ^ 2 ≤ 1 := by nlinarith
  have h3 : S ≤ Cm * (|E| / ρ ^ 4) + Cm * Bc * ρ ^ 2 + Cm * (Bc * ρ ^ 2 + ρ) * S := by
    have := mul_le_mul_of_nonneg_left h1 hCm.le
    nlinarith
  have h4 : Cm * Bc * ρ ^ 2 ≤ Cm * Bc := by
    have := mul_nonneg hCm.le hBc
    nlinarith
  have h5 : Cm * (Bc * ρ ^ 2 + ρ) * S ≤ S / 4 := by nlinarith
  have h6 : 0 ≤ Cm * (|E| / ρ ^ 4) := by positivity
  nlinarith

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem exists_isNormBoundedBy_of_inner_divCovariantDeriv_ge [Fact MeanValueInequality] [Fact IntegralOfCompatibleFamily] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact ScalarIdentities]
    [Fact FrameSumSecondDerivRules] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact CovariantDerivCommutatorIdentities] {𝒜 : FiniteAtlas X} (G : ℝ → OrthonormalFrameMetric 𝒜)
    (hG : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (G z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (Cg : ℝ) (hCg : 0 < Cg) (hg : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ f, 𝒜.IsContinuous f →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) → (G t).integral f ≤ Cg * (G t').integral f) (C : ℝ) :
    ∃ C' : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2,
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      (κ : TransitionCocycle 𝒜 W) Γ, κ.IsOrthogonalCocycle → κ.IsMetricConnection (G t) Γ → ∀ u, κ.IsSmoothSection u →
      (G t).integral (fun a x => ‖u a x‖ ^ 2) ≤ C →
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, -(C * (1 + ‖u a x‖ ^ 2)) ≤ ⟪divCovariantDeriv ((G t).frame a) (Γ a) (u a) x, u a x⟫) →
      𝒜.IsNormBoundedBy u C' := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hIS := @Fact.out IntegralOfCompatibleFamily _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  obtain ⟨K0, hK0, hK0c⟩ := hA.exists_compact_shrinking
  have hd : ∀ a, ∃ δ, 0 < δ ∧ cthickening δ (K0 a) ⊆ 𝒜.chartTarget a := fun a =>
    (hK0 a).1.exists_cthickening_subset_open (hA.isOpen_chartTarget a) (hK0 a).2
  choose δ hδ hδU using hd
  set L : Fin 𝒜.numCharts → Set RealFourSpace := fun a => cthickening (δ a) (K0 a) with hLdef
  have hLc : ∀ a, IsCompact (L a) := fun a => (hK0 a).1.cthickening
  have hfb : ∀ a, ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ L a, ‖((G t).frame a).coframe x‖ ≤ K ∧
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j ((G t).frame a) x‖ ≤ K) ∧ ∀ i k, |((G t).frame a).connectionCoeff i i k x| ≤ K :=
    fun a => exists_bound_coframe_iteratedFDeriv_connectionCoeff (e := fun t => (G t).frame a) (hA.isOpen_chartTarget a) (hG a)
      (fun t x hx => ((G t).frame_isSmoothOn a).isInvertible x hx) (hLc a) (hδU a)
  choose Ka hKa0 hKa using hfb
  set Kf := ∑ a, Ka a with hKf
  have hKfle : ∀ a, Ka a ≤ Kf := fun a =>
    Finset.single_le_sum (f := Ka) (fun b _ => (hKa0 b).le) (Finset.mem_univ a)
  obtain ⟨Cm, hCm, hMV⟩ := (@Fact.out MeanValueInequality _) Kf
  let S1 : CompactShrinking 𝒜 := ⟨L, hLc, hδU, fun p => by
      obtain ⟨a, hp, hi⟩ := hK0c p
      exact ⟨a, hp, interior_mono (self_subset_cthickening _) hi⟩⟩
  obtain ⟨-, -, -, hI⟩ := hIS X 𝒜 (G 0)
  obtain ⟨C1, hC1, hI1⟩ := hI S1
  obtain ⟨ρd, hρd, hρdle⟩ := exists_pos_le_of_forall_pos δ hδ
  set Bc := 2 * |C| + 128 * Kf ^ 2 with hBc
  have hBc0 : 0 ≤ Bc := by positivity
  set E := C1 * (Cg * C) with hE
  set ρ := min 1 (min ρd (1 / (4 * Cm * (Bc + 1)))) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (lt_min hρd (by positivity))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρδ : ∀ a, ρ ≤ δ a := fun a => ((min_le_right _ _).trans (min_le_left _ _)).trans (hρdle a)
  have hρq : ρ ≤ 1 / (4 * Cm * (Bc + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hq : Cm * (Bc * ρ ^ 2 + ρ) ≤ 1 / 4 := by
    have h1 : Bc * ρ ^ 2 ≤ Bc * ρ := mul_le_mul_of_nonneg_left (by nlinarith) hBc0
    have h2 : Cm * (Bc + 1) * ρ ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hρq (show 0 ≤ Cm * (Bc + 1) by positivity)
      rw [show Cm * (Bc + 1) * (1 / (4 * Cm * (Bc + 1))) = 1 / 4 by field_simp] at this
      exact this
    nlinarith
  refine ⟨1 + 2 * (Cm * (|E| / ρ ^ 4 + Bc)), fun t ht W _ _ _ κ Γ hκ hΓ u hu hn2 hlap a x hx => ?_⟩
  have hco : TransitionCocycle.SmoothSectionCalculus (G t) κ κ := hCA (G t) κ κ
  have hn := hco.isSmooth_norm_sq hκ hu
  obtain ⟨b, y, hy, hmax⟩ := hA.exists_forall_le hn.2.1 a x hx
  obtain ⟨c, hqc, hint⟩ := hK0c ((𝒜.chart b).symm y)
  set z := 𝒜.chart c ((𝒜.chart b).symm y) with hzdef
  have hz : z ∈ K0 c := interior_subset hint
  have hyov : y ∈ 𝒜.overlap b c := ⟨hy, hqc⟩
  have hvz : ‖u b y‖ ^ 2 = ‖u c z‖ ^ 2 := hn.2.1.1 b c y hyov
  set S := ‖u c z‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hmaxc : ∀ d, ∀ w ∈ 𝒜.chartTarget d, ‖u d w‖ ^ 2 ≤ S := fun d w hw => (hmax d w hw).trans hvz.le
  have hbL : ball z ρ ⊆ L c :=
    (ball_subset_ball (hρδ c)).trans (ball_subset_closedBall.trans (closedBall_subset_cthickening hz _))
  have hB : ball z ρ ⊆ 𝒜.chartTarget c := hbL.trans (hδU c)
  have hsm : ((G t).frame c).IsSmoothOn (ball z ρ) :=
    ⟨isOpen_ball, ((G t).frame_isSmoothOn c).contDiffOn.mono hB, fun w hw => ((G t).frame_isSmoothOn c).isInvertible w (hB hw)⟩
  have hfr : FrameBoundedOn ((G t).frame c) (ball z ρ) 2 Kf := fun w hw =>
    ⟨((hKa c t ht w (hbL hw)).1).trans (hKfle c),
      fun j hj => ((hKa c t ht w (hbL hw)).2.1 j hj).trans (hKfle c)⟩
  have hpt : ∀ w ∈ ball z ρ, 0 ≤ ‖u c w‖ ^ 2 ∧ ‖u c w‖ ^ 2 ≤ S ∧
      -(Bc * (1 + S)) ≤ frameSumSecondDeriv ((G t).frame c) (fun y => ‖u c y‖ ^ 2) w := by
    intro w hw
    refine ⟨by positivity, hmaxc c w (hB hw), ?_⟩
    have hl := neg_le_frameSumSecondDeriv_normSq_of_inner_ge ((G t).frame_isSmoothOn c) (hΓ.isMetricOn c) (hu.1 c) (hB hw) (Λ := Kf)
      (fun i k => ((hKa c t ht w (hbL hw)).2.2 i k).trans (hKfle c)) (hlap c w (hB hw))
    have : Bc * (1 + ‖u c w‖ ^ 2) ≤ Bc * (1 + S) :=
      mul_le_mul_of_nonneg_left (by linarith [hmaxc c w (hB hw)]) hBc0
    linarith
  have hmv := hMV ((G t).frame c) (fun y => ‖u c y‖ ^ 2) z ρ S (Bc * (1 + S)) hρ0 hρ1 (by positivity)
    hsm hfr ((hn.2.2 c).mono hB) hpt
  have hv0 : ∀ d w, 0 ≤ ‖u d w‖ ^ 2 := fun d w => by positivity
  have hIE : ∫ w in ball z ρ, ‖u c w‖ ^ 2 ≤ E := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    calc ∫ w in ball z ρ, ‖u c w‖ ^ 2 ≤ ∫ w in L c, ‖u c w‖ ^ 2 :=
          setIntegral_ball_le_setIntegral_of_subset (hn.2.1.2 c) (hv0 c) (hLc c) (hδU c) hbL
      _ ≤ ∑ d, ∫ w in S1.compactPiece d, ‖u d w‖ ^ 2 :=
          Finset.single_le_sum (f := fun d => ∫ w in S1.compactPiece d, ‖u d w‖ ^ 2)
            (fun d _ => setIntegral_nonneg (S1.isCompact d).isClosed.measurableSet fun w _ => hv0 d w)
            (Finset.mem_univ c)
      _ ≤ C1 * (G 0).integral (fun d w => ‖u d w‖ ^ 2) :=
          (hI1 _ hn.2.1.1 hn.2.1.2 fun d w _ => hv0 d w).2
      _ ≤ C1 * (Cg * (G t).integral (fun d w => ‖u d w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hg 0 h0 t ht _ hn.2.1 fun d w _ => hv0 d w) hC1.le
      _ ≤ E := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 hCg.le) hC1.le
  have hfin := le_two_mul_of_le_mul_add_absorbed hS0 hρ0 hρ1 hCm hBc0 hq hIE (by rw [hS]; exact hmv)
  have hax : ‖u a x‖ ^ 2 ≤ S := hmaxc a x hx
  have hn0 : 0 ≤ ‖u a x‖ := norm_nonneg _
  nlinarith

end SubsolutionSupBound

theorem uniformMeanValueBound_holds [Fact MeanValueInequality] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact ScalarIdentities] [Fact FrameSumSecondDerivRules] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact CovariantDerivCommutatorIdentities] : UniformMeanValueBound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM C
  have hGB := @Fact.out CurvatureVolumeBounded _
  obtain ⟨Cg, hCg, hg⟩ := hGB r s V X P 𝒜 B M hP hM
  obtain ⟨C', hC'⟩ := SubsolutionSupBound.exists_isNormBoundedBy_of_inner_divCovariantDeriv_ge (fun t => (M t).frameGeometry) (fun a => hM a) Cg hCg
    (fun t ht t' ht' f hf hnn => (hg t ht).2.2.2 t' ht' f hf hnn) C
  exact ⟨C', fun t ht W _ _ _ κ Γ hκ hΓ u hu hn hl => hC' t ht W κ Γ hκ hΓ u hu hn hl⟩

instance instFactUniformMeanValueBound
    [Fact MeanValueInequality] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact ScalarIdentities] [Fact FrameSumSecondDerivRules] [Fact LocalMaxAndSecondDerivInCoordinates] [Fact CovariantDerivCommutatorIdentities] : Fact UniformMeanValueBound := ⟨uniformMeanValueBound_holds⟩

end MonopoleEquations
