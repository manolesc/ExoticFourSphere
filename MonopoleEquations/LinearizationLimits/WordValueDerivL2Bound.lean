import MonopoleEquations.LinearizationLimits.UniformShiftedInverseBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B)

theorem norm_bilinear_add_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Q : W →L[ℝ] W →L[ℝ] W)
    {d v d' v' : W} {Cv : ℝ} (hv : ‖v‖ ≤ Cv) (hv' : ‖v'‖ ≤ Cv) :
    ‖Q d v' + Q v d'‖ ≤ ‖Q‖ * Cv * (‖d‖ + ‖d'‖) := by
  have h1 := Q.le_opNorm₂ d v'
  have h2 := Q.le_opNorm₂ v d'
  have h3 : ‖Q‖ * ‖d‖ * ‖v'‖ ≤ ‖Q‖ * ‖d‖ * Cv := mul_le_mul_of_nonneg_left hv' (by positivity)
  have h4 : ‖Q‖ * ‖v‖ * ‖d'‖ ≤ ‖Q‖ * Cv * ‖d'‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (norm_nonneg _)
  calc ‖Q d v' + Q v d'‖ ≤ ‖Q d v'‖ + ‖Q v d'‖ := norm_add_le _ _
    _ ≤ ‖Q‖ * ‖d‖ * Cv + ‖Q‖ * Cv * ‖d'‖ := by linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem l2NormSq_wordValueDeriv_le [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections]
    [Fact WordValuesUniformlyBounded] [Fact DeformationOperatorLocalCalculus] [Fact L4CovariantDerivBound] [Fact UniformL4Bound] [Fact CovariantDerivL2Estimate] [Fact CurvatureVolumeBounded]
    (hP : P.IsQuaternionicUnitary) (hMp : CompatibleMetric.IsSmoothFamily M) {b m κ : ℝ} (hB : IsLargeShift M b m) :
    ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → ∃ C, ∀ t (B' : B.EquivalentOffFinite) c, BoundedConfigurationAt M b κ t B' c → ∀ u ∈ B'.1.configCocycle.smoothSections,
      (M t).l2NormSq ((B'.metric M t).wordValueDeriv m c u w) ≤ C * (M t).l2NormSq u := by
  have hm : 0 < m := lt_of_lt_of_le one_pos hB.1
  have O0 := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M 0) hP
  have hadm : ∀ (w : OperatorWord 𝒜 r s V), w.IsAdmissible B → ∀ B' : B.EquivalentOffFinite, w.IsAdmissible B'.1 := fun w hw B' =>
    (O0.2.1 w hw).1 B'.1 B'.2.1
  have cfd : ∀ t (B' : B.EquivalentOffFinite) c, BoundedConfigurationAt M b κ t B' c → ∀ u ∈ B'.1.configCocycle.smoothSections, ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B →
      𝒜.IsContinuous fun a x => ‖(B'.metric M t).wordValueDeriv m c u w a x‖ := fun t B' c H u hu w hw =>
    isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq (isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w (hadm w hw B'))
  intro w
  induction w with
  | field =>
    intro _
    refine ⟨1, fun t B' c H u hu => ?_⟩
    have := l2NormSq_le_of_norm_le_mul (M t) (cfd t B' c H u hu .field trivial) (isContinuous_norm_of_configCocycle (B'.metric M t) hP hu.1) zero_le_one
      fun a x _ => by
        rw [one_mul]
        show ‖orthogonalSumMk (u a x).snd (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))‖ ≤ _
        rw [orthogonalSumMk, WithLp.norm_toLp_fst]
        exact WithLp.norm_snd_le (x := u a x)
    simpa using this
  | applyMap o w ih =>
    intro hw
    obtain ⟨Cw, hCw⟩ := ih hw.2
    obtain ⟨L, Co, -, hL, hLb⟩ := (O0.1 o hw.1).2.2.1
    obtain ⟨C, hC⟩ := exists_uniform_l2NormSq_shiftedInverse_sub_le M hP hMp hB (.applyMap o w) hw (by simp) (max Co 0 ^ 2 * Cw)
    refine ⟨C, fun t B' c H u hu => ?_⟩
    have O' := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP
    have ho : o.IsAdmissible B'.1 := (O0.1 o hw.1).1 B'.1 B'.2.1
    have hdw := isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w (hadm w hw.2 B')
    have hS := (O'.1 o ho).2.1 _ hdw
    have hSb : (M t).l2NormSq (fun a x => o.apply P a x ((B'.metric M t).wordValueDeriv m c u w a x)) ≤
        max Co 0 ^ 2 * Cw * (M t).l2NormSq u := by
      have := l2NormSq_le_of_norm_le_mul (M t) (isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq hS) (cfd t B' c H u hu w hw.2)
        (le_max_right _ _) fun a x hx => by
          rw [← hL]
          calc _ ≤ ‖L a x‖ * ‖(B'.metric M t).wordValueDeriv m c u w a x‖ := (L a x).le_opNorm _
            _ ≤ max Co 0 * ‖(B'.metric M t).wordValueDeriv m c u w a x‖ :=
              mul_le_mul_of_nonneg_right ((hLb a x hx).trans (le_max_left _ _)) (norm_nonneg _)
      calc _ ≤ _ := this
        _ ≤ max Co 0 ^ 2 * (Cw * (M t).l2NormSq u) :=
          mul_le_mul_of_nonneg_left (hCw t B' c H u hu) (sq_nonneg _)
        _ = _ := by ring
    exact hC t B' c H u hu _ hS hSb
  | momentMap w w' ih ih' =>
    intro hw
    obtain ⟨Cw, hCw⟩ := ih hw.1
    obtain ⟨Cw', hCw'⟩ := ih' hw.2
    obtain ⟨Q₁, Q₂, hQ, -⟩ := O0.2.2.2.2.2.1
    obtain ⟨Cv0, hCv0⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B M hP hMp b m hB (.momentMap w w') hw
    obtain ⟨C, hC⟩ := exists_uniform_l2NormSq_shiftedInverse_sub_le M hP hMp hB (.momentMap w w') hw (by simp)
      (2 * (‖Q₁‖ * max Cv0 0) ^ 2 * (Cw + Cw'))
    refine ⟨C, fun t B' c H u hu => ?_⟩
    have O' := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP
    have VS := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP m c hm H.2.1).1
    have hv1 := (VS w (hadm w hw.1 B')).1.1
    have hv2 := (VS w' (hadm w' hw.2 B')).1.1
    have hd1 := isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w (hadm w hw.1 B')
    have hd2 := isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w' (hadm w' hw.2 B')
    have sub1 : w ∈ (OperatorWord.momentMap w w').subwords :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (O0.2.2.1 w))
    have sub2 : w' ∈ (OperatorWord.momentMap w w').subwords :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (O0.2.2.1 w'))
    have hb1 := (hCv0 t H.1 B' c H.2.1 H.2.2.1 H.2.2.2.1 w sub1).1
    have hb2 := (hCv0 t H.1 B' c H.2.1 H.2.2.1 H.2.2.2.1 w' sub2).1
    have nn1 := cfd t B' c H u hu w hw.1
    have nn2 := cfd t B' c H u hu w' hw.2
    have c1 := hCw t B' c H u hu
    have c2 := hCw' t B' c H u hu
    set d1 := (B'.metric M t).wordValueDeriv m c u w with hd1def
    set d2 := (B'.metric M t).wordValueDeriv m c u w' with hd2def
    set v₁ := (B'.metric M t).wordValue m c w with hv1def
    set v₂ := (B'.metric M t).wordValue m c w' with hv2def
    have hS : B'.1.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (P.scaledMomentMap 1 (d1 a x).fst (v₂ a x).fst + P.scaledMomentMap 1 (v₁ a x).fst (d2 a x).fst))) := by
      have e := (smoothSectionCalculus_holds (B'.metric M t).frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle).isSmoothSection_add (O'.2.2.2.1 _ _ hd1 hv2).1
        (O'.2.2.2.1 _ _ hv1 hd2).1
      simp only [orthogonalSumMk_add, add_zero] at e
      exact e
    have hSb : (M t).l2NormSq (fun a x => orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (P.scaledMomentMap 1 (d1 a x).fst (v₂ a x).fst + P.scaledMomentMap 1 (v₁ a x).fst (d2 a x).fst))) ≤
        2 * (‖Q₁‖ * max Cv0 0) ^ 2 * (Cw + Cw') * (M t).l2NormSq u := by
      have := l2NormSq_le_two_mul_of_norm_le_mul_add (M t) (isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq hS) nn1 nn2
        (K := ‖Q₁‖ * max Cv0 0) (by positivity)
        fun a x hx => by
          have e : orthogonalSumMk (0 : V) (orthogonalSumMk (0 : InfinitesimalGaugeAlgebra r s) (P.scaledMomentMap 1 (d1 a x).fst (v₂ a x).fst + P.scaledMomentMap 1 (v₁ a x).fst (d2 a x).fst)) = Q₁ (d1 a x) (v₂ a x) + Q₁ (v₁ a x) (d2 a x) := by
            rw [(hQ (d1 a x) (v₂ a x)).1, (hQ (v₁ a x) (d2 a x)).1]
            simp only [orthogonalSumMk_add, add_zero]
          rw [e]
          exact norm_bilinear_add_le Q₁ ((hb1 a x hx).trans (le_max_left Cv0 0))
            ((hb2 a x hx).trans (le_max_left Cv0 0))
      refine this.trans ?_
      have hK : 0 ≤ 2 * (‖Q₁‖ * max Cv0 0) ^ 2 := by positivity
      calc _ ≤ 2 * (‖Q₁‖ * max Cv0 0) ^ 2 * (Cw * (M t).l2NormSq u + Cw' * (M t).l2NormSq u) :=
            mul_le_mul_of_nonneg_left (add_le_add c1 c2) hK
        _ = _ := by ring
    exact hC t B' c H u hu _ hS hSb
  | action w w' ih ih' =>
    intro hw
    obtain ⟨Cw, hCw⟩ := ih hw.1
    obtain ⟨Cw', hCw'⟩ := ih' hw.2
    obtain ⟨Q₁, Q₂, hQ, -⟩ := O0.2.2.2.2.2.1
    obtain ⟨Cv0, hCv0⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B M hP hMp b m hB (.action w w') hw
    obtain ⟨C, hC⟩ := exists_uniform_l2NormSq_shiftedInverse_sub_le M hP hMp hB (.action w w') hw (by simp)
      (2 * (‖Q₂‖ * max Cv0 0) ^ 2 * (Cw + Cw'))
    refine ⟨C, fun t B' c H u hu => ?_⟩
    have O' := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP
    have VS := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t) hP m c hm H.2.1).1
    have hv1 := (VS w (hadm w hw.1 B')).1.1
    have hv2 := (VS w' (hadm w' hw.2 B')).1.1
    have hd1 := isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w (hadm w hw.1 B')
    have hd2 := isSmoothSection_wordValueDeriv (B'.metric M t) hP hm H.2.1 hu.1 w' (hadm w' hw.2 B')
    have sub1 : w ∈ (OperatorWord.action w w').subwords :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (O0.2.2.1 w))
    have sub2 : w' ∈ (OperatorWord.action w w').subwords :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (O0.2.2.1 w'))
    have hb1 := (hCv0 t H.1 B' c H.2.1 H.2.2.1 H.2.2.2.1 w sub1).1
    have hb2 := (hCv0 t H.1 B' c H.2.1 H.2.2.1 H.2.2.2.1 w' sub2).1
    have nn1 := cfd t B' c H u hu w hw.1
    have nn2 := cfd t B' c H u hu w' hw.2
    have c1 := hCw t B' c H u hu
    have c2 := hCw' t B' c H u hu
    set d1 := (B'.metric M t).wordValueDeriv m c u w with hd1def
    set d2 := (B'.metric M t).wordValueDeriv m c u w' with hd2def
    set v₁ := (B'.metric M t).wordValue m c w with hv1def
    set v₂ := (B'.metric M t).wordValue m c w' with hv2def
    have hS : B'.1.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk (P.infinitesimalAction (d1 a x).snd.fst (v₂ a x).fst + P.infinitesimalAction (v₁ a x).snd.fst (d2 a x).fst)
            (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) := by
      have e := (smoothSectionCalculus_holds (B'.metric M t).frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle).isSmoothSection_add (O'.2.2.2.1 _ _ hd1 hv2).2
        (O'.2.2.2.1 _ _ hv1 hd2).2
      simp only [orthogonalSumMk_add, add_zero] at e
      exact e
    have hSb : (M t).l2NormSq (fun a x => orthogonalSumMk (P.infinitesimalAction (d1 a x).snd.fst (v₂ a x).fst + P.infinitesimalAction (v₁ a x).snd.fst (d2 a x).fst)
            (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) ≤
        2 * (‖Q₂‖ * max Cv0 0) ^ 2 * (Cw + Cw') * (M t).l2NormSq u := by
      have := l2NormSq_le_two_mul_of_norm_le_mul_add (M t) (isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq hS) nn1 nn2
        (K := ‖Q₂‖ * max Cv0 0) (by positivity)
        fun a x hx => by
          have e : orthogonalSumMk (P.infinitesimalAction (d1 a x).snd.fst (v₂ a x).fst + P.infinitesimalAction (v₁ a x).snd.fst (d2 a x).fst)
            (0 : OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) = Q₂ (d1 a x) (v₂ a x) + Q₂ (v₁ a x) (d2 a x) := by
            rw [(hQ (d1 a x) (v₂ a x)).2, (hQ (v₁ a x) (d2 a x)).2]
            simp only [orthogonalSumMk_add, add_zero]
          rw [e]
          exact norm_bilinear_add_le Q₂ ((hb1 a x hx).trans (le_max_left Cv0 0))
            ((hb2 a x hx).trans (le_max_left Cv0 0))
      refine this.trans ?_
      have hK : 0 ≤ 2 * (‖Q₂‖ * max Cv0 0) ^ 2 := by positivity
      calc _ ≤ 2 * (‖Q₂‖ * max Cv0 0) ^ 2 * (Cw * (M t).l2NormSq u + Cw' * (M t).l2NormSq u) :=
            mul_le_mul_of_nonneg_left (add_le_add c1 c2) hK
        _ = _ := by ring
    exact hC t B' c H u hu _ hS hSb
  | constant b =>
    intro hw
    obtain ⟨C, hC⟩ := exists_uniform_l2NormSq_shiftedInverse_sub_le M hP hMp hB (.constant b) hw (by simp) 0
    refine ⟨C, fun t B' c H u hu => ?_⟩
    have h0 : B'.1.positiveFieldCocycle.IsSmoothSection (0 : 𝒜.LocalFamily (DeformationDomainFiber r s V)) :=
      (smoothSectionCalculus_holds (B'.metric M t).frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle).isSmoothSection_zero
    have hn : (M t).l2NormSq (0 : 𝒜.LocalFamily (DeformationDomainFiber r s V)) ≤ 0 * (M t).l2NormSq u := by
      have := l2NormSq_le_of_norm_le_mul (M t) (isContinuous_norm_of_isSmoothSection (positiveFieldCocycle_isOrthogonalCocycle (B'.metric M t) hP).norm_apply_eq h0)
        (isContinuous_norm_of_configCocycle (B'.metric M t) hP hu.1) le_rfl fun a x _ => by simp
      simpa using this
    have := hC t B' c H u hu 0 h0 hn
    simp only [Pi.zero_apply, zero_sub] at this
    exact this

end WordValueDerivBound

theorem wordValueDerivUniformL2Bound_holds [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact SourcesAreSmoothSections]
    [Fact WordValuesAreSections] [Fact WordValuesUniformlyBounded] [Fact DeformationOperatorLocalCalculus] [Fact L4CovariantDerivBound] [Fact UniformL4Bound] [Fact CovariantDerivL2Estimate]
    [Fact CurvatureVolumeBounded] : WordValueDerivUniformL2Bound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hMp b m κ hB w hw
  obtain ⟨C, hC⟩ := WordValueDerivBound.l2NormSq_wordValueDeriv_le M hP hMp hB w hw
  exact ⟨C, fun t ht B' c h1 h2 h3 h4 u hu => hC t B' c ⟨ht, h1, h2, h3, h4⟩ u hu⟩

instance instFactWordValueDerivBounds
    [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact SourcesAreSmoothSections] [Fact WordValuesAreSections]
    [Fact WordValuesUniformlyBounded] [Fact DeformationOperatorLocalCalculus] [Fact L4CovariantDerivBound] [Fact UniformL4Bound] [Fact CovariantDerivL2Estimate] [Fact CurvatureVolumeBounded] :
    Fact WordValueDerivUniformL2Bound := ⟨wordValueDerivUniformL2Bound_holds⟩

end MonopoleEquations
