import MonopoleEquations.QuotientGluingModel.RetractionHomotopy
open Set FourManifoldQuotient
open scoped ContinuousMap
noncomputable section
namespace MonopoleEquations.RetractionHomotopy
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

lemma retractionHomotopy_one_mem_positiveLogRadiusLocus (hP : g.FibrePushProperties) (hM : g.PushMonotone) (u : ComplexTwoSpace) (hu : u ∈ genericLocus) : retractionHomotopy g (1, u) ∈ g.positiveLogRadiusLocus := by
  have w1 : g.fibrePush .horizontalNeg 1 (clampedPhase 0 1) u ∈ genericLocus := hP.push_mem_genericLocus _ _ _ _ le_rfl (clampedPhase_mem_Icc _ _) hu
  have w2 : g.fibrePush .horizontalNegDeck (1 / 2) (clampedPhase 1 1) (g.fibrePush .horizontalNeg 1 (clampedPhase 0 1) u) ∈ genericLocus :=
    hP.push_mem_genericLocus _ _ _ _ (by norm_num) (clampedPhase_mem_Icc _ _) w1
  have hm := (continuousOn_retractionHomotopy hP).2 (1, u) ⟨⟨zero_le_one, le_rfl⟩, hu⟩
  rw [mem_positiveLogRadiusLocus_iff hM hm]
  intro D
  have key : (1 / 2 : ℝ) ≤ g.cappedTubeHeight D (retractionHomotopy g (1, u)) := by
    refine le_cappedTubeHeight_iteratedPush hP hM (1 / 2) (evalPushes phasedPushesOtherFaces 1) (admissiblePushes_evalPushes admissibleParameterList_phasedPushesOtherFaces ⟨zero_le_one, le_rfl⟩) ?_ _ w2 D ?_
    · intro e he
      simp only [evalPushes, phasedPushesOtherFaces, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp, clampedPhase_one _ (by norm_num), by norm_num⟩
    · by_cases hD : D = .horizontalNegDeck
      · subst hD; right; rw [clampedPhase_one 1 (by norm_num)]; exact le_cappedTubeHeight_fibrePush_one hP (by norm_num) w1
      · left; cases D <;> simp_all [evalPushes, phasedPushesOtherFaces]
  linarith

lemma retractionHomotopy_mem_positiveLogRadiusLocus (hP : g.FibrePushProperties) (hM : g.PushMonotone) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {u : ComplexTwoSpace}
    (hu : u ∈ g.positiveLogRadiusLocus) : retractionHomotopy g (τ, u) ∈ g.positiveLogRadiusLocus := by
  have hu0 : u ∈ genericLocus := hu.1
  have hpu := (mem_positiveLogRadiusLocus_iff hM hu0).1 hu
  set w1 := g.fibrePush .horizontalNeg 1 (clampedPhase 0 τ) u with hw1
  have m1 : w1 ∈ genericLocus := hP.push_mem_genericLocus _ _ _ _ le_rfl (clampedPhase_mem_Icc _ _) hu0
  have p1 : ∀ D, 0 < g.cappedTubeHeight D w1 := fun D =>
    (hpu D).trans_le (cappedTubeHeight_le_fibrePush hP hM (fun h => by simp at h) le_rfl (clampedPhase_mem_Icc _ _) hu0)
  set w2 := g.fibrePush .horizontalNegDeck (1 / 2) (clampedPhase 1 τ) w1 with hw2
  have m2 : w2 ∈ genericLocus := hP.push_mem_genericLocus _ _ _ _ (by norm_num) (clampedPhase_mem_Icc _ _) m1
  have p2 : ∀ D, 0 < g.cappedTubeHeight D w2 := by
    by_cases hs : clampedPhase 1 τ = 0
    · have : w2 = w1 := hP.push_eq_self_of_eq_zero_or_le _ _ _ _ (by norm_num) (Or.inl hs)
      rw [this]; exact p1
    · have h0 := clampedPhase_zero_eq_one_of_ne_zero hs
      have h13 : 1 ≤ g.cappedTubeHeight .horizontalNeg w1 := by
        rw [hw1, h0]; exact le_cappedTubeHeight_fibrePush_one hP le_rfl hu0
      intro D
      by_cases hD : D = .horizontalNeg
      · subst hD
        have hb := hM.rhoT_horizontalNeg_push_horizontalNegDeck_ge (1 / 2) (clampedPhase 1 τ) w1 (by norm_num) (clampedPhase_mem_Icc _ _) m1
        have hmx : max 0 (1 / 2 - g.cappedTubeHeight .horizontalNegDeck w1) ≤ 1 / 2 :=
          max_le (by norm_num) (by linarith [p1 .horizontalNegDeck])
        linarith
      · exact (p1 D).trans_le (cappedTubeHeight_le_fibrePush hP hM (fun h => hD h.2) (by norm_num) (clampedPhase_mem_Icc _ _) m1)
  have hm := (continuousOn_retractionHomotopy hP).2 (τ, u) ⟨hτ, hu0⟩
  rw [mem_positiveLogRadiusLocus_iff hM hm]
  intro D
  exact (p2 D).trans_le (cappedTubeHeight_le_iteratedPush hP hM (evalPushes phasedPushesOtherFaces τ) (admissiblePushes_evalPushes admissibleParameterList_phasedPushesOtherFaces hτ) (evalPushes_phasedPushesOtherFaces_ne_horizontalNegDeck τ) w2 m2 D)

theorem hasAlternatingRankSum_positiveLogRadiusLocus_two (hB : AlternatingRankSumBasicProperties) (hMp : FourManifoldQuotient.GenericLocusAlternatingRankSumTwo) (hP : g.FibrePushProperties) (hM : g.PushMonotone) :
    HasAlternatingRankSum ↥g.positiveLogRadiusLocus 2 := by
  obtain ⟨hc, hm⟩ := continuousOn_retractionHomotopy hP
  have hPM : ∀ u ∈ g.positiveLogRadiusLocus, u ∈ genericLocus := fun u hu => hu.1
  have hcont : Continuous (fun y : unitInterval × ↥genericLocus => retractionHomotopy g ((y.1 : ℝ), (y.2 : ComplexTwoSpace))) :=
    hc.comp_continuous (by fun_prop) (fun y => ⟨y.1.2, y.2.2⟩)
  have hcont' : Continuous (fun y : unitInterval × ↥g.positiveLogRadiusLocus => retractionHomotopy g ((y.1 : ℝ), (y.2 : ComplexTwoSpace))) :=
    hc.comp_continuous (by fun_prop) (fun y => ⟨y.1.2, hPM _ y.2.2⟩)
  let f : C(↥genericLocus, ↥g.positiveLogRadiusLocus) :=
    ⟨fun u => ⟨retractionHomotopy g (((1 : unitInterval) : ℝ), (u : ComplexTwoSpace)), by simpa using retractionHomotopy_one_mem_positiveLogRadiusLocus hP hM u.1 u.2⟩,
      Continuous.subtype_mk (hcont.comp (continuous_const.prodMk continuous_id))
        (fun u => by simpa using retractionHomotopy_one_mem_positiveLogRadiusLocus hP hM u.1 u.2)⟩
  let i : C(↥g.positiveLogRadiusLocus, ↥genericLocus) := ⟨fun u => ⟨u.1, hPM _ u.2⟩, continuous_subtype_val.subtype_mk _⟩
  let F1 : ContinuousMap.Homotopy (ContinuousMap.id ↥genericLocus) (i.comp f) :=
    { toFun := fun y => ⟨retractionHomotopy g ((y.1 : ℝ), (y.2 : ComplexTwoSpace)), hm _ ⟨y.1.2, y.2.2⟩⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun u => Subtype.ext (by simpa using retractionHomotopy_zero hP u.1)
      map_one_left := fun u => rfl }
  let F2 : ContinuousMap.Homotopy (ContinuousMap.id ↥g.positiveLogRadiusLocus) (f.comp i) :=
    { toFun := fun y => ⟨retractionHomotopy g ((y.1 : ℝ), (y.2 : ComplexTwoSpace)), retractionHomotopy_mem_positiveLogRadiusLocus hP hM y.1.2 y.2.2⟩
      continuous_toFun := hcont'.subtype_mk _
      map_zero_left := fun u => Subtype.ext (by simpa using retractionHomotopy_zero hP u.1)
      map_one_left := fun u => rfl }
  let e : ↥genericLocus ≃ₕ ↥g.positiveLogRadiusLocus :=
    { toFun := f, invFun := i, left_inv := ⟨F1.symm⟩, right_inv := ⟨F2.symm⟩ }
  exact hB.2.2.2.1 _ _ 2 e hMp

end MonopoleEquations.RetractionHomotopy

namespace MonopoleEquations.BubbleGluing

theorem admissibleHasRetractionFamily_of_pushMonotone [Fact AdmissiblePushProperties] [Fact AdmissiblePushMonotone] : MonopoleEquations.BubbleGluing.AdmissibleHasRetractionFamily := fun g hg =>
  RetractionHomotopy.existsRetractionFamily_of_pushMonotone ((Fact.out : AdmissiblePushProperties) g hg) ((Fact.out : AdmissiblePushMonotone) g hg)

instance instFactAdmissibleHasRetractionFamily [Fact AdmissiblePushProperties] [Fact AdmissiblePushMonotone] :
    Fact MonopoleEquations.BubbleGluing.AdmissibleHasRetractionFamily := ⟨admissibleHasRetractionFamily_of_pushMonotone⟩

theorem positiveLocusAlternatingRankSum_of_pushMonotone [Fact AdmissiblePushProperties] [Fact AdmissiblePushMonotone] [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.GenericLocusAlternatingRankSumTwo] :
    MonopoleEquations.BubbleGluing.PositiveLocusAlternatingRankSum := fun g hg =>
  RetractionHomotopy.hasAlternatingRankSum_positiveLogRadiusLocus_two Fact.out Fact.out ((Fact.out : AdmissiblePushProperties) g hg) ((Fact.out : AdmissiblePushMonotone) g hg)

instance instFactPositiveLocusAlternatingRankSum [Fact AdmissiblePushProperties] [Fact AdmissiblePushMonotone]
    [Fact FourManifoldQuotient.AlternatingRankSumBasicProperties] [Fact FourManifoldQuotient.GenericLocusAlternatingRankSumTwo] : Fact MonopoleEquations.BubbleGluing.PositiveLocusAlternatingRankSum :=
  ⟨positiveLocusAlternatingRankSum_of_pushMonotone⟩

end MonopoleEquations.BubbleGluing
