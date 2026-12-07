import MonopoleEquations.ThinTubeGluing.ComponentwiseBracketFrameDerivative
open scoped ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
open GaugeExponentialExpansion

set_option maxHeartbeats 1600000 in
theorem gaugeActionExpansionBound [Fact NormalizedOneAddIsGaugeChart] [Fact JetProductRuleBound] : GaugeActionExpansionBound := by
  intro K K' U₀ M hN
  have h : NormalizedOneAddIsGaugeChart := Fact.out
  have hM0 : 0 ≤ |M| := abs_nonneg M
  obtain ⟨θ1, hθ1, C1, hC1, H1⟩ := exists_integralJetNormSq_apply_le_sq_of_fderiv_zero hN (k := 8) (by norm_num) (fun w => mapComponentwise (adjointSecondOrderRemainder w))
    (mapComponentwise.contDiff.comp (contDiff_adjointSecondOrderRemainder h)) (by simp [adjointSecondOrderRemainder_zero h]) (fderiv_mapComponentwise_comp_zero_of_fderiv_zero (contDiff_adjointSecondOrderRemainder h) (fderiv_adjointSecondOrderRemainder_zero h))
    (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|)
  obtain ⟨θ2, hθ2, C2, hC2, H2⟩ := exists_integralJetNormSq_apply_le_sq_add hN (k := 8) (by norm_num) (fun w => mapComponentwise (adjointFirstOrderRemainder w))
    (mapComponentwise.contDiff.comp (contDiff_adjointFirstOrderRemainder h)) (by simp [adjointFirstOrderRemainder_zero h])
  obtain ⟨θ3, hθ3, C3, hC3, H3⟩ := exists_integralJetNormSq_apply_le_sq_add hN (k := 8) (by norm_num) (fun w => mapComponentwise (oneSubRightLogDeriv w))
    (mapComponentwise.contDiff.comp (contDiff_oneSubRightLogDeriv h)) (by simp [oneSubRightLogDeriv_zero h])
  obtain ⟨θ4, hθ4, C4, hC4, H4⟩ := exists_integralJetNormSq_apply_le_sq_of_fderiv_zero hN (k := 9) (by norm_num) actionSecondOrderRemainder (contDiff_actionSecondOrderRemainder h) (actionSecondOrderRemainder_zero h) (fderiv_actionSecondOrderRemainder_zero h)
    (‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|)
  obtain ⟨θ5, hθ5, C5, hC5, H5⟩ := exists_integralJetNormSq_apply_le_sq_add hN (k := 9) (by norm_num) actionFirstOrderRemainder (contDiff_actionFirstOrderRemainder h) (actionFirstOrderRemainder_zero h)
  obtain ⟨Cd, hCd, Hd⟩ := exists_integralJetNormSq_firstOrderOp_le (W := GaugeAlgebra) (W' := CotangentTensor GaugeAlgebra) 8
  obtain ⟨Cr, hCr, Hr⟩ := exists_integralJetNormSq_clm_apply_le (W := GaugeAlgebra) (W' := MatterSpace) 9
  obtain ⟨M1, hM1, hM1a, hM1b⟩ : ∃ M1 : ℝ, 0 ≤ M1 ∧ ‖frameComponentMap‖ * |M| ≤ M1 ∧
      ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|) ≤ M1 :=
    ⟨‖frameComponentMap‖ * |M| + ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|), by positivity, by
      have : 0 ≤ ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|) := by positivity
      linarith, by
      have : 0 ≤ ‖frameComponentMap‖ * |M| := by positivity
      linarith⟩
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ D = Cd * M1 ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨Dr, hDr0, hDr⟩ : ∃ Dr : ℝ, 0 ≤ Dr ∧
      Dr = Cr * (‖(bifundamentalDoubletFirstRep.infinitesimalAction).flip‖ * (‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|)) ^ 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨η₀, hη₀, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ θ1 ∧ η₀ ≤ θ2 ∧ η₀ ≤ θ3 ∧
      η₀ ≤ θ4 ∧ η₀ ≤ θ5 ∧ D * η₀ ≤ θ3 := by
    refine ⟨min (min (min θ1 θ2) (min θ3 θ4)) (min θ5 (θ3 / (D + 1))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 0 < θ3 / (D + 1) := by positivity
      exact lt_min (lt_min (lt_min hθ1 hθ2) (lt_min hθ3 hθ4)) (lt_min hθ5 this)
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have h1 : min (min (min θ1 θ2) (min θ3 θ4)) (min θ5 (θ3 / (D + 1))) ≤ θ3 / (D + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : D * (θ3 / (D + 1)) ≤ θ3 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_left h1 hD0).trans h2
  obtain ⟨Cq, hCq0, hCq⟩ : ∃ Cq : ℝ, 0 ≤ Cq ∧
      Cq = 4 * C1 + 4 * C2 + 2 * C3 * (1 + D) ^ 2 + 2 * C4 + 2 * C5 := ⟨_, by positivity, rfl⟩
  refine ⟨η₀, hη₀, max Cq (8 * Cq * η₀ + 4 + 2 * D + 2 * Dr), le_max_of_le_left hCq0, ?_⟩
  intro U e c v η hKU he hc hv hη heM hcM hηs hvs
  have hU : IsOpen U := he.isOpen
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hKU' : K ⊆ U := hKK'.trans hKU
  have hcM' : JetNormLeOn K' 9 |M| c := fun x hx j hj => (hcM x hx j hj).trans (le_abs_self M)
  have heM' : JetNormLeOn K' 9 |M| e := fun x hx j hj => (heM x hx j hj).trans (le_abs_self M)
  have hA : ContDiffOn ℝ ∞ (potentialPart c) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have ha : ContDiffOn ℝ ∞ (potentialPart v) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv
  have hP : ContDiffOn ℝ ∞ (spinorPart c) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc
  have hφ : ContDiffOn ℝ ∞ (spinorPart v) U := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hv
  have hAM9 : JetNormLeOn K' 9 (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|) (potentialPart c) := jetNormLeOn_clm_comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) hU hKU hc hcM'
  have hAM : JetNormLeOn K' 8 (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|) (potentialPart c) := jetNormLeOn_of_le_order hAM9 (by norm_num)
  have hPM : JetNormLeOn K' 9 (‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ * |M|) (spinorPart c) := jetNormLeOn_clm_comp (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) hU hKU hc hcM'
  have hηd : ∀ x ∈ U, DifferentiableAt ℝ η x := fun x hx =>
    (hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hDη : ContDiffOn ℝ ∞ (fun y => fderiv ℝ η y) U := hη.fderiv_of_isOpen hU (by simp)
  have hpe : ContDiffOn ℝ ∞ (fun y => frameComponentMap (e y)) U := frameComponentMap.contDiff.comp_contDiffOn he.contDiffOn
  have hbr : ContDiffOn ℝ ∞ (fun y => componentwiseBracket (potentialPart c y)) U := componentwiseBracket.contDiff.comp_contDiffOn hA
  have hdTs : ContDiffOn ℝ ∞ (frameDerivative e η) U := hpe.clm_apply hDη
  have e9 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K' 9 η
  have e89 : integralJetNormSq K' 8 η ≤ integralJetNormSq K' 9 η := NonlinearCompositionEstimate.integralJetNormSq_mono_order hN.isCompact_outer hU hKU (by norm_num) hη
  have e8 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K' 8 η
  have a8 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K' 8 (potentialPart v)
  have p9 := NonlinearCompositionEstimate.integralJetNormSq_nonneg K' 9 (spinorPart v)
  have hmix : mixedIntegralJetNormSq K' 8 v = integralJetNormSq K' 8 (potentialPart v) + integralJetNormSq K' 9 (spinorPart v) := rfl
  have hjet1 : ∀ x ∈ K', ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun y => frameComponentMap (e y)) x‖ ≤ M1 ∧
      ‖iteratedFDeriv ℝ j (fun y => componentwiseBracket (potentialPart c y)) x‖ ≤ M1 := fun x hx j hj =>
    ⟨(jetNormLeOn_clm_comp frameComponentMap hU hKU he.contDiffOn heM' x hx j (by omega)).trans hM1a,
     (jetNormLeOn_clm_comp componentwiseBracket hU hKU hA hAM9 x hx j (by omega)).trans hM1b⟩
  have hdK' : integralJetNormSq K' 8 (frameDerivative e η) ≤ D * integralJetNormSq K' 9 η := by
    rw [frameDerivative_eq_firstOrderOp, hD]
    refine Hd K' U M1 η _ _ hN.isCompact_outer hU hKU hη hpe contDiffOn_const fun x hx j hj => ⟨(hjet1 x hx j hj).1, ?_⟩
    simp [hM1]
  have hRx : ∀ x ∈ U, (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) x =
      WithLp.toLp 2 (mapComponentwise (adjointSecondOrderRemainder (η x)) (potentialPart c x) + mapComponentwise (adjointFirstOrderRemainder (η x)) (potentialPart v x) + mapComponentwise (oneSubRightLogDeriv (η x)) (frameDerivative e η x),
        actionSecondOrderRemainder (η x) (spinorPart c x) + actionFirstOrderRemainder (η x) (spinorPart v x)) := fun x hx => fieldGaugeTransform_sub_infinitesimalGaugeAction_eq h e c v η x (hηd x hx)
  have hRA : EqOn (potentialPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η))
      (fun x => mapComponentwise (adjointSecondOrderRemainder (η x)) (potentialPart c x) + mapComponentwise (adjointFirstOrderRemainder (η x)) (potentialPart v x) + mapComponentwise (oneSubRightLogDeriv (η x)) (frameDerivative e η x)) U :=
    fun x hx => by simp only [potentialPart]; rw [hRx x hx]; rfl
  have hRP : EqOn (spinorPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η))
      (fun x => actionSecondOrderRemainder (η x) (spinorPart c x) + actionFirstOrderRemainder (η x) (spinorPart v x)) U :=
    fun x hx => by simp only [spinorPart]; rw [hRx x hx]; rfl
  have hT1 : ContDiffOn ℝ ∞ (fun x => mapComponentwise (adjointSecondOrderRemainder (η x)) (potentialPart c x)) U :=
    ((mapComponentwise.contDiff.comp (contDiff_adjointSecondOrderRemainder h)).comp_contDiffOn hη).clm_apply hA
  have hT2 : ContDiffOn ℝ ∞ (fun x => mapComponentwise (adjointFirstOrderRemainder (η x)) (potentialPart v x)) U :=
    ((mapComponentwise.contDiff.comp (contDiff_adjointFirstOrderRemainder h)).comp_contDiffOn hη).clm_apply ha
  have hT3 : ContDiffOn ℝ ∞ (fun x => mapComponentwise (oneSubRightLogDeriv (η x)) (frameDerivative e η x)) U :=
    ((mapComponentwise.contDiff.comp (contDiff_oneSubRightLogDeriv h)).comp_contDiffOn hη).clm_apply hdTs
  have hS1 : ContDiffOn ℝ ∞ (fun x => actionSecondOrderRemainder (η x) (spinorPart c x)) U := ((contDiff_actionSecondOrderRemainder h).comp_contDiffOn hη).clm_apply hP
  have hS2 : ContDiffOn ℝ ∞ (fun x => actionFirstOrderRemainder (η x) (spinorPart v x)) U := ((contDiff_actionFirstOrderRemainder h).comp_contDiffOn hη).clm_apply hφ
  have sη : integralJetNormSq K' 9 η ≤ η₀ := hηs
  have sa : integralJetNormSq K' 8 (potentialPart v) ≤ η₀ := by linarith
  have sp : integralJetNormSq K' 9 (spinorPart v) ≤ η₀ := by linarith
  have b1 := H1 U η (potentialPart c) hU hKU hη hA (by linarith) hAM
  have b2 := H2 U η (potentialPart v) hU hKU hη ha (by linarith) (by linarith)
  have b3 := H3 U η (frameDerivative e η) hU hKU hη hdTs (by linarith)
    (hdK'.trans ((mul_le_mul_of_nonneg_left sη hD0).trans hη6))
  have b4 := H4 U η (spinorPart c) hU hKU hη hP (by linarith) hPM
  have b5 := H5 U η (spinorPart v) hU hKU hη hφ (by linarith) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = integralJetNormSq K' 9 η + mixedIntegralJetNormSq K' 8 v := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs, hmix]; positivity
  have hss : s ≤ 2 * η₀ := by rw [hs]; linarith
  have q1' : integralJetNormSq K' 8 η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ e8 (by rw [hs, hmix]; linarith) 2
  have q2' : (integralJetNormSq K' 8 η + integralJetNormSq K' 8 (potentialPart v)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [hs, hmix]; linarith) 2
  have q3' : (integralJetNormSq K' 8 η + integralJetNormSq K' 8 (frameDerivative e η)) ^ 2 ≤ ((1 + D) * s) ^ 2 := by
    refine pow_le_pow_left₀ (add_nonneg e8 (NonlinearCompositionEstimate.integralJetNormSq_nonneg _ _ _)) ?_ 2
    have : D * integralJetNormSq K' 9 η ≤ D * s := mul_le_mul_of_nonneg_left (by rw [hs, hmix]; linarith) hD0
    have : integralJetNormSq K' 8 η ≤ s := by rw [hs, hmix]; linarith
    linarith
  have q4' : integralJetNormSq K' 9 η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ e9 (by rw [hs, hmix]; linarith) 2
  have q5' : (integralJetNormSq K' 9 η + integralJetNormSq K' 9 (spinorPart v)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [hs, hmix]; linarith) 2
  have hRAb : integralJetNormSq K 8 (potentialPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) ≤
      4 * C1 * s ^ 2 + 4 * C2 * s ^ 2 + 2 * C3 * (1 + D) ^ 2 * s ^ 2 := by
    rw [NonlinearCompositionEstimate.integralJetNormSq_congr_of_eqOn hN.isCompact_inner hU hKU' hRA 8]
    refine (integralJetNormSq_add_add_le hN.isCompact_inner hU hKU' hT1 hT2 hT3 8).trans ?_
    have c1 := mul_le_mul_of_nonneg_left q1' hC1
    have c2 := mul_le_mul_of_nonneg_left q2' hC2
    have c3 := mul_le_mul_of_nonneg_left q3' hC3
    linarith
  have hRPb : integralJetNormSq K 9 (spinorPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) ≤ 2 * C4 * s ^ 2 + 2 * C5 * s ^ 2 := by
    rw [NonlinearCompositionEstimate.integralJetNormSq_congr_of_eqOn hN.isCompact_inner hU hKU' hRP 9]
    refine (integralJetNormSq_add_le hN.isCompact_inner hU hKU' hS1 hS2 9).trans ?_
    have c4 := mul_le_mul_of_nonneg_left q4' hC4
    have c5 := mul_le_mul_of_nonneg_left q5' hC5
    linarith
  have hR : mixedIntegralJetNormSq K 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) ≤ Cq * s ^ 2 := by
    show integralJetNormSq K 8 _ + integralJetNormSq K 9 _ ≤ _
    rw [hCq]
    linarith
  have hIA : potentialPart (infinitesimalGaugeAction e c η) = fun x => -(firstOrderOp (fun y => frameComponentMap (e y)) (fun y => componentwiseBracket (potentialPart c y)) η x) := by
    funext x
    simp only [potentialPart, infinitesimalGaugeAction, QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.toLp_fst, covariantDeriv_adjointConnection_eq_firstOrderOp]
  have hIP : spinorPart (infinitesimalGaugeAction e c η) = fun x => (bifundamentalDoubletFirstRep.infinitesimalAction).flip (spinorPart c x) (η x) := rfl
  have hIAs : ContDiffOn ℝ ∞ (potentialPart (infinitesimalGaugeAction e c η)) U := by
    rw [hIA]; exact ((hpe.clm_apply hDη).add (hbr.clm_apply hη)).neg
  have hIPs : ContDiffOn ℝ ∞ (spinorPart (infinitesimalGaugeAction e c η)) U := by
    rw [hIP]; exact ((bifundamentalDoubletFirstRep.infinitesimalAction).flip.contDiff.comp_contDiffOn hP).clm_apply hη
  have hK9 : integralJetNormSq K 9 η ≤ integralJetNormSq K' 9 η := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hKK' 9 hη
  have hI1 : integralJetNormSq K 8 (potentialPart (infinitesimalGaugeAction e c η)) ≤ D * integralJetNormSq K' 9 η := by
    rw [hIA, integralJetNormSq_neg, hD]
    refine (Hd K U M1 η _ _ hN.isCompact_inner hU hKU' hη hpe hbr fun x hx j hj => hjet1 x (hKK' hx) j hj).trans ?_
    exact mul_le_mul_of_nonneg_left hK9 (by positivity)
  have hI2 : integralJetNormSq K 9 (spinorPart (infinitesimalGaugeAction e c η)) ≤ Dr * integralJetNormSq K' 9 η := by
    rw [hIP, hDr]
    refine (Hr K U _ η _ hN.isCompact_inner hU hKU' hη ((bifundamentalDoubletFirstRep.infinitesimalAction).flip.contDiff.comp_contDiffOn hP)
      fun x hx j hj => jetNormLeOn_clm_comp _ hU hKU hP hPM x (hKK' hx) j hj).trans ?_
    exact mul_le_mul_of_nonneg_left hK9 (by positivity)
  have hRAs : ContDiffOn ℝ ∞ (potentialPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) U :=
    ((hT1.add hT2).add hT3).congr hRA
  have hRPs : ContDiffOn ℝ ∞ (spinorPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) U :=
    (hS1.add hS2).congr hRP
  have hG : fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c =
      (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) + v + infinitesimalGaugeAction e c η := by abel
  have hGA := integralJetNormSq_add_add_le hN.isCompact_inner hU hKU' hRAs ha hIAs 8
  have hGP := integralJetNormSq_add_add_le hN.isCompact_inner hU hKU' hRPs hφ hIPs 9
  have ma := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hKK' 8 ha
  have mp := NonlinearCompositionEstimate.integralJetNormSq_mono_set hN.isCompact_outer hU hKU hKK' 9 hφ
  have hGb : mixedIntegralJetNormSq K 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c) ≤ (8 * Cq * η₀ + 4 + 2 * D + 2 * Dr) * s := by
    rw [hG]
    show integralJetNormSq K 8 (fun x => potentialPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) x + potentialPart v x + potentialPart (infinitesimalGaugeAction e c η) x) +
      integralJetNormSq K 9 (fun x => spinorPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) x + spinorPart v x + spinorPart (infinitesimalGaugeAction e c η) x) ≤ _
    have hsq : Cq * s ^ 2 ≤ 2 * Cq * η₀ * s := by
      have := mul_le_mul_of_nonneg_left hss (mul_nonneg hCq0 hs0)
      linarith
    have hRs : integralJetNormSq K 8 (potentialPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) +
        integralJetNormSq K 9 (spinorPart (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η)) ≤ Cq * s ^ 2 := hR
    have hes : integralJetNormSq K' 9 η ≤ s := by rw [hs, hmix]; linarith
    have hvs : integralJetNormSq K' 8 (potentialPart v) + integralJetNormSq K' 9 (spinorPart v) ≤ s := by rw [hs, hmix]; linarith
    have d1 : D * integralJetNormSq K' 9 η ≤ D * s := mul_le_mul_of_nonneg_left hes hD0
    have d2 : Dr * integralJetNormSq K' 9 η ≤ Dr * s := mul_le_mul_of_nonneg_left hes hDr0
    linarith
  rw [← hs]
  refine ⟨hR.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  exact hGb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0)

instance instFactGaugeActionExpansionBound [Fact NormalizedOneAddIsGaugeChart] [Fact JetProductRuleBound] : Fact GaugeActionExpansionBound :=
  ⟨gaugeActionExpansionBound⟩

end MonopoleEquations
