import MonopoleEquations.NeckSplicingLimits.NeckSphereNormBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open NeckSphereBounds

theorem cokernelFamilyNeckBound [Fact AdjointSolutionNeckDecay] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact TendstoSmoothLocallyProperties] : CokernelFamilyNeckBound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hH ξ ξ' ψ hPr v
  have hC : TendstoSmoothLocallyProperties := Fact.out
  have hP : P.IsQuaternionicUnitary := hSet.isAdmissible
  obtain ⟨C, K, R, j, hRU, hLF, hW, hN, -⟩ := hH.bubbleVertexControl v
  have hT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hH.bubbleTreeConvergence
  have hE := (Fact.out : BubbleTreeNeckConvergence) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hH.bubbleTreeConvergence v
  have hscl := hH.bubbleTreeConvergence.isBlowUpSequenceAt v
  set K' : ℝ := (p.numWords : ℝ) ^ 2 * |K 0| + p.numWords * |K 0| with hK'
  have hpar : ∀ᶠ n in (l : Filter ι), 0 < parentScale T.parent lam v n ∧ parentScale T.parent lam v n ≤ 1 := by
    cases hpv : T.parent v with
    | none => exact Filter.Eventually.of_forall fun n => by simp [parentScale, hpv]
    | some u =>
      filter_upwards [(hH.bubbleTreeConvergence.isBlowUpSequenceAt u).tendsto_scale_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
      simp only [parentScale, hpv, Option.elim]
      exact ⟨(hH.bubbleTreeConvergence.isBlowUpSequenceAt u).scale_pos n, hn.le⟩
  have hfam : ∀ᶠ n in (l : Filter ι), ξ n ∈ p.chiralAdjointSolutionSet (𝒟.metric (z n).time) (z n).configuration ∧
      ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ n) ≤ 1 := hPr.isBoundedChiralAdjointFamily
  have hev : ∀ᶠ n in (l : Filter ι), 0 < lam v n ∧ 0 < parentScale T.parent lam v n ∧
      parentScale T.parent lam v n ≤ 1 ∧ ContDiffOn ℝ ∞ ((ξ n).1 (T.chartIndex v)) (ball (T.chartBasePoint v) R) ∧
      ContDiffOn ℝ ∞ (fun x => (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst)
        (ball (T.chartBasePoint v) R) ∧ ∀ x ∈ ball (T.chartBasePoint v) R,
        P.chiralOperatorAdjoint (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n) ((ξ n).1 (T.chartIndex v)) x =
          (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst ∧
        ‖(p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst‖ ≤ K' ∧
        iteratedCovariantDerivNormSq (frameSeq 𝒟 z (T.chartIndex v) n) (P.positiveSpinorConnection (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n)) 1
          (fun x => (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst) x ≤ K' * (1 + j n 0 x) := by
    filter_upwards [hfam, hW, hLF.eventually_controlled, hpar] with n hXi hWn hctl hparn
    have hγ := norm_parameter_le_one_of_spinorParameterInner_le_one (𝒟.metric (z n).time) (ξ n) hXi.2
    refine ⟨hscl.scale_pos n, hparn.1, hparn.2, (hXi.1.1.1.1 (T.chartIndex v)).mono hRU,
      contDiffOn_fst_sum_smul _ _ _ fun i => (hWn i).contDiffOn, fun x hx => ⟨hXi.1.2 (T.chartIndex v) x (hRU hx), ?_⟩⟩
    have hb := norm_and_jet_fst_sum_smul_le P (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n) (ball (T.chartBasePoint v) R) isOpen_ball (ξ n).2.1 hγ
      (fun i => (𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) (T.chartIndex v)) (fun i => (hWn i).contDiffOn) (K 0) (j n 0)
      (fun i => (hWn i).norm_le) (fun i x hx => by simpa using (hWn i).iteratedDerivNormSq_succ_le 0 x hx) x hx
    exact le_sq_mul_abs_add_mul_abs (Nat.cast_nonneg _) (jetDensity_zero_nonneg hctl x hx) hb.1 hb.2
  have hin := exists_norm_le_on_large_rescaled_sphere hC hP (χ := fun n => (ξ n).1 (T.chartIndex v)) ((hT.1.shrinkingAffineChart v).tendsto_linearPart) (hT.1.shrinkingAffineChart v).isInvertible_limitLinearPart
    (Filter.Eventually.of_forall hscl.scale_pos) (hT.2.2.1 v).1 (hH.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom v).eventuallyUnitaryLocally_gauge hscl.norm_rotation_eq_one.2
    (hPr.tendstoBubbleProfiles v)
  have hout : ∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ x,
      ‖x - zv v n‖ = δ * parentScale T.parent lam v n → ‖(ξ n).1 (T.chartIndex v) x‖ ≤ M / parentScale T.parent lam v n ^ 2 := by
    cases hpv : T.parent v with
    | none =>
      have hpl : parentScale T.parent lam v = fun _ => 1 := by funext n; simp [parentScale, hpv]
      rw [hpl]
      obtain ⟨-, K'', hK''f, hK''iff, -⟩ := hE.2.2.2.2 (T.chartIndex v)
      obtain ⟨ε0, hε0, hsep⟩ := exists_pos_le_norm_sub_of_finite hK''f (T.chartBasePoint v)
      have hR : 0 < R := hLF.radius_pos_and_le_one.1
      refine exists_norm_le_on_small_sphere_of_tendsto hC hP (hH.bubbleTreeConvergence.tendstoModGaugeOffFinite.eventuallyUnitary (T.chartIndex v)) (hPr.tendsto_base.1 (T.chartIndex v)) hscl.tendsto_center
        (lt_min hε0 hR) ?_
      intro y hy1 hy2
      have hyU : y ∈ 𝒜.chartTarget (T.chartIndex v) := hRU (by
        rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hy2 (min_le_right _ _))
      refine ⟨hyU, fun hS => ?_⟩
      have hK : y ∈ K'' := (hK''iff y).2 ⟨hyU, hS⟩
      have hne : y ≠ T.chartBasePoint v := fun h => by
        rw [h, sub_self, norm_zero] at hy1; exact lt_irrefl _ hy1
      have := hsep y hK hne
      linarith [min_le_left ε0 R]
    | some u =>
      have hpl : parentScale T.parent lam v = fun n => lam u n := by funext n; simp [parentScale, hpv]
      rw [hpl]
      have hch : T.chartIndex v = T.chartIndex u := (hH.bubbleTreeConvergence.parent_lt_and_basePoint_eq v u hpv).2.2
      obtain ⟨-, y, hy, hz⟩ := hH.bubbleTreeConvergence.scale_ratio_tendsto_zero v u hpv
      rw [hch] at hz
      have hu := exists_norm_le_on_small_sphere_at_parent_scale hC hP (χ := fun n => (ξ n).1 (T.chartIndex u)) (zv := zv v) ((hT.1.shrinkingAffineChart u).tendsto_linearPart)
        (hT.1.shrinkingAffineChart u).isInvertible_limitLinearPart (Filter.Eventually.of_forall (hH.bubbleTreeConvergence.isBlowUpSequenceAt u).scale_pos) (hT.2.2.1 u).1
        (hH.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom u).eventuallyUnitaryLocally_gauge (hH.bubbleTreeConvergence.isBlowUpSequenceAt u).norm_rotation_eq_one.2 (hPr.tendstoBubbleProfiles u) hy hz
      rw [hch]; exact hu
  exact (Fact.out : AdjointSolutionNeckDecay) r s V P (fun _ => 0) hP ι l C K (frameSeq 𝒟 z (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) j
    (T.chartBasePoint v) R ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) hLF (zv v) (lam v) (parentScale T.parent lam v)
    (fun n => (ξ n).1 (T.chartIndex v)) (fun n x => (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (ξ n).2.1 (T.chartIndex v) x).fst) K'
    hscl.tendsto_center hev hN hin hout

instance instFactCokernelFamilyNeckBound
    [Fact AdjointSolutionNeckDecay] [Fact BubbleTreeCombinatorics] [Fact BubbleTreeNeckConvergence] [Fact TendstoSmoothLocallyProperties] : Fact CokernelFamilyNeckBound := ⟨cokernelFamilyNeckBound⟩

end MonopoleEquations
