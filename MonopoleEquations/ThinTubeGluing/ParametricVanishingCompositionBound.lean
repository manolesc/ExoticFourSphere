import MonopoleEquations.ThinTubeGluing.SegmentAverageFibreExpansion
open scoped ContDiff Topology
open MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations

open NonlinearCompositionEstimate FibreCutoffExpansion in
theorem parametricVanishingCompositionBound_of_jetNormProductEstimate [Fact JetNormProductEstimate] : ParametricVanishingCompositionBound := by
  intro W₀ _ _ _ W _ _ _ W' _ _ _ K K' U k ρ n hN hk hρ hn hn0
  set O := interior K' with hOdef
  have hOo : IsOpen O := isOpen_interior
  obtain ⟨L1, hL1c, hKL1, hL1O⟩ := exists_compact_between hN.isCompact_inner hOo hN.subset_interior
  obtain ⟨L2, hL2c, hL1L2, hL2O⟩ := exists_compact_between hL1c hOo hL1O
  have hOsub : O ⊆ K' := interior_subset
  have hOU : O ⊆ U := hOsub.trans hN.subset_open
  have hL2K' : L2 ⊆ K' := hL2O.trans hOsub
  have hL1K' : L1 ⊆ K' := hL1O.trans hOsub
  have n1 : CompactNesting K L1 O := ⟨hN.isCompact_inner, hL1c, hOo, hKL1, hL1O⟩
  have n2 : CompactNesting L1 L2 O := ⟨hL1c, hL2c, hOo, hL1L2, hL2O⟩
  obtain ⟨C0w, hC0w⟩ := (Fact.out : FlatPointwiseJetBound) W₀ L1 L2 O 0 n2
  obtain ⟨C0f, hC0f⟩ := (Fact.out : FlatPointwiseJetBound) W L1 L2 O 0 n2
  set D := max (max C0w C0f) 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set η := ρ ^ 2 / (8 * D) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨CP, hCP0, hCP⟩ := integralJetNormSq_prodEquivCoordinateSpace_le (W₀ := W₀) (W := W) hL2c hOo hL2O k
  set R := CP * (η + η) with hR
  set G : RealFourSpace × ProdCoordinateSpace W₀ W → W' := fun p => fibreCutoff ρ hρ n (p.1, (prodEquivCoordinateSpace.symm p.2).1, (prodEquivCoordinateSpace.symm p.2).2) with hGdef
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ univ) := by
    refine (contDiffOn_fibreCutoff hN.isOpen hρ hn).comp (ContDiff.contDiffOn (by fun_prop)) ?_
    rintro ⟨x, z⟩ ⟨hx, -⟩
    exact ⟨hx, mem_univ _⟩
  obtain ⟨hM, hid⟩ := contDiffOn_segmentAverageFDerivSnd_and_expansion hN.isOpen hG
  set M' : RealFourSpace × ProdCoordinateSpace W₀ W → ContinuousLinearMapCoordSpace W W' := fun p => toEuclidean (segmentAverageFDerivSnd G p) with hM'def
  have hM' : ContDiffOn ℝ ∞ M' (U ×ˢ univ) :=
    (toEuclidean (E := W →L[ℝ] W')).contDiff.comp_contDiffOn hM
  have hQ : ContDiffOn ℝ ∞ (fun q : ℝ × RealFourSpace × ProdCoordinateSpace W₀ W => M' q.2) (univ ×ˢ O ×ˢ univ) :=
    hM'.comp contDiff_snd.contDiffOn fun q hq => ⟨hOU hq.2.1, mem_univ _⟩
  obtain ⟨C2, hC2⟩ := (Fact.out : SmoothCompositionNormBound) (ProdCoordinateSpace W₀ W) (ContinuousLinearMapCoordSpace W W') ℝ L1 L2 O (fun q => M' q.2) {0} k R n2
    hQ isCompact_singleton hk
  obtain ⟨CA, hCA, hA⟩ := (Fact.out : JetNormProductEstimate) W (ContinuousLinearMapCoordSpace W W') W' K L1 O k (fun _ => coordSpaceEval W W') n1 hk
    contDiffOn_const
  refine ⟨η, hη0, CA * max C2 0, mul_nonneg hCA (le_max_right _ _), fun V w f hV hK'V hw hf hwη hfη => ?_⟩
  have hOV : O ⊆ V := hOsub.trans hK'V
  have hwO : ContDiffOn ℝ ∞ w O := hw.mono hOV
  have hfO : ContDiffOn ℝ ∞ f O := hf.mono hOV
  have hw2 : integralJetNormSq L2 k w ≤ integralJetNormSq K' k w := integralJetNormSq_mono_set hN.isCompact_outer hV hK'V hL2K' k hw
  have hf2 : integralJetNormSq L2 k f ≤ integralJetNormSq K' k f := integralJetNormSq_mono_set hN.isCompact_outer hV hK'V hL2K' k hf
  have hw4 : integralJetNormSq L2 (0 + 4) w ≤ integralJetNormSq L2 k w := integralJetNormSq_mono_order hL2c hOo hL2O (by omega) hwO
  have hf4 : integralJetNormSq L2 (0 + 4) f ≤ integralJetNormSq L2 k f := integralJetNormSq_mono_order hL2c hOo hL2O (by omega) hfO
  have hsw : ∀ x ∈ L1, ‖w x‖ < ρ / 2 := fun x hx =>
    norm_lt_half_of_jetNormSq_zero_le (hC0w w hwO x hx) ((hw4.trans hw2).trans hwη) (integralJetNormSq_nonneg _ _ _)
      ((le_max_left _ _).trans (le_max_left _ _)) hD1 hη hρ
  have hsf : ∀ x ∈ L1, ‖f x‖ < ρ / 2 := fun x hx =>
    norm_lt_half_of_jetNormSq_zero_le (hC0f f hfO x hx) ((hf4.trans hf2).trans hfη) (integralJetNormSq_nonneg _ _ _)
      ((le_max_right _ _).trans (le_max_left _ _)) hD1 hη hρ
  obtain ⟨hPs, hPb⟩ := hCP w f hwO hfO
  have hPR : integralJetNormSq L2 k (fun y => prodEquivCoordinateSpace (w y, f y)) ≤ R := by
    refine hPb.trans (mul_le_mul_of_nonneg_left ?_ hCP0)
    linarith
  have hg : ContDiffOn ℝ ∞ (fun x => M' (x, prodEquivCoordinateSpace (w x, f x))) O :=
    hM'.comp (contDiffOn_id.prodMk hPs) fun x hx => ⟨hOU hx, mem_univ _⟩
  have hNem : integralJetNormSq L1 k (fun x => M' (x, prodEquivCoordinateSpace (w x, f x))) ≤ C2 := hC2 0 (mem_singleton _) _ hPs hPR
  have heq : integralJetNormSq K k (fun x => n (x, w x, f x)) =
      integralJetNormSq K k (fun x => coordSpaceEval W W' (f x) (M' (x, prodEquivCoordinateSpace (w x, f x)))) := by
    refine integralJetNormSq_congr_of_eqOn hN.isCompact_inner isOpen_interior hKL1 (fun x hx => ?_) k
    have hx1 : x ∈ L1 := interior_subset hx
    have hxU : x ∈ U := hOU (hL1O hx1)
    simp only [hM'def, coordSpaceEval_apply]
    have h1 := hid x hxU (prodEquivCoordinateSpace (w x, f x))
    rw [prodEquivCoordinateSpace_symm_apply_apply] at h1
    have h2 : G (x, prodEquivCoordinateSpace (w x, f x)) = n (x, w x, f x) := by
      simp only [hGdef, prodEquivCoordinateSpace_symm_apply_apply]
      exact fibreCutoff_eq_of_norm_le hρ n x (hsw x hx1).le (hsf x hx1).le
    have h3 : G (x, scaleSnd 0 (prodEquivCoordinateSpace (w x, f x))) = 0 := by
      simp only [hGdef, prodEquivCoordinateSpace_symm_scaleSnd_zero]
      exact fibreCutoff_apply_zero hρ hn0 hxU _
    rw [← h2, h1, h3, zero_add]
  have hfL : integralJetNormSq L1 k f ≤ integralJetNormSq K' k f := integralJetNormSq_mono_set hN.isCompact_outer hV hK'V hL1K' k hf
  rw [heq]
  calc integralJetNormSq K k (fun x => coordSpaceEval W W' (f x) (M' (x, prodEquivCoordinateSpace (w x, f x))))
      ≤ CA * integralJetNormSq L1 k f * integralJetNormSq L1 k (fun x => M' (x, prodEquivCoordinateSpace (w x, f x))) := hA f _ hfO hg
    _ ≤ CA * integralJetNormSq K' k f * max C2 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfL hCA) (hNem.trans (le_max_left _ _)) (integralJetNormSq_nonneg _ _ _)
          (mul_nonneg hCA (integralJetNormSq_nonneg _ _ _))
    _ = CA * max C2 0 * integralJetNormSq K' k f := by ring

instance instFactParametricVanishingCompositionBound [Fact JetNormProductEstimate] : Fact ParametricVanishingCompositionBound := ⟨parametricVanishingCompositionBound_of_jetNormProductEstimate⟩

end MonopoleEquations
