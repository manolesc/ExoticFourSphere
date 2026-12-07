import MonopoleEquations.NeckMetricEstimates.OrthogonalLinearODE
import MonopoleEquations.ConnectionsAndCurvature.LinearODEWellPosedness
import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasSmoothGluing
import MonopoleEquations.ConnectionsAndCurvature.CocycleTransitionTensorMaps
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeCorrectionCocycle

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def transitionRotationFamily (G : ℝ → OrthonormalFrameMetric 𝒜) (a b : Fin 𝒜.numCharts) (z : ℝ × RealFourSpace) : RealFourSpaceEnd := (G z.1).transitionRotation a b z.2
def timeDerivTransitionRotation (G : ℝ → OrthonormalFrameMetric 𝒜) (a b : Fin 𝒜.numCharts) (z : ℝ × RealFourSpace) : RealFourSpaceEnd := fderiv ℝ (transitionRotationFamily G a b) z (1, 0)
def gaugeCorrection (G : ℝ → OrthonormalFrameMetric 𝒜) (χ : Fin 𝒜.numCharts → X → ℝ) (a : Fin 𝒜.numCharts) (z : ℝ × RealFourSpace) : RealFourSpaceEnd :=
  -∑ k, χ k ((𝒜.chart a).symm z.2) • (star (transitionRotationFamily G a k z) * timeDerivTransitionRotation G a k z)

variable {G : ℝ → OrthonormalFrameMetric 𝒜} {χ : Fin 𝒜.numCharts → X → ℝ}

theorem contDiffOn_transitionRotationFamily (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (a b : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (transitionRotationFamily G a b) (univ ×ˢ 𝒜.overlap a b) := by
  have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (z.1, 𝒜.transition a b z.2)) (univ ×ˢ 𝒜.overlap a b) :=
    contDiff_fst.contDiffOn.prodMk
      ((hA.contDiffOn_transition a b).comp contDiff_snd.contDiffOn fun z hz => hz.2)
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (G z.1).frame b (𝒜.transition a b z.2)) (univ ×ˢ 𝒜.overlap a b) :=
    (hG b).comp hψ fun z hz => ⟨mem_univ _, ((G 0).frame_isLocalIsometry a b).mapsTo hz.2⟩
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => ((G z.1).frame b).coframe (𝒜.transition a b z.2))
      (univ ×ˢ 𝒜.overlap a b) := by
    intro z hz
    obtain ⟨M, hM⟩ := ((G z.1).frame_isSmoothOn b).isInvertible _ (((G 0).frame_isLocalIsometry a b).mapsTo hz.2)
    have h3 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse ((G z.1).frame b (𝒜.transition a b z.2)) :=
      hM ▸ contDiffAt_map_inverse M
    exact h3.comp_contDiffWithinAt z (h1 z hz)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ (𝒜.transition a b) z.2) (univ ×ˢ 𝒜.overlap a b) :=
    ((hA.contDiffOn_transition a b).fderiv_of_isOpen (hA.isOpen_overlap a b) (by simp)).comp
      contDiff_snd.contDiffOn fun z hz => hz.2
  have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (G z.1).frame a z.2) (univ ×ˢ 𝒜.overlap a b) :=
    (hG a).mono (prod_mono subset_rfl (hA.overlap_subset a b))
  refine (h2.clm_comp (h3.clm_comp h4)).congr fun z hz => ?_
  rw [((G z.1).frame_isLocalIsometry a b).fderiv_comp_frame_eq z.2 hz.2]
  ext1 v
  exact (((G z.1).frame_isSmoothOn b).coframe_apply_frame (((G 0).frame_isLocalIsometry a b).mapsTo hz.2) _).symm

theorem contDiffOn_timeDerivTransitionRotation (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (a b : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (timeDerivTransitionRotation G a b) (univ ×ˢ 𝒜.overlap a b) :=
  ((contDiffOn_transitionRotationFamily hA hG a b).fderiv_of_isOpen (isOpen_univ.prod (hA.isOpen_overlap a b))
    (by simp)).clm_apply contDiffOn_const

theorem hasDerivAt_transitionRotationFamily (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (t : ℝ) : HasDerivAt (fun t => transitionRotationFamily G a b (t, x)) (timeDerivTransitionRotation G a b (t, x)) t := by
  have hdt : DifferentiableAt ℝ (transitionRotationFamily G a b) (t, x) :=
    ((contDiffOn_transitionRotationFamily hA hG a b).differentiableOn (by simp)).differentiableAt
      ((isOpen_univ.prod (hA.isOpen_overlap a b)).mem_nhds ⟨mem_univ _, hx⟩)
  exact hdt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem star_mul_self_transitionRotationFamily {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (t : ℝ) :
    star (transitionRotationFamily G a b (t, x)) * transitionRotationFamily G a b (t, x) = 1 :=
  (norm_apply_eq_iff_star_mul_self_eq_one _).1 (((G t).frame_isLocalIsometry a b).norm_frameChange_apply x hx)

theorem mem_overlap_or_partition_eq_zero (hχ : 𝒜.IsPartitionOfUnity χ) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (k : Fin 𝒜.numCharts) :
    x ∈ 𝒜.overlap a k ∨ χ k ((𝒜.chart a).symm x) = 0 := by
  by_cases h : (𝒜.chart a).symm x ∈ (𝒜.chart k).source
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr (image_eq_zero_of_notMem_tsupport fun h' => h (hχ.tsupport_subset k h'))

theorem contDiffOn_gaugeCorrection (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (hχ : 𝒜.IsPartitionOfUnity χ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (gaugeCorrection G χ a) (univ ×ˢ 𝒜.chartTarget a) := by
  refine ContDiffOn.neg (ContDiffOn.sum fun k _ => ?_)
  intro z hz
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => χ k ((𝒜.chart a).symm z.2)) (univ ×ˢ 𝒜.chartTarget a) :=
    (hA.isSmooth_localize (hχ.contMDiff k) a).comp contDiff_snd.contDiffOn fun z hz => hz.2
  by_cases h : (𝒜.chart a).symm z.2 ∈ (𝒜.chart k).source
  · have hn : (univ ×ˢ 𝒜.overlap a k : Set (ℝ × RealFourSpace)) ∈ 𝓝 z :=
      (isOpen_univ.prod (hA.isOpen_overlap a k)).mem_nhds ⟨mem_univ _, hz.2, h⟩
    have h1 : ContDiffAt ℝ ∞ (fun z => star (transitionRotationFamily G a k z)) z :=
      (starL' ℝ (A := RealFourSpaceEnd)).contDiff.contDiffAt.comp z ((contDiffOn_transitionRotationFamily hA hG a k).contDiffAt hn)
    exact (hc z hz).smul (h1.mul ((contDiffOn_timeDerivTransitionRotation hA hG a k).contDiffAt hn)).contDiffWithinAt
  · have ho : IsOpen (𝒜.chartTargetOver (tsupport (χ k))ᶜ a) :=
      hA.isOpen_chartImage _ (isClosed_tsupport _).isOpen_compl a
    have hn : (univ ×ˢ 𝒜.chartTargetOver (tsupport (χ k))ᶜ a : Set (ℝ × RealFourSpace)) ∈ 𝓝 z :=
      (isOpen_univ.prod ho).mem_nhds ⟨mem_univ _, hz.2, fun h' => h (hχ.tsupport_subset k h')⟩
    refine (ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : RealFourSpaceEnd))) ?_).contDiffWithinAt
    filter_upwards [hn] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy.2.2, zero_smul]

theorem continuous_gaugeCorrection_time (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (hχ : 𝒜.IsPartitionOfUnity χ) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : Continuous fun t => gaugeCorrection G χ a (t, x) :=
  (contDiffOn_gaugeCorrection hA hG hχ a).continuousOn.comp_continuous (by fun_prop) fun _ => ⟨mem_univ _, hx⟩

theorem star_gaugeCorrection_eq_neg (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (hχ : 𝒜.IsPartitionOfUnity χ) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (t : ℝ) : star (gaugeCorrection G χ a (t, x)) = -gaugeCorrection G χ a (t, x) := by
  unfold gaugeCorrection
  rw [star_neg, star_sum, neg_inj, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases mem_overlap_or_partition_eq_zero hχ hx k with h | h
  · rw [star_smul, star_trivial, star_star_mul_deriv_eq_neg (star_mul_self_transitionRotationFamily h) (hasDerivAt_transitionRotationFamily hA hG h t), smul_neg]
  · simp [h]

theorem gaugeCorrection_commute_complexStructure (hL : OrthogonalComplexStructureFacts) (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (hχ : 𝒜.IsPartitionOfUnity χ) {Ω : Set X}
    (hN : ∀ s, (G s).HasOrientedNormalizingTransitionsOn Ω) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hΩ : (𝒜.chart a).symm x ∈ Ω)
    (t : ℝ) : gaugeCorrection G χ a (t, x) * complexStructureOperator = complexStructureOperator * gaugeCorrection G χ a (t, x) := by
  unfold gaugeCorrection
  rw [neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases mem_overlap_or_partition_eq_zero hχ hx k with h | h
  · have hc : Continuous fun t => transitionRotationFamily G a k (t, x) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_transitionRotationFamily hA hG h t).continuousAt
    obtain ⟨ε, h1, h2⟩ := exists_sign_commute_of_continuous (O := fun t => transitionRotationFamily G a k (t, x)) hL hc fun t =>
      ⟨(hN t a k x h).1, (hN t a k x h).2.1, fun _ => (hN t a k x h).2.2 hΩ⟩
    rw [smul_mul_assoc, mul_smul_comm, star_mul_deriv_commute_of_commute_sign (O := fun t => transitionRotationFamily G a k (t, x)) h1 (star_mul_self_transitionRotationFamily h t) h2 (hasDerivAt_transitionRotationFamily hA hG h t)]
  · simp [h]

theorem gaugeCorrection_cocycle (hA : 𝒜.IsAdmissible) (hG : OrthonormalFrameMetric.IsSmoothPath G) (hχ : 𝒜.IsPartitionOfUnity χ) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) (t : ℝ) : transitionRotationFamily G a b (t, x) * gaugeCorrection G χ a (t, x) + timeDerivTransitionRotation G a b (t, x) =
      gaugeCorrection G χ b (t, 𝒜.transition a b x) * transitionRotationFamily G a b (t, x) := by
  have hp : (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2
  unfold gaugeCorrection
  simp only [hp]
  have h1 : timeDerivTransitionRotation G a b (t, x) = ∑ k, χ k ((𝒜.chart a).symm x) • timeDerivTransitionRotation G a b (t, x) := by
    rw [← Finset.sum_smul, hχ.sum_eq_one, one_smul]
  rw [h1, mul_neg, neg_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases mem_overlap_or_partition_eq_zero hχ hx.1 k with h | h
  · have hy := hA.transition_mem_overlap_of_mem_inter a b k x ⟨hx, h⟩
    rw [mul_smul_comm, smul_mul_assoc, conj_star_mul_deriv_of_mul_eq (Q := fun t => transitionRotationFamily G b k (t, 𝒜.transition a b x))
      (P := fun t => transitionRotationFamily G a b (t, x)) (T := fun t => transitionRotationFamily G a k (t, x))
      (fun t => CocycleBundleSections.transitionRotation_mul_transitionRotation hA (G t) a b k x ⟨hx, h⟩) (hasDerivAt_transitionRotationFamily hA hG hx t)
      (hasDerivAt_transitionRotationFamily hA hG hy t) (hasDerivAt_transitionRotationFamily hA hG h t) (star_mul_self_transitionRotationFamily hx t) (star_mul_self_transitionRotationFamily hy t), smul_add]
    abel
  · simp [h]

end GaugeCorrectionCocycle

open GaugeCorrectionCocycle LinearODEFundamentalSolution in
theorem existsPathWithFixedTransitions_holds [Fact OrthogonalComplexStructureFacts] : ExistsPathWithFixedTransitions := by
  intro X _ _ _ _ _ 𝒜 G Ω hG hN
  have hL : OrthogonalComplexStructureFacts := Fact.out
  have hA : 𝒜.IsAdmissible := atlasPropertiesHold_proof 𝒜
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  have hsm := contDiffOn_gaugeCorrection hA hG hχ
  set h : Fin 𝒜.numCharts → ℝ × RealFourSpace → RealFourSpaceEnd := fun a => fundamentalSolutionValue (gaugeCorrection G χ a) with hh
  have hs : ∀ a, ContDiffOn ℝ ∞ (h a) (univ ×ˢ 𝒜.chartTarget a) := fun a => contDiffOn_fundamentalSolutionValue (hA.isOpen_chartTarget a) (hsm a)
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, h a (0, x) = 1 := fun a x hx => fundamentalSolutionValue_zero (hsm a) hx
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ t, HasDerivAt (fun t => h a (t, x))
      (gaugeCorrection G χ a (t, x) * h a (t, x)) t := fun a x hx t => hasDerivAt_fundamentalSolutionValue (hA.isOpen_chartTarget a) (hsm a) hx t
  have hlin : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ t, IsOrientedOrthogonalNormalizingIf (h a (t, x)) ((𝒜.chart a).symm x ∈ Ω) := by
    intro a x hx t
    have ho := star_mul_self_eq_one_of_skew_ode (star_gaugeCorrection_eq_neg hA hG hχ hx) (h0 a x hx) (hd a x hx)
    refine ⟨(norm_apply_eq_iff_star_mul_self_eq_one _).2 (ho t), det_pos_of_continuous_orthogonal (h := fun t => h a (t, x))
      (continuous_iff_continuousAt.2 fun t => (hd a x hx t).continuousAt) (h0 a x hx) ho t,
      fun hΩ => Or.inl fun v => ?_⟩
    exact congrArg (fun T : RealFourSpaceEnd => T v) (solution_commute_of_coeff_commute (continuous_gaugeCorrection_time hA hG hχ hx)
      (gaugeCorrection_commute_complexStructure hL hA hG hχ hN hx hΩ) (h0 a x hx) (hd a x hx) t)
  have hint : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ t,
      (G t).transitionRotation a b x * h a (t, x) = h b (t, 𝒜.transition a b x) * (G 0).transitionRotation a b x := by
    intro a b x hx t
    have hy := ((G 0).frame_isLocalIsometry a b).mapsTo hx
    exact mul_solution_eq_of_intertwining (continuous_gaugeCorrection_time hA hG hχ hy) (hasDerivAt_transitionRotationFamily hA hG hx) (hd a x hx.1) (hd b _ hy)
      (h0 a x hx.1) (h0 b _ hy) (gaugeCorrection_cocycle hA hG hχ hx) t
  have hfr : ∀ s a, Frame.IsSmoothOn (fun x => (G s).frame a x ∘L h a (s, x)) (𝒜.chartTarget a) := fun s a =>
    ⟨hA.isOpen_chartTarget a, ((G s).frame_isSmoothOn a).contDiffOn.clm_comp ((hs a).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ _, hx⟩),
      fun x hx => (((G s).frame_isSmoothOn a).isInvertible x hx).comp (hL.isOrientedOrthogonalNormalizingIf_inverse (hlin a x hx s)).1⟩
  refine ⟨fun s => ⟨fun a x => (G s).frame a x ∘L h a (s, x), (G 0).transitionRotation, hfr s, fun a b =>
    ⟨(hfr s a).mono (hA.isOpen_overlap a b) (hA.overlap_subset a b), hfr s b, hA.contDiffOn_transition a b,
      ((G 0).frame_isLocalIsometry a b).mapsTo, ((G 0).frame_isLocalIsometry a b).norm_frameChange_apply, fun x hx => ?_⟩⟩,
    fun a => (hG a).clm_comp (hs a), fun _ => rfl, fun s _ a x hx => ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, ((G s).frame_isLocalIsometry a b).fderiv_comp_frame_eq x hx, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc]
    exact congrArg (fun T : RealFourSpaceEnd => (G s).frame b (𝒜.transition a b x) ∘L T) (hint a b x hx s)
  · obtain ⟨hi, hl⟩ := hL.isOrientedOrthogonalNormalizingIf_inverse (hlin a x hx s)
    convert hl using 1
    ext1 v
    have h1 := (hfr s a).coframe_apply_frame hx ((h a (s, x)).inverse v)
    simp only [ContinuousLinearMap.comp_apply, hi.self_apply_inverse] at h1
    exact h1

instance instFactExistsPathWithFixedTransitions [Fact OrthogonalComplexStructureFacts] : Fact ExistsPathWithFixedTransitions := ⟨existsPathWithFixedTransitions_holds⟩

end MonopoleEquations
