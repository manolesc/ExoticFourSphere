import MonopoleEquations.PhaseTransitionEnergy.CurvatureNormLeftRightMultiplication
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

theorem continuousOn_re_sq_add_imI_sq {V : Set RealFourSpace} {P : RealFourSpace → ℍ} (hP : ContinuousOn P V) :
    ContinuousOn (fun y => (P y).re ^ 2 + (P y).imI ^ 2) V :=
  ((Quaternion.continuous_re.comp_continuousOn hP).pow 2).add
    ((Quaternion.continuous_imI.comp_continuousOn hP).pow 2)

theorem norm_curvatures_eq_of_isLocalIsometry_of_det_pos [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact ConnectionTransitionCovariance] [Fact SpinCoverLiftProperties] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover]
    {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {f f' : RealFourSpace → ℝ} {y0 : RealFourSpace}
    (hI : e.IsLocalIsometry U e' U' ψ O) (hy0 : y0 ∈ U) (hf' : ContDiffOn ℝ ∞ f' U')
    (hf : ∀ y ∈ U, f y = f' (ψ y)) (hJ : ∀ᶠ y in 𝓝 y0, 0 < (O y).det ∧ NormalizesComplexStructure (O y)) (c : ℝ) :
    ‖e.connectionFormJKPart y0‖ = ‖e'.connectionFormJKPart (ψ y0)‖ ∧ ‖e.twistSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ ∧
      ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ := by
  obtain ⟨t, ht, htO, hy0t⟩ := _root_.eventually_nhds_iff.1 hJ
  obtain ⟨N, p, q, hNpq, hsect⟩ := (Fact.out : SpinCoverLiftProperties).exists_local_sections
  obtain ⟨j, hj⟩ := (hsect (O y0) (hI.norm_frameChange_apply y0 hy0) (ht y0 hy0t).1).1
  have hU : IsOpen U := hI.source_smoothOn.isOpen
  have hOs : ContDiffOn ℝ ∞ O U := (Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI
  have hopen : IsOpen (U ∩ t ∩ O ⁻¹' N j) :=
    (hOs.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hU.inter htO) (hNpq j).1
  have hy1 : y0 ∈ U ∩ t ∩ O ⁻¹' N j := ⟨⟨hy0, hy0t⟩, hj⟩
  have hmaps : MapsTo O (U ∩ t ∩ O ⁻¹' N j) (N j) := fun y hy => hy.2
  have hOs1 : ContDiffOn ℝ ∞ O (U ∩ t ∩ O ⁻¹' N j) := hOs.mono fun y hy => hy.1.1
  have hP : ContDiffOn ℝ ∞ (fun y => star (p j (O y))) (U ∩ t ∩ O ⁻¹' N j) :=
    contDiffOn_star ((hNpq j).2.1.comp hOs1 hmaps)
  have hQ : ContDiffOn ℝ ∞ (fun y => star (q j (O y))) (U ∩ t ∩ O ⁻¹' N j) :=
    contDiffOn_star ((hNpq j).2.2.comp hOs1 hmaps)
  have hpq : ∀ y ∈ U ∩ t ∩ O ⁻¹' N j, ‖p j (O y)‖ = 1 ∧ ‖q j (O y)‖ = 1 ∧
      leftRightMulCLM (p j (O y)) (q j (O y)) = O y :=
    fun y hy => (hsect (O y) (hI.norm_frameChange_apply y hy.1.1) (ht y hy.1.2).1).2 j hy.2
  have hPn : ∀ y ∈ U ∩ t ∩ O ⁻¹' N j, ‖star (p j (O y))‖ = 1 := fun y hy => by
    rw [norm_star]; exact (hpq y hy).1
  have hQn : ∀ y ∈ U ∩ t ∩ O ⁻¹' N j, ‖star (q j (O y))‖ = 1 := fun y hy => by
    rw [norm_star]; exact (hpq y hy).2.1
  have hOeq : ∀ y ∈ U ∩ t ∩ O ⁻¹' N j, O y = leftRightMulCLM (star (star (p j (O y)))) (star (star (q j (O y)))) :=
    fun y hy => by rw [star_star, star_star, (hpq y hy).2.2]
  have hNI : ∀ y ∈ U ∩ t ∩ O ⁻¹' N j, MemSpanOneI (star (p j (O y))) ∨ MemSpanJK (star (p j (O y))) := by
    intro y hy
    refine memSpanOneI_or_memSpanJK_of_normalizesComplexStructure (hQn y hy) ?_
    rw [← hOeq y hy]; exact (ht y hy.1.2).2
  have hcont := continuousOn_re_sq_add_imI_sq hP.continuousOn
  have fin : ∀ V : Set RealFourSpace, IsOpen V → y0 ∈ V → V ⊆ U ∩ t ∩ O ⁻¹' N j → ∀ ε : ℝ,
      ((ε = 1 ∧ ∀ y ∈ V, MemSpanOneI (star (p j (O y)))) ∨ (ε = -1 ∧ ∀ y ∈ V, MemSpanJK (star (p j (O y))))) →
      ‖e.connectionFormJKPart y0‖ = ‖e'.connectionFormJKPart (ψ y0)‖ ∧ ‖e.twistSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ ∧
        ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient c f) y0‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient c f') (ψ y0)‖ := by
    intro V hV hyV hVs ε hsg
    have hI' := isLocalIsometry_of_subset_of_eqOn hI hV (fun y hy => (hVs hy).1.1) (fun y hy => hOeq y (hVs hy))
    exact norm_curvatures_eq_of_isLocalIsometry_leftRightMul (ε := ε) hI' (hP.mono hVs) (hQ.mono hVs) (fun y hy => hPn y (hVs hy))
      (fun y hy => hQn y (hVs hy)) hsg hf' (fun y hy => hf y (hVs hy).1.1) hyV c
  rcases hNI y0 hy1 with hA | hB
  · have hVo := hcont.isOpen_inter_preimage hopen (isOpen_Ioi (a := (1 / 2 : ℝ)))
    refine fin _ hVo ⟨hy1, ?_⟩ inter_subset_left 1 (Or.inl ⟨rfl, fun y hy => ?_⟩)
    · have := sum_sq_components_eq_one_of_norm_eq_one (hPn y0 hy1); rw [hA.1, hA.2] at this
      show (1 / 2 : ℝ) < (star (p j (O y0))).re ^ 2 + (star (p j (O y0))).imI ^ 2
      nlinarith
    · rcases hNI y hy.1 with h | h
      · exact h
      · exfalso; have := hy.2; simp only [mem_preimage, mem_Ioi, h.1, h.2] at this; norm_num at this
  · have hVo := hcont.isOpen_inter_preimage hopen (isOpen_Iio (a := (1 / 2 : ℝ)))
    refine fin _ hVo ⟨hy1, ?_⟩ inter_subset_left (-1) (Or.inr ⟨rfl, fun y hy => ?_⟩)
    · show (star (p j (O y0))).re ^ 2 + (star (p j (O y0))).imI ^ 2 < 1 / 2
      rw [hB.1, hB.2]; norm_num
    · rcases hNI y hy.1 with h | h
      · exfalso; have h2 := hy.2; have := sum_sq_components_eq_one_of_norm_eq_one (hPn y hy.1); rw [h.1, h.2] at this
        simp only [mem_preimage, mem_Iio] at h2; nlinarith
      · exact h

end QuaternionTransitionSign
end MonopoleEquations
