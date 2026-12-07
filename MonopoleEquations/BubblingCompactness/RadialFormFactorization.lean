import MonopoleEquations.BubblingCompactness.RadialCorrectionPotential
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeCorrection
variable {r s : ℕ}

theorem smul_mem_unit_ball_of_mem_uIcc {w : RealFourSpace} (hw : w ∈ ball (0:RealFourSpace) 1) {t : ℝ} (ht : t ∈ uIcc (0:ℝ) 1) :
    t • w ∈ ball (0:RealFourSpace) 1 := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (mem_ball_zero_iff.1 hw)

theorem eq_sum_leftRightMulMatrix_smul_of_radial [Fact TwoFormDecomposition] {A' b' : GaugePotential r s} (hA' : ContDiff ℝ ∞ A') (hb' : ContDiff ℝ ∞ b')
    (hrad : ∀ y, contract y (A' y) = 0) (hctr : ∀ z ∈ ball (0:RealFourSpace) 1, contract z (b' z) = 0)
    (hsd : ∀ z ∈ ball (0:RealFourSpace) 1, selfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' z) = 0)
    {w : RealFourSpace} (hw : w ∈ ball (0:RealFourSpace) 1) (m : Fin 4) :
    b' w m = ∑ n, leftRightMulMatrix (toQuaternion w) 1 m n • radialCorrectionPotential A' b' w n := by
  have hinM : ∀ z ∈ ball (0:RealFourSpace) 1,
      antisymmetricCovariantDeriv (adjointConnection A') b' z = antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' z)) := by
    intro z hz
    have := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (antisymmetricCovariantDeriv (adjointConnection A') b' z) (antisymmetricCovariantDeriv_swap _ _ _)).1
    rw [hsd z hz, map_zero, zero_add] at this
    exact this
  have hcd : ContDiff ℝ ∞ fun z => b' z m := contDiff_potential_apply hb' m
  let f' : ℝ → InfinitesimalGaugeAlgebra r s := fun t => ∑ a, leftRightMulMatrix (toQuaternion w) 1 m a.succ • radialCorrectionIntegrand A' b' w a t
  have hgc : ∀ a, Continuous fun t => radialCorrectionIntegrand A' b' w a t := fun a =>
    (contDiff_radialCorrectionIntegrand hA' hb' a).continuous.comp (continuous_id.prodMk continuous_const)
  have hf'c : Continuous f' := continuous_finset_sum _ fun a _ =>
    (show Continuous fun t => leftRightMulMatrix (toQuaternion w) 1 m a.succ • radialCorrectionIntegrand A' b' w a t from (hgc a).fun_const_smul _)
  have hderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t • b' (t • w) m) (f' t) t := by
    intro t ht
    have hc' : HasDerivAt (fun t : ℝ => b' (t • w) m)
        (fderiv ℝ (fun z => b' z m) (t • w) ((1:ℝ) • w)) t := by
      have := ((hcd.differentiable (by simp)) (t • w)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const w)
      exact this
    have hD : HasDerivAt (fun t : ℝ => t • b' (t • w) m)
        (t • fderiv ℝ (fun z => b' z m) (t • w) ((1:ℝ) • w) + (1:ℝ) • b' (t • w) m) t :=
      (hasDerivAt_id t).smul hc'
    convert hD using 1
    have hr := sum_smul_antisymmetricCovariantDeriv_eq_of_radial hb' hrad hctr (smul_mem_unit_ball_of_mem_uIcc hw ht) m
    set β := antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' (t • w)) with hβ
    have hB : antisymmetricCovariantDeriv (adjointConnection A') b' (t • w) = antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) β := hinM _ (smul_mem_unit_ball_of_mem_uIcc hw ht)
    have k1 : ∑ i, (t • w) i • antisymmetricCovariantDeriv (adjointConnection A') b' (t • w) i m =
        t • ∑ a, (leftRightMulMatrix (toQuaternion w) 1 m a.succ / 2) • β a := by
      rw [hB, ← sum_smul_antiSelfDualInclusion_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [smul_smul]
    have k2 : f' t = t • ∑ a, (leftRightMulMatrix (toQuaternion w) 1 m a.succ / 2) • β a := by
      simp only [f', radialCorrectionIntegrand, ← hβ, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1; ring
    rw [k2, ← k1, hr, one_smul, one_smul, map_smul, add_comm]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf'c.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, sub_zero] at hint
  have hR : ∑ n, leftRightMulMatrix (toQuaternion w) 1 m n • radialCorrectionPotential A' b' w n = ∫ t in (0:ℝ)..1, f' t := by
    rw [Fin.sum_univ_succ]
    simp only [radialCorrectionPotential, PiLp.toLp_apply, Fin.cases_zero, Fin.cases_succ, smul_zero, zero_add, f']
    rw [intervalIntegral.integral_finset_sum]
    · simp only [intervalIntegral.integral_smul]
    · intro a _
      exact (show Continuous fun t => leftRightMulMatrix (toQuaternion w) 1 m a.succ • radialCorrectionIntegrand A' b' w a t from
        (hgc a).fun_const_smul _).intervalIntegrable 0 1
  rw [hR, hint]

theorem radialFormFactorization_of_radialGauge [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] : RadialFormFactorization := by
  intro r s A b hA hb hyp
  obtain ⟨hU, hrad, -, -⟩ := (Fact.out : RadialGaugeExistsUnique) r s A hA
  have hhs : ContDiff ℝ ∞ (fun w => segmentParallelTransport A w 0) := contDiffOn_univ.1 hU.contDiffOn
  have hun : ∀ y, segmentParallelTransport A y 0 ∈ unitary (GaugeAmbientAlgebra r s) := fun y => hU.mem_unitary y trivial
  set h : RealFourSpace → GaugeAmbientAlgebra r s := fun w => segmentParallelTransport A w 0 with hh_def
  set A' := gaugeTransform Frame.flat h A with hA'_def
  have hA' : ContDiff ℝ ∞ A' := contDiff_gaugeTransform_flat hA hU
  let b' : GaugePotential r s := fun y => WithLp.toLp 2 fun m => InfinitesimalGaugeAlgebra.adjointAction (h y) (b y m)
  have hb' : ContDiff ℝ ∞ b' := by
    rw [contDiff_piLp]; intro m; exact contDiff_adjointAction hhs (contDiff_potential_apply hb m)
  have hctr : ∀ z ∈ ball (0:RealFourSpace) 1, contract z (b' z) = 0 := by
    intro z hz
    have : contract z (b' z) = InfinitesimalGaugeAlgebra.adjointAction (h z) (contract z (b z)) := by rw [map_contract]; rfl
    rw [this, (hyp z hz).1, map_zero]
  have hsd : ∀ z ∈ ball (0:RealFourSpace) 1, selfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' z) = 0 := by
    intro z hz
    have h0 : selfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A) b z) = 0 := by
      rw [← antisymmetrize_covariantDeriv_flat _ ((hb.differentiable (by simp)) z),
        ← ((Fact.out : CodiffSelfDualIdentities).firstOrderOperator_eq_divergence_antisymmetrize Frame.flat (adjointConnection A) b z).2.1]
      exact (hyp z hz).2
    have hF : ∀ i j, antisymmetricCovariantDeriv (adjointConnection A') b' z i j = InfinitesimalGaugeAlgebra.adjointAction (h z) (antisymmetricCovariantDeriv (adjointConnection A) b z i j) := by
      intro i j
      rw [antisymmetricCovariantDeriv_apply, antisymmetricCovariantDeriv_apply, map_sub]
      change covariantDerivAlong _ _ i (fun y => InfinitesimalGaugeAlgebra.adjointAction (h y) (b y j)) z - covariantDerivAlong _ _ j (fun y => InfinitesimalGaugeAlgebra.adjointAction (h y) (b y i)) z = _
      rw [covariantDerivAlong_adjointAction_gaugeTransform hA hU (contDiff_potential_apply hb j) i z, covariantDerivAlong_adjointAction_gaugeTransform hA hU (contDiff_potential_apply hb i) j z]
    refine PiLp.ext fun a => ?_
    rw [selfDualPart_map (InfinitesimalGaugeAlgebra.adjointAction (h z)) (antisymmetricCovariantDeriv (adjointConnection A) b z) (antisymmetricCovariantDeriv (adjointConnection A') b' z) hF a, h0]
    simp
  refine ⟨fun y => WithLp.toLp 2 fun n => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (radialCorrectionPotential A' b' y n), ?_, ?_⟩
  · have hG : ContDiff ℝ ∞
        (fun y => WithLp.toLp 2 fun n => InfinitesimalGaugeAlgebra.adjointAction (star (h y)) (radialCorrectionPotential A' b' y n) : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) := by
      rw [contDiff_piLp]; intro n
      exact contDiff_adjointAction (starCLM.contDiff.comp hhs) (contDiff_potential_apply (contDiff_radialCorrectionPotential hA' hb') n)
    exact hG.contDiffOn
  · intro w hw m
    have e := eq_sum_leftRightMulMatrix_smul_of_radial hA' hb' hrad hctr hsd hw m
    have hbm : b w m = InfinitesimalGaugeAlgebra.adjointAction (star (h w)) (b' w m) := (adjointAction_star_adjointAction (hun w) _).symm
    rw [hbm, e, map_sum]
    simp [map_smul]

end RadialGaugeCorrection

theorem radialFormFactorization_holds [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] : RadialFormFactorization :=
  RadialGaugeCorrection.radialFormFactorization_of_radialGauge

instance instFactRadialDivergence
    [Fact CurvatureGaugeCovariant] [Fact RadialGaugeExistsUnique] [Fact TwoFormDecomposition] [Fact CodiffSelfDualIdentities] : Fact RadialFormFactorization :=
  ⟨radialFormFactorization_holds⟩

end MonopoleEquations
