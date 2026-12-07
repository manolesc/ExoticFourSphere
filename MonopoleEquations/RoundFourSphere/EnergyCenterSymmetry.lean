import MonopoleEquations.RoundFourSphere.SelfDualTensorNormBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ClutchingConjugateDecay
variable {r s : ℕ}

def energyCenter (v : TwoChartConnection r s) : RealFourSpace := v.energy⁻¹ • ∫ y, v.energyDensity y • y

theorem leftRightMulCLM_smul_one (l : ℝ) (h : ℍ) : leftRightMulCLM (l • h) 1 = l • leftRightMulCLM h 1 := by
  ext1 y
  apply_fun toQuaternion using (fun a b h => by rw [← QuaternionInversion.ofQuaternion_toQuaternion a, h, QuaternionInversion.ofQuaternion_toQuaternion])
  simp [QuaternionInversion.toQuaternion_leftRightMulCLM, QuaternionInversion.toQuaternion_smul]

theorem continuous_nonneg_integrable_energyDensity [Fact EnergyDensityProperties] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) : Continuous v.energyDensity ∧ (∀ y, 0 ≤ v.energyDensity y) ∧
    Integrable v.energyDensity ∧ Integrable (fun y => v.energyDensity y • y) ∧ Integrable (fun y => v.energyDensity y * ‖y‖ ^ 2) := by
  obtain ⟨-, hsm, hnn, -, -, -, hi0, hi1, hi2, -⟩ :=
    (Fact.out : EnergyDensityProperties) r s ZeroRepresentationSpace (zeroRepresentation r s) (fun _ => 0) zeroRepresentation_isQuaternionicUnitary v hv
  exact ⟨hsm.continuous, hnn, hi0, hi1, hi2⟩

theorem energyDensity_eq_pow_four_mul_of_symmetry [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) {c : RealFourSpace} {q : ℍ}
    {k : RealFourSpace → GaugeAmbientAlgebra r s} (hk : IsSmoothUnitaryOn k univ) (hA : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c q))
    (y : RealFourSpace) : v.energyDensity y = ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y) := by
  have h4 := ((Fact.out : SimilarityPullbackLaws) r s v.potential c q).2.2.2.1 univ isOpen_univ hv.contDiff_potential.contDiffOn
  have hsm : ContDiffOn ℝ ∞ (pullbackSimilarity v.potential c q) univ := by simpa using h4.1
  have e1 : v.energyDensity y = ‖antiSelfDualFieldStrength Frame.flat (gaugeTransform Frame.flat k (pullbackSimilarity v.potential c q)) y‖ ^ 2 := by
    rw [← hA]; rfl
  rw [e1, antiSelfDualFieldStrength_gaugeTransform isOpen_univ hsm hk (mem_univ y), norm_selfDualTensorMap_adjointAction (hk.mem_unitary y (mem_univ y)),
    (h4.2.1 y (mem_univ _)).1, norm_smul, norm_pow, norm_norm]
  show _ = _ * ‖antiSelfDualFieldStrength Frame.flat v.potential (quaternionAffineMap c q y)‖ ^ 2
  ring

theorem integral_energyDensity_smul_eq_of_invariant [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) {c : RealFourSpace} {q : ℍ} (hq : q ≠ 0)
    (hrel : ∀ y, v.energyDensity y = ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y)) (hi0 : Integrable v.energyDensity)
    (hi1 : Integrable fun y => v.energyDensity y • y) :
    v.energy • c + leftRightMulCLM q 1 (∫ y, v.energyDensity y • y) = ∫ y, v.energyDensity y • y := by
  have cv := (((Fact.out : SimilarityPullbackLaws) r s v.potential c q).2.2.2.2 RealFourSpace (fun z => v.energyDensity z • z) hq).2
  calc v.energy • c + leftRightMulCLM q 1 (∫ y, v.energyDensity y • y)
      = ∫ y, (v.energyDensity y • c + leftRightMulCLM q 1 (v.energyDensity y • y)) := by
        rw [integral_add (hi0.smul_const c) ((leftRightMulCLM q 1).integrable_comp hi1), integral_smul_const,
          ContinuousLinearMap.integral_comp_comm _ hi1]; rfl
    _ = ∫ y, v.energyDensity y • quaternionAffineMap c q y := by
        congr 1; ext y; simp [quaternionAffineMap, smul_add, map_smul]
    _ = ‖q‖ ^ 4 • ∫ y, v.energyDensity (quaternionAffineMap c q y) • quaternionAffineMap c q y := by
        rw [← integral_smul]; congr 1; ext y; rw [hrel y, mul_smul]
    _ = ∫ y, v.energyDensity y • y := cv

theorem integral_energyDensity_mul_sq_dist_eq_of_invariant [Fact SimilarityPullbackLaws] (v : TwoChartConnection r s) {c c0 : RealFourSpace} {q : ℍ} (hq : q ≠ 0)
    (hrel : ∀ y, v.energyDensity y = ‖q‖ ^ 4 * v.energyDensity (quaternionAffineMap c q y)) (hfix : quaternionAffineMap c q c0 = c0) :
    (∫ y, v.energyDensity y * ‖y - c0‖ ^ 2) = ‖q‖ ^ 2 * ∫ y, v.energyDensity y * ‖y - c0‖ ^ 2 := by
  have cv := (((Fact.out : SimilarityPullbackLaws) r s v.potential c q).2.2.2.2 ℝ (fun z => v.energyDensity z * ‖z - c0‖ ^ 2) hq).2
  have hd : ∀ y, ‖quaternionAffineMap c q y - c0‖ = ‖q‖ * ‖y - c0‖ := fun y => by
    conv_lhs => rw [← hfix]
    rw [show quaternionAffineMap c q y - quaternionAffineMap c q c0 = leftRightMulCLM q 1 (y - c0) by simp [quaternionAffineMap, map_sub]]
    rw [norm_leftRightMulCLM_apply]; simp
  calc (∫ y, v.energyDensity y * ‖y - c0‖ ^ 2)
      = ‖q‖ ^ 4 • ∫ y, v.energyDensity (quaternionAffineMap c q y) * ‖quaternionAffineMap c q y - c0‖ ^ 2 := cv.symm
    _ = ‖q‖ ^ 2 * ∫ y, v.energyDensity y * ‖y - c0‖ ^ 2 := by
        rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
        congr 1; ext y; rw [hrel y, hd y]; ring

theorem integral_energyDensity_mul_sq_dist_pos [Fact EnergyDensityProperties] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual) (hm : 0 < v.energy) (c0 : RealFourSpace) :
    0 < ∫ y, v.energyDensity y * ‖y - c0‖ ^ 2 := by
  obtain ⟨hcon, hnn, hi0, hi1, hi2⟩ := continuous_nonneg_integrable_energyDensity v hv
  have hint : Integrable fun y => v.energyDensity y * ‖y - c0‖ ^ 2 := by
    have := (hi2.sub (((innerSL ℝ c0).integrable_comp hi1).const_mul 2)).add (hi0.const_mul (‖c0‖ ^ 2))
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, innerSL_apply_apply, real_inner_smul_right]
    rw [norm_sub_sq_real, real_inner_comm c0 y]; ring
  by_contra hle
  push Not at hle
  have h0 : (∫ y, v.energyDensity y * ‖y - c0‖ ^ 2) = 0 :=
    le_antisymm hle (integral_nonneg fun y => mul_nonneg (hnn y) (sq_nonneg _))
  rw [integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hnn y) (sq_nonneg _)) hint] at h0
  have hcont : Continuous fun y => v.energyDensity y * ‖y - c0‖ ^ 2 :=
    hcon.mul ((continuous_id.sub continuous_const).norm.pow 2)
  have hall := (hcont.ae_eq_iff_eq volume continuous_const).1 h0
  have hen : v.energyDensity = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton c0) hcon continuous_const fun y hy => ?_
    have : v.energyDensity y * ‖y - c0‖ ^ 2 = 0 := congrFun hall y
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h))) hy
  have : v.energy = 0 := by simp [TwoChartConnection.energy, hen]
  linarith

theorem scale_eq_one_and_fixes_energyCenter_of_symmetry [Fact EnergyDensityProperties] [Fact SimilarityPullbackLaws] [Fact CurvatureGaugeCovariant] (v : TwoChartConnection r s) (hv : v.IsSmoothAntiSelfDual)
    (hm : 0 < v.energy) {c : RealFourSpace} {l : ℝ} {h : ℍ} {k : RealFourSpace → GaugeAmbientAlgebra r s} (hl : 0 < l) (hh : ‖h‖ = 1)
    (hk : IsSmoothUnitaryOn k univ) (hA : ∀ y, v.potential y = gaugeTransform Frame.flat k
      (pullbackPotential v.potential (fun y => c + l • leftRightMulCLM h 1 y) fun _ => l • leftRightMulCLM h 1) y) :
    l = 1 ∧ c = energyCenter v - leftRightMulCLM h 1 (energyCenter v) := by
  obtain ⟨-, -, hi0, hi1, -⟩ := continuous_nonneg_integrable_energyDensity v hv
  have hq : ‖l • h‖ = l := by simp [norm_smul, hh, abs_of_pos hl]
  have hq0 : l • h ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hq; linarith
  have hA' : v.potential = gaugeTransform Frame.flat k (pullbackSimilarity v.potential c (l • h)) := by
    funext y; rw [hA y]; unfold pullbackSimilarity quaternionAffineMap; rw [leftRightMulCLM_smul_one]; rfl
  have hrel := energyDensity_eq_pow_four_mul_of_symmetry v hv hk hA'
  have h1 := integral_energyDensity_smul_eq_of_invariant v hq0 hrel hi0 hi1
  have hmz : v.energy ≠ 0 := hm.ne'
  have hfix : quaternionAffineMap c (l • h) (energyCenter v) = energyCenter v := by
    have hL : leftRightMulCLM (l • h) 1 (∫ y, v.energyDensity y • y) = (∫ y, v.energyDensity y • y) - v.energy • c := by
      exact eq_sub_of_add_eq' h1
    unfold quaternionAffineMap energyCenter
    rw [map_smul, hL, smul_sub, smul_smul, inv_mul_cancel₀ hmz, one_smul]
    abel
  have hV := integral_energyDensity_mul_sq_dist_eq_of_invariant v hq0 hrel hfix
  have hpos := integral_energyDensity_mul_sq_dist_pos v hv hm (energyCenter v)
  rw [hq] at hV
  have hl2 : l ^ 2 = 1 := by
    have := mul_right_cancel₀ hpos.ne' (hV.symm.trans (one_mul _).symm)
    exact this
  have hl1 : l = 1 := by nlinarith
  refine ⟨hl1, ?_⟩
  subst hl1
  rw [one_smul] at hfix
  unfold quaternionAffineMap at hfix
  exact eq_sub_of_add_eq hfix
end ClutchingConjugateDecay
end MonopoleEquations
