import MonopoleEquations.ThinTubeGluing.StructureCoefficientBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace LocalJetEnergyBound

theorem contDiffOn_selfDualConnectionForm {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => e.selfDualConnectionForm x i) U :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((he.contDiffOn_connectionCoeff i j k).div_const _).smul contDiffOn_const

theorem contDiffOn_potential_apply {U : Set RealFourSpace} {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => A y i) U :=
  (contDiffOn_piLp 2).1 hA i

theorem contDiffOn_positiveSpinorConnection {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential 2 2}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) U :=
  contDiffOn_pi.2 fun i => (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn (contDiffOn_selfDualConnectionForm he i)).add
    (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i))

theorem contDiffOn_gaugeConnection {U : Set RealFourSpace} {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.gaugeConnection A) U :=
  contDiffOn_pi.2 fun i => bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential 2 2}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  have hcA : ∀ q, ContDiffOn ℝ ∞ (fun y => A y q) U := fun q => contDiffOn_potential_apply hA q
  unfold fieldStrength
  exact contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
    (((he.contDiffOn_directionalDeriv (hcA j) i).sub (he.contDiffOn_directionalDeriv (hcA i) j)).add
      ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hcA i)).clm_apply (hcA j))).sub
      (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (hcA k))

theorem continuous_distSeedOrbit : Continuous distSeedOrbit := continuous_infDist_pt _

theorem continuousOn_energyIntegrand {D : LocalConfiguration 2 2 RepresentationSpace} (hok : D.IsSmooth) :
    ContinuousOn (fun y => (‖covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 +
      distSeedOrbit (D.spinor y) ^ 2) * D.frame.volumeDensity y) D.domain := by
  have he := hok.frame_isSmoothOn
  have hcov : ContinuousOn (covariantDeriv D.frame (bifundamentalDoubletFirstRep.positiveSpinorConnection D.frame D.potential) D.spinor) D.domain :=
    (contDiffOn_covariantDeriv he (contDiffOn_positiveSpinorConnection he hok.potential_contDiffOn) hok.spinor_contDiffOn).continuousOn
  have hfM : ContinuousOn (fun y => antiSelfDualFieldStrength D.frame D.potential y) D.domain :=
    (antiSelfDualComponents (InfinitesimalGaugeAlgebra 2 2)).continuous.comp_continuousOn (contDiffOn_fieldStrength he hok.potential_contDiffOn).continuousOn
  have hd : ContinuousOn (fun y => distSeedOrbit (D.spinor y)) D.domain := continuous_distSeedOrbit.comp_continuousOn hok.spinor_contDiffOn.continuousOn
  exact (((hcov.norm.pow 2).add (hfM.norm.pow 2)).add (hd.pow 2)).mul he.contDiffOn_volumeDensity.continuousOn

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem bracket_anticomm (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp only [InfinitesimalGaugeAlgebra.bracket, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  rw [← map_neg, neg_sub]

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap, map_neg]
  rfl

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_anticomm (A x j) (A x i)]
  have : ∀ k, e.structureCoeff j i k x • A x k = -(e.structureCoeff i j k x • A x k) := fun k => by
    rw [structureCoeff_swap, neg_smul]
  simp only [this, Finset.sum_neg_distrib]
  abel

theorem piLp_norm_sq_eq_sum {κ W : Type} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : PiLp 2 (fun _ : κ => W)) : ‖w‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem sum_norm_sq_eq_norm_sq_selfDualPart_add_antiSelfDualPart {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : CotangentTensor (CotangentTensor W))
    (hF : ∀ i j, F j i = -F i j) :
    ∑ i, ∑ j, ‖F i j‖ ^ 2 = ‖selfDualComponents W F‖ ^ 2 + ‖antiSelfDualComponents W F‖ ^ 2 := by
  have hd : ∀ i, F i i = 0 := fun i => by
    have := hF i i
    have h2 : (2 : ℝ) • F i i = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [piLp_norm_sq_eq_sum, piLp_norm_sq_eq_sum]
  have p0 : selfDualComponents W F 0 = F 0 1 + F 2 3 := rfl
  have p1 : selfDualComponents W F 1 = F 0 2 + F 3 1 := rfl
  have p2 : selfDualComponents W F 2 = F 0 3 + F 1 2 := rfl
  have m0 : antiSelfDualComponents W F 0 = F 0 1 - F 2 3 := rfl
  have m1 : antiSelfDualComponents W F 1 = F 0 2 - F 3 1 := rfl
  have m2 : antiSelfDualComponents W F 2 = F 0 3 - F 1 2 := rfl
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, p0, p1, p2, m0, m1, m2]
  rw [hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 2, hd 0, hd 1, hd 2, hd 3, hF 3 1]
  simp only [norm_neg, norm_zero, norm_add_sq_real, norm_sub_sq_real, inner_neg_right, neg_neg]
  ring

theorem exists_norm_sq_scaledMomentMap_le (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ v : V, ‖P.scaledMomentMap t v v‖ ^ 2 ≤ K * ‖v‖ ^ 4 := by
  refine ⟨∑ a : Fin 3, (‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖P.polarizedMomentMap a‖) ^ 2, by positivity, fun v => ?_⟩
  rw [piLp_norm_sq_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : ‖P.scaledMomentMap t v v a‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by
    show ‖InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a v v)‖ ≤ _
    calc ‖InfinitesimalGaugeAlgebra.couplingScale t (P.polarizedMomentMap a v v)‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖P.polarizedMomentMap a v v‖ := (InfinitesimalGaugeAlgebra.couplingScale t).le_opNorm _
      _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * (‖P.polarizedMomentMap a‖ * ‖v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((P.polarizedMomentMap a).le_opNorm₂ v v) (norm_nonneg _)
      _ = _ := by ring
  calc ‖P.scaledMomentMap t v v a‖ ^ 2 ≤ (‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = _ := by ring

theorem covariantDerivAlong_gaugeConnection (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (Φ : RealFourSpace → V) (i : Fin 4) (y : RealFourSpace) :
    covariantDerivAlong e (P.gaugeConnection A) i Φ y = covariantDerivAlong e (P.positiveSpinorConnection e A) i Φ y - P.quaternionMul (e.selfDualConnectionForm y i) (Φ y) := by
  simp only [covariantDerivAlong, QuaternionicRepresentation.gaugeConnection, QuaternionicRepresentation.positiveSpinorConnection, ContinuousLinearMap.add_apply]
  abel

theorem norm_sq_covariantDeriv {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : ‖covariantDeriv e Γ u x‖ ^ 2 = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  rw [piLp_norm_sq_eq_sum]; rfl

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem iteratedCovariantDerivNormSq_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 1 u x = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  simp only [iteratedCovariantDerivNormSq]
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [iteratedCovariantDerivAlong, List.ofFn_succ]

theorem jetNormSq_zero (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) :
    D.jetNormSq P 0 y = ∑ i, ∑ j, ‖fieldStrength D.frame D.potential y i j‖ ^ 2 +
      ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 := by
  simp only [LocalConfiguration.jetNormSq, iteratedCovariantDerivNormSq_zero, LocalConfiguration.fieldStrengthComponent, zero_add, iteratedCovariantDerivNormSq_one]

theorem jetNormSq_zero_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (y : RealFourSpace) :
    D.jetNormSq P 0 y ≤ ‖selfDualFieldStrength D.frame D.potential y‖ ^ 2 + ‖antiSelfDualFieldStrength D.frame D.potential y‖ ^ 2 +
      2 * ‖covariantDeriv D.frame (P.positiveSpinorConnection D.frame D.potential) D.spinor y‖ ^ 2 +
      2 * ∑ i, (‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 := by
  rw [jetNormSq_zero, sum_norm_sq_eq_norm_sq_selfDualPart_add_antiSelfDualPart _ (fun i j => fieldStrength_swap D.frame D.potential y i j), norm_sq_covariantDeriv]
  show _ ≤ ‖selfDualComponents _ (fieldStrength D.frame D.potential y)‖ ^ 2 + ‖antiSelfDualComponents _ (fieldStrength D.frame D.potential y)‖ ^ 2 + _ + _
  have : ∀ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 ≤
      2 * ‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y‖ ^ 2 + 2 * (‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 := by
    intro i
    rw [covariantDerivAlong_gaugeConnection]
    have h1 : ‖P.quaternionMul (D.frame.selfDualConnectionForm y i) (D.spinor y)‖ ≤ ‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖ :=
      (P.quaternionMul.le_opNorm₂ _ _)
    have h2 := norm_sub_le (covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y) (P.quaternionMul (D.frame.selfDualConnectionForm y i) (D.spinor y))
    have h5 : ‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y - P.quaternionMul (D.frame.selfDualConnectionForm y i) (D.spinor y)‖ ≤
        ‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y‖ + ‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖ := by linarith
    calc ‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y - P.quaternionMul (D.frame.selfDualConnectionForm y i) (D.spinor y)‖ ^ 2
        ≤ (‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y‖ + ‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y‖ -
          ‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖)]
  have hs : ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor y‖ ^ 2 ≤
      2 * ∑ i, ‖covariantDerivAlong D.frame (P.positiveSpinorConnection D.frame D.potential) i D.spinor y‖ ^ 2 +
        2 * ∑ i, (‖P.quaternionMul‖ * ‖D.frame.selfDualConnectionForm y i‖ * ‖D.spinor y‖) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => this i
  linarith
end

theorem continuousOn_jetNormSq_zero {D : LocalConfiguration 2 2 RepresentationSpace} (hok : D.IsSmooth) : ContinuousOn (D.jetNormSq bifundamentalDoubletFirstRep 0) D.domain := by
  have he := hok.frame_isSmoothOn
  have hf := (contDiffOn_fieldStrength he hok.potential_contDiffOn).continuousOn
  have hc : ∀ i, ContinuousOn (covariantDerivAlong D.frame (bifundamentalDoubletFirstRep.gaugeConnection D.potential) i D.spinor) D.domain := fun i =>
    (contDiffOn_covariantDerivAlong_of_frame he (contDiffOn_gaugeConnection hok.potential_contDiffOn) hok.spinor_contDiffOn i).continuousOn
  have heq : D.jetNormSq bifundamentalDoubletFirstRep 0 = fun y => ∑ i, ∑ j, ‖fieldStrength D.frame D.potential y i j‖ ^ 2 +
      ∑ i, ‖covariantDerivAlong D.frame (bifundamentalDoubletFirstRep.gaugeConnection D.potential) i D.spinor y‖ ^ 2 := funext fun y => jetNormSq_zero bifundamentalDoubletFirstRep D y
  rw [heq]
  refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).add
    (continuousOn_finsetSum _ fun i _ => ((hc i).norm).pow 2)
  have : ContinuousOn (fun y => fieldStrength D.frame D.potential y i j) D.domain :=
    ((piLpProj (InfinitesimalGaugeAlgebra 2 2) j).continuous.comp (piLpProj (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) i).continuous).comp_continuousOn hf
  exact this.norm.pow 2

end LocalJetEnergyBound
end MonopoleEquations
