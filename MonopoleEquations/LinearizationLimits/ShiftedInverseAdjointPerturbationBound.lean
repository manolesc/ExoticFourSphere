import MonopoleEquations.LinearizationLimits.L2NormSqEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem smoothSectionCalculus_holds [h : Fact HasSmoothSectionCalculus] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle.SmoothSectionCalculus G κ κ' := h.out G κ κ'

theorem norm_positiveActionCocycle_apply {B : LiftedPrincipalBundle P 𝒜} (hv : B.positiveFieldCocycle.IsOrthogonalCocycle) : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ p, ‖B.positiveActionCocycle a b x p‖ = ‖p‖ := by
  intro a b x hx p
  have := hv.norm_apply_eq a b x hx (orthogonalSumMk p 0)
  simpa [LiftedPrincipalBundle.positiveFieldCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, orthogonalSumMk, Prod.mk_zero_zero, WithLp.toLp_zero,
    WithLp.norm_toLp_fst] using this

theorem isMetricConnection_of_ofSameSpinTransitions {B B' : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinTransitions B B') (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W}
    (hc : κ.IsMetricConnection (M.ofSameSpinTransitions h).frameGeometry Γ) : κ.IsMetricConnection M.frameGeometry Γ := by
  refine ⟨hc.isMetricOn, fun a b => ⟨(hc.isParallel_pullback a b).contDiffOn, fun x hx i => ?_⟩⟩
  have hO : SpinGaugeMonoid.frameChange (B'.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
    simp only [SpinGaugeMonoid.frameChange, (h a b x hx).1, (h a b x hx).2]
  have e1 : (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B'.liftedTransition a b)) x i =
      (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i := by simp only [Connection.pullback, hO]
  have := (hc.isParallel_pullback a b).frameDeriv_add_comp_eq_comp x hx i
  show _ = κ a b x ∘L (Γ b).pullback (𝒜.transition a b) (SpinGaugeMonoid.frameChange (B.liftedTransition a b)) x i
  rw [← e1]
  exact this

end WordValueDerivBound

namespace WordValueDerivBound
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)

theorem positiveFieldCocycle_isOrthogonalCocycle [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) : B.positiveFieldCocycle.IsOrthogonalCocycle := ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).1
theorem negativeFieldCocycle_isOrthogonalCocycle [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) : B.negativeFieldCocycle.IsOrthogonalCocycle := ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.1
theorem cotangentAdjointCocycle_isOrthogonalCocycle [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) : B.cotangentAdjointCocycle.IsOrthogonalCocycle :=
  ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.1
theorem isSmoothSection_deformationOperatorPerturbation [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))} (hα : B.cotangentAdjointCocycle.IsSmoothSection α)
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) : B.negativeFieldCocycle.IsSmoothSection fun a x => P.deformationOperatorPerturbation (α a x) (u a x) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.1 α hα).1 u hu
theorem isSmoothSection_adjointOperatorPerturbation [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))} (hα : B.cotangentAdjointCocycle.IsSmoothSection α)
    {u : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) : B.positiveFieldCocycle.IsSmoothSection fun a x => P.adjointOperatorPerturbation (α a x) (u a x) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.1 α hα).2 u hu
theorem isSmoothSection_fst_and_snd_of_configCocycle [Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) {u : 𝒜.LocalFamily (ConfigurationFibre r s V)} (hu : B.configCocycle.IsSmoothSection u) :
    B.cotangentAdjointCocycle.IsSmoothSection (fun a x => (u a x).fst) ∧ B.positiveActionCocycle.IsSmoothSection (fun a x => (u a x).snd) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.2.2.2.1 u).1 hu
theorem domainFiberConnection_isMetricConnection [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) :
    B.positiveFieldCocycle.IsMetricConnection M.frameGeometry (fun a => P.domainFiberConnection (M.frame a) (A a)) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.2.2.2.2.2 A hA).1
theorem isSmoothSection_localDeformationOperator [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {u : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hu : B.positiveFieldCocycle.IsSmoothSection u) : B.negativeFieldCocycle.IsSmoothSection (M.localDeformationOperator A u) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.2.2.2.2.2 A hA).2.2.1 u hu
theorem isSmoothSection_localDeformationAdjoint [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A)
    {u : 𝒜.LocalFamily (DeformationTargetFiber r s V)} (hu : B.negativeFieldCocycle.IsSmoothSection u) : B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint A u) :=
  (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B M hP).2.2.2.2.2.2.2.2 A hA).2.2.2.1 u hu
theorem isSmoothSection_shiftedCompositeOperatorInverse [Fact ShiftedInverseCharacterization] (hP : P.IsQuaternionicUnitary) {m : ℝ} (hm : 0 < m) {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M.IsConnection A) {f : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hf : B.positiveFieldCocycle.IsSmoothSection f) : B.positiveFieldCocycle.IsSmoothSection (M.shiftedCompositeOperatorInverse m A f) :=
  (((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B M hP m A hm hA).2 f hf).1.1.1

theorem l2NormSq_shiftedInverse_adjointPerturbation_le [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] (hP : P.IsQuaternionicUnitary) {m : ℝ}
    (hm : 0 < m) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) {α : 𝒜.LocalFamily (CotangentTensor (InfinitesimalGaugeAlgebra r s))}
    (hα : B.cotangentAdjointCocycle.IsSmoothSection α) {v : 𝒜.LocalFamily (DeformationDomainFiber r s V)} (hv : B.positiveFieldCocycle.IsSmoothSection v) {Km Cs Cce C4 : ℝ}
    (hKm : 0 ≤ Km) (hCs : 0 ≤ Cs) (hCce : 0 ≤ Cce) (hC4 : 0 ≤ C4)
    (hcm : ∀ α χ, ‖P.adjointOperatorPerturbation α χ‖ ≤ Km * ‖α‖ * ‖χ‖)
    (hsob : ∀ z, B.positiveFieldCocycle.IsSmoothSection z → M.integralNormPowFour z ≤ Cs * (M.l2NormSq z + M.l2NormSq (M.localCovariantDeriv A z)) ^ 2)
    (hcov : ∀ z, B.positiveFieldCocycle.IsSmoothSection z → M.l2NormSq (M.localCovariantDeriv A z) ≤ M.l2NormSq (M.localDeformationOperator A z) + Cce * M.l2NormSq z)
    (h4 : M.integralNormPowFour (M.localDeformationOperator A v) ≤ C4) :
    M.l2NormSq (M.shiftedCompositeOperatorInverse m A fun a x => P.adjointOperatorPerturbation (α a x) (M.localDeformationOperator A v a x)) ≤
      Km ^ 2 * Real.sqrt (C4 * Cs) * ((1 + Cce) / m ^ 2 + 1 / m) * M.l2NormSq α := by
  have hG := integralPropertiesHold_of_fact M.frameGeometry
  have GA := ((Fact.out : ShiftedInverseCharacterization) r s V X P 𝒜 B M hP m A hm hA).2
  set h : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x => P.adjointOperatorPerturbation (α a x) (M.localDeformationOperator A v a x) with hhdef
  have hD := isSmoothSection_localDeformationOperator M hP hA hv
  have hh : B.positiveFieldCocycle.IsSmoothSection h := isSmoothSection_adjointOperatorPerturbation M hP hα hD
  set y := M.shiftedCompositeOperatorInverse m A h with hydef
  have hy : B.positiveFieldCocycle.IsSmoothSection y := isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hh
  set z := M.shiftedCompositeOperatorInverse m A y with hzdef
  have hz : B.positiveFieldCocycle.IsSmoothSection z := isSmoothSection_shiftedCompositeOperatorInverse M hP hm hA hy
  have vWp := positiveFieldCocycle_isOrthogonalCocycle M hP
  have nα := isContinuous_norm_of_isSmoothSection (cotangentAdjointCocycle_isOrthogonalCocycle M hP).norm_apply_eq hα
  have nD := isContinuous_norm_of_isSmoothSection (negativeFieldCocycle_isOrthogonalCocycle M hP).norm_apply_eq hD
  have nz := isContinuous_norm_of_isSmoothSection vWp.norm_apply_eq hz
  have hsym : M.l2Inner y y = M.l2Inner h z := ((GA h hh).2.2.1 y 0 hy).2
  have hN : M.l2NormSq y = M.l2Inner y y := by
    unfold CompatibleMetric.l2NormSq CompatibleMetric.l2Inner
    congr 1; funext a x; exact (real_inner_self_eq_norm_sq _).symm
  set I := M.frameGeometry.integral (fun a x => ‖α a x‖ * (‖M.localDeformationOperator A v a x‖ * ‖z a x‖)) with hIdef
  have hNI : M.l2NormSq y ≤ Km * I := by
    rw [hN, hsym, hIdef, ← hG.integral_const_mul]
    refine hG.integral_mono ((smoothSectionCalculus_holds M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmooth_inner vWp hh hz).1
      (isContinuous_mul (isContinuous_const _) (isContinuous_mul nα (isContinuous_mul nD nz))) fun a x _ => ?_
    calc ⟪h a x, z a x⟫ ≤ ‖h a x‖ * ‖z a x‖ := real_inner_le_norm _ _
      _ ≤ (Km * ‖α a x‖ * ‖M.localDeformationOperator A v a x‖) * ‖z a x‖ :=
        mul_le_mul_of_nonneg_right (hcm _ _) (norm_nonneg _)
      _ = Km * (‖α a x‖ * (‖M.localDeformationOperator A v a x‖ * ‖z a x‖)) := by ring
  have hHol := integral_mul_mul_pow_four_le M nα nD nz
  set N := M.l2NormSq y with hNdef
  have hN0 : 0 ≤ N := l2NormSq_nonneg M y
  have hz1 : m ^ 2 * M.l2NormSq z ≤ N := (GA y hy).2.2.2.1
  have hz2 : m * M.l2NormSq (M.localDeformationOperator A z) ≤ N := (GA y hy).2.2.2.2.1
  have hz3 := hcov z hz
  set L := (1 + Cce) / m ^ 2 + 1 / m with hLdef
  have hz1' : M.l2NormSq z ≤ N / m ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hz2' : M.l2NormSq (M.localDeformationOperator A z) ≤ N / m := by rw [le_div_iff₀ hm]; linarith
  have hsum : M.l2NormSq z + M.l2NormSq (M.localCovariantDeriv A z) ≤ L * N := by
    have : M.l2NormSq z + M.l2NormSq (M.localCovariantDeriv A z) ≤ (1 + Cce) * M.l2NormSq z + M.l2NormSq (M.localDeformationOperator A z) := by linarith
    have h2 : (1 + Cce) * M.l2NormSq z ≤ (1 + Cce) * (N / m ^ 2) :=
      mul_le_mul_of_nonneg_left hz1' (by linarith)
    have h3 : (1 + Cce) * (N / m ^ 2) + N / m = L * N := by rw [hLdef]; ring
    linarith
  have hz4 : M.integralNormPowFour z ≤ Cs * (L * N) ^ 2 := by
    refine (hsob z hz).trans (mul_le_mul_of_nonneg_left ?_ hCs)
    exact pow_le_pow_left₀ (add_nonneg (l2NormSq_nonneg M z) (l2NormSq_nonneg M _)) hsum 2
  have hα0 : 0 ≤ M.l2NormSq α := l2NormSq_nonneg M α
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    have : 0 < m ^ 2 := by positivity
    exact add_nonneg (div_nonneg (by linarith) this.le) (by positivity)
  have hI4 : I ^ 4 ≤ M.l2NormSq α ^ 2 * C4 * (Cs * (L * N) ^ 2) := by
    have e1 : M.frameGeometry.integral (fun a x => ‖α a x‖ ^ 2) = M.l2NormSq α := rfl
    have e2 : M.frameGeometry.integral (fun a x => ‖M.localDeformationOperator A v a x‖ ^ 4) = M.integralNormPowFour (M.localDeformationOperator A v) := rfl
    have e3 : M.frameGeometry.integral (fun a x => ‖z a x‖ ^ 4) = M.integralNormPowFour z := rfl
    rw [e1, e2, e3] at hHol
    refine hHol.trans ?_
    have h5 := integralNormPowFour_nonneg M (M.localDeformationOperator A v)
    have h6 := integralNormPowFour_nonneg M z
    calc M.l2NormSq α ^ 2 * M.integralNormPowFour (M.localDeformationOperator A v) * M.integralNormPowFour z ≤ M.l2NormSq α ^ 2 * C4 * M.integralNormPowFour z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) h6
      _ ≤ M.l2NormSq α ^ 2 * C4 * (Cs * (L * N) ^ 2) :=
          mul_le_mul_of_nonneg_left hz4 (by positivity)
  set T := Km ^ 2 * Real.sqrt (C4 * Cs) * L * M.l2NormSq α with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hT2 : T ^ 2 = Km ^ 4 * (C4 * Cs) * L ^ 2 * M.l2NormSq α ^ 2 := by
    rw [hTdef, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hN4 : N ^ 4 ≤ T ^ 2 * N ^ 2 := by
    have a1 : N ^ 4 ≤ (Km * I) ^ 4 := pow_le_pow_left₀ hN0 hNI 4
    have a3 : Km ^ 4 * I ^ 4 ≤ Km ^ 4 * (M.l2NormSq α ^ 2 * C4 * (Cs * (L * N) ^ 2)) :=
      mul_le_mul_of_nonneg_left hI4 (by positivity)
    have a4 : Km ^ 4 * (M.l2NormSq α ^ 2 * C4 * (Cs * (L * N) ^ 2)) = T ^ 2 * N ^ 2 := by
      rw [hT2]; ring
    calc N ^ 4 ≤ (Km * I) ^ 4 := a1
      _ = Km ^ 4 * I ^ 4 := by ring
      _ ≤ _ := a3
      _ = _ := a4
  show N ≤ T
  by_contra hlt
  push_neg at hlt
  have hN2 : 0 < N ^ 2 := pow_pos (lt_of_le_of_lt hT0 hlt) 2
  have h1 : T ^ 2 < N ^ 2 := pow_lt_pow_left₀ hlt hT0 two_ne_zero
  have h2 : T ^ 2 * N ^ 2 < N ^ 2 * N ^ 2 := mul_lt_mul_of_pos_right h1 hN2
  have h3 : N ^ 2 * N ^ 2 = N ^ 4 := by ring
  linarith only [h2, h3, hN4]

end WordValueDerivBound
