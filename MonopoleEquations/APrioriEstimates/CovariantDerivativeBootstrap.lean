import MonopoleEquations.APrioriEstimates.AffineRescaledFrame
import MonopoleEquations.APrioriEstimates.UnitaryExponentialCurve
import MonopoleEquations.APrioriEstimates.RescaledCovariantDerivBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)

theorem differentiableAt_of_smoothBoundedNonlinearity {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {U : Set RealFourSpace}
    (hU : IsOpen U) {N : RealFourSpace × V → W} {K : ℝ} {d : ℕ} (hN : SmoothBoundedNonlinearity N U d K) {y : RealFourSpace} (hy : y ∈ U)
    (v : V) : DifferentiableAt ℝ N (y, v) :=
  (hN.contDiffOn.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp)

theorem iteratedCovariantDerivAlong_eventuallyEq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) {u v : RealFourSpace → W} {x : RealFourSpace} (h : u =ᶠ[𝓝 x] v) (I : List (Fin 4)) :
    iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 x] iteratedCovariantDerivAlong e Γ I v := by
  induction I with
  | nil => exact h
  | cons i I ih => exact covariantDerivAlong_congr ih i

theorem chiralSecondOrderResidual_eq (D : LocalConfiguration r s V) (ND : RealFourSpace × V → V) (hU : IsOpen D.domain)
    (heq : ∀ y ∈ D.domain, P.chiralOperator D.frame D.potential D.spinor y = ND (y, D.spinor y)) {y : RealFourSpace} (hy : y ∈ D.domain) :
    D.chiralSecondOrderResidual P y = -∑ i, P.adjointSymbol i (covariantDerivAlong D.frame (P.gaugeConnection D.potential) i (fun z => ND (z, D.spinor z)) y +
      P.quaternionMul (D.frame.antiSelfDualConnectionForm y i) (ND (y, D.spinor y))) := by
  have hci : ∀ i, covariantDerivAlong D.frame (P.negativeSpinorConnection D.frame D.potential) i (P.chiralOperator D.frame D.potential D.spinor) y =
      covariantDerivAlong D.frame (P.negativeSpinorConnection D.frame D.potential) i (fun z => ND (z, D.spinor z)) y :=
    fun i => (covariantDerivAlong_congr (eventuallyEq_of_mem (hU.mem_nhds hy) heq) i).eq_of_nhds
  simp only [LocalConfiguration.chiralSecondOrderResidual, QuaternionicRepresentation.chiralOperatorAdjoint, covariantFirstOrderOperator, Pi.neg_apply, hci]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [covariantDerivAlong, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply]
  abel

theorem le_mul_pow_of_le {a B s : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : a ≤ B) (hB : 1 ≤ B) (hs : 1 ≤ s) :
    a ≤ (B * s) ^ n :=
  (ha.trans (by nlinarith)).trans (le_self_pow₀ (by nlinarith) (by omega))

theorem le_mul_pow_of_le_mul_sq {a B s : ℝ} {n : ℕ} (hn : 2 ≤ n) (ha : a ≤ B * s ^ 2) (hB : 1 ≤ B) (hs : 1 ≤ s) :
    a ≤ (B * s) ^ n := by
  refine le_trans (ha.trans ?_) (pow_le_pow_right₀ (by nlinarith) hn)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem exists_norm_sumCovariantDerivSq_le (hN : EquivariantCovariantJetChainRule) (hUB : UniformContDiffBoundClosure) (hW : BasicFieldWeights) (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : LocalConfiguration r s V) NF ND, D.IsPerturbedSolution P τ NF ND 3 K → ∀ x ∈ D.domain,
    ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ ≤ C * (1 + D.jetNormSq P 0 x) := by
  obtain ⟨C1, hC1⟩ := hN (InfinitesimalGaugeAlgebra r s) V (InfinitesimalGaugeAlgebra r s) P.infinitesimalAction InfinitesimalGaugeAlgebra.bracket 3 K
  obtain ⟨C2, hC2⟩ := hN (InfinitesimalGaugeAlgebra r s) V V P.infinitesimalAction P.infinitesimalAction 3 K
  obtain ⟨Cf, hCf⟩ := exists_norm_iteratedCovariantDerivAlong_le_of_frameBoundedOn hUB 2 K
  obtain ⟨C, hC⟩ := (hW r s V P τ hP).2.2.2.2.2.norm_iteratedCovariantDeriv_le 0
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = ∑ i, ‖P.adjointSymbol i‖ * (|C2| + ‖P.quaternionMul‖ * |Cf| * |C2|) := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCz]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + |K| + |C1| + |Cf| + Cz := ⟨_, rfl⟩
  have a1 := abs_nonneg K
  have a2 := abs_nonneg C1
  have a3 := abs_nonneg Cf
  have hB1 : 1 ≤ B := by linarith
  refine ⟨|C| * B ^ 3 * 2, by positivity, fun D NF ND hs x hx => ?_⟩
  have hU := hs.isSmooth.frame_isSmoothOn.isOpen
  have hj := jetNormSq_zero P D x
  set j := D.jetNormSq P 0 x
  have hS0 : 0 ≤ ∑ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ^ 2 := by positivity
  have hj0 : 0 ≤ j := by rw [hj]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + √j := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by have := Real.sqrt_nonneg j; linarith
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.2 hT1
  have hs2 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hcov : ∀ i, ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ≤ T := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i D.spinor x‖ ≤ √j :=
      Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖fieldStrength D.frame D.potential x‖])
    linarith
  have hF : ∀ a b, ‖D.fieldStrengthComponent a b x‖ ≤ T := fun a b => by
    have h1 : ‖D.fieldStrengthComponent a b x‖ ≤ ‖fieldStrength D.frame D.potential x‖ :=
      (PiLp.norm_apply_le _ b).trans (PiLp.norm_apply_le _ a)
    have h2 : ‖fieldStrength D.frame D.potential x‖ ≤ √j := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  have hAs : ContDiffOn ℝ ∞ (fun y i => D.potential y i) D.domain :=
    contDiffOn_pi.2 fun i => (piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hs.isSmooth.potential_contDiffOn
  have hJ : ∀ I : List (Fin 4), I.length ≤ 1 → ∀ J : List (Fin 4), 1 ≤ J.length → J.length ≤ I.length →
      ‖iteratedCovariantDerivAlong D.frame (fun y i => P.infinitesimalAction (D.potential y i)) J D.spinor x‖ ≤ T ^ J.length := by
    intro I hI J h1 h2
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 (show J.length = 1 by omega)
    exact (hcov i).trans (by simp)
  have hTp : ∀ n ≤ 1, T ^ n ≤ T := fun n hn => by
    simpa using pow_le_pow_right₀ hT1 hn
  have hη : ∀ a (I : List (Fin 4)), I.length ≤ 1 →
      ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.curvatureResidual P τ a) x‖ ≤ |C1| * T := by
    intro a I hI
    have hinf : ∀ y ∈ D.domain, ∀ v ξ, fderiv ℝ (NF a) (y, v) (0, P.infinitesimalAction ξ v) = InfinitesimalGaugeAlgebra.bracket ξ (NF a (y, v)) :=
      fun y hy v ξ => fderiv_infinitesimalAction_of_equivariant P hP (NF a) (fun g w => InfinitesimalGaugeAlgebra.adjointAction g w) y v (differentiableAt_of_smoothBoundedNonlinearity hU (hs.curvatureNonlinearity_bounded a) hy v)
        (fun g hg => hs.curvatureNonlinearity_equivariant a y hy g hg v) ξ _ (hasDerivAt_adjointAction_expCurve ξ _)
    have h := hC1 D.frame D.domain _ D.spinor (NF a) hs.isSmooth.frame_isSmoothOn hs.frameBoundedOn hAs hs.isSmooth.spinor_contDiffOn (hs.curvatureNonlinearity_bounded a) hinf x hx
      (hs.norm_spinor_le x hx) T hT1 I (by omega) (hJ I hI)
    rw [(iteratedCovariantDerivAlong_eventuallyEq D.frame (adjointConnection D.potential) (eventuallyEq_of_mem (hU.mem_nhds hx) (hs.curvatureResidual_eq a)) I).eq_of_nhds]
    exact h.trans (mul_le_mul (le_abs_self _) (hTp _ hI) (by positivity) a2)
  have hψ : ∀ (I : List (Fin 4)), I.length ≤ 1 →
      ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I (fun y => ND (y, D.spinor y)) x‖ ≤ |C2| * T := by
    intro I hI
    have hinf : ∀ y ∈ D.domain, ∀ v ξ, fderiv ℝ ND (y, v) (0, P.infinitesimalAction ξ v) = P.infinitesimalAction ξ (ND (y, v)) :=
      fun y hy v ξ => fderiv_infinitesimalAction_of_equivariant P hP ND (fun g w => P.groupAction g w) y v (differentiableAt_of_smoothBoundedNonlinearity hU hs.spinorNonlinearity_bounded hy v)
        (fun g hg => hs.spinorNonlinearity_equivariant y hy g hg v) ξ _ (hasDerivAt_groupAction_expCurve P hP ξ _)
    have h := hC2 D.frame D.domain _ D.spinor ND hs.isSmooth.frame_isSmoothOn hs.frameBoundedOn hAs hs.isSmooth.spinor_contDiffOn hs.spinorNonlinearity_bounded hinf x hx
      (hs.norm_spinor_le x hx) T hT1 I (by omega) (hJ I hI)
    exact h.trans (mul_le_mul (le_abs_self _) (hTp _ hI) (by positivity) (abs_nonneg _))
  have hζ : ‖D.chiralSecondOrderResidual P x‖ ≤ Cz * T := by
    rw [chiralSecondOrderResidual_eq P D ND hU hs.chiralOperator_eq hx, norm_neg, hCz, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    have h1 : ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i (fun z => ND (z, D.spinor z)) x‖ ≤ |C2| * T := hψ [i] le_rfl
    have h2 : ‖ND (x, D.spinor x)‖ ≤ |C2| * T := hψ [] (by simp)
    have h3 : ‖D.frame.antiSelfDualConnectionForm x i‖ ≤ |Cf| :=
      ((hCf D.frame D.domain hs.isSmooth.frame_isSmoothOn hs.frameBoundedOn x hx [] (by simp)).2 i).trans (le_abs_self _)
    have h4 : ‖P.quaternionMul (D.frame.antiSelfDualConnectionForm x i) (ND (x, D.spinor x))‖ ≤ ‖P.quaternionMul‖ * |Cf| * (|C2| * T) :=
      (P.quaternionMul.le_opNorm₂ _ _).trans (by gcongr)
    linarith
  have hT0 : 0 ≤ T := by linarith
  have hTB : T ≤ B * √T ^ 2 := by rw [hs2]; nlinarith
  have hBg : D.BackgroundJetBound P τ 2 x (B * √T) := by
    refine ⟨by positivity, fun a b c I hI => ?_, fun a I hI => ?_, fun I hI => ?_⟩
    · refine le_mul_pow_of_le (by omega) ?_ hB1 hs1
      have := ((hCf D.frame D.domain hs.isSmooth.frame_isSmoothOn hs.frameBoundedOn x hx I (by omega)).1 a b c).trans (le_abs_self _)
      linarith
    · refine le_mul_pow_of_le_mul_sq (by omega) ((hη a I (by omega)).trans ?_) hB1 hs1
      rw [hs2]; exact mul_le_mul_of_nonneg_right (by linarith) hT0
    · obtain rfl := List.length_eq_zero_iff.1 (show I.length = 0 by omega)
      refine le_mul_pow_of_le_mul_sq (by simp) (hζ.trans ?_) hB1 hs1
      rw [hs2]; exact mul_le_mul_of_nonneg_right (by linarith) hT0
  have hJet : D.FieldJetBound P 2 x (B * √T) := by
    refine ⟨fun a b I hI => ?_, fun I hI => ?_⟩
    · obtain rfl := List.length_eq_zero_iff.1 (show I.length = 0 by omega)
      exact le_mul_pow_of_le_mul_sq (by simp) ((hF a b).trans hTB) hB1 hs1
    · rcases I with _ | ⟨i, I⟩
      · refine le_mul_pow_of_le (by simp) ((hs.norm_spinor_le x hx).trans ?_) hB1 hs1
        have := le_abs_self K
        linarith
      · obtain rfl := List.length_eq_zero_iff.1 (show I.length = 0 by simp only [List.length_cons] at hI; omega)
        exact le_mul_pow_of_le_mul_sq (by simp) ((hcov i).trans hTB) hB1 hs1
  have h := hC ⟨D, hs.isSmooth⟩ x hx (B * √T) ⟨hBg, hJet⟩ [] rfl
  have h3 : √T ^ 3 ≤ 2 * (1 + j) := by
    have e1 : √T ^ 3 ≤ √T ^ 4 := pow_le_pow_right₀ hs1 (by norm_num)
    have e2 : √T ^ 4 = T ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hs2]
    have e3 := Real.sq_sqrt hj0
    rw [e2, hT] at e1
    rw [hT]
    nlinarith [sq_nonneg (1 - √j)]
  calc _ ≤ C * (B * √T) ^ (3 + 0) := h
    _ ≤ |C| * (B * √T) ^ (3 + 0) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ = |C| * B ^ 3 * √T ^ 3 := by ring
    _ ≤ |C| * B ^ 3 * (2 * (1 + j)) := by gcongr
    _ = _ := by ring

end RescaledRegularity
end MonopoleEquations
