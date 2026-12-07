import MonopoleEquations.BubblingCompactness.SumCovariantDerivSqBounds
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

theorem jetNormSqSecondDerivLowerBound_of_rules (hLB : FrameSumSecondDerivRules) (hcomm : CovariantDerivCommutatorIdentities) (hRL : RepresentationBracketIdentities) (hWL : HasWeightTraceSecondDerivRule) (hWP : BasicFieldWeights)
    (hWC : SecondCovariantDerivFieldStrengthWeight) : JetNormSqSecondDerivLowerBound := by
  intro r s V _ _ P τ hP k ε hε
  have hL : P.BracketIdentities := hRL r s V P hP
  obtain ⟨-, hF, -, -, -, hlapΦ⟩ := hWP r s V P τ hP
  obtain ⟨C0F, hC0F, hbF⟩ := norm_sumCovariantDerivSq_fieldStrength_le hWL P τ hP hL hWP hWC k
  obtain ⟨C0Φ, hC0Φ, hbΦ⟩ := norm_sumCovariantDerivSq_spinor_le hWL P τ hP hL hWP k
  obtain ⟨C2, hC2⟩ := hlapΦ.norm_iteratedCovariantDeriv_le 0
  set M : ℝ := 2 * (16 * 4 ^ k * C0F + 4 ^ (k + 1) * C0Φ) with hMdef
  obtain ⟨C1, hC1, hY⟩ := exists_mul_pow_mul_pow_le k (M := M) (by positivity) hε
  refine ⟨C1 + |C2| + 1, by positivity, fun D hD => ?_⟩
  have he := hD.frame_isSmoothOn
  have hA := hD.potential_contDiffOn
  have hΦs := hD.spinor_contDiffOn
  have hFs : ∀ i j, ContDiffOn ℝ ∞ (D.fieldStrengthComponent i j) D.domain := fun i j => (hF i j).contDiffOn_section ⟨D, hD⟩
  have hΓA := contDiffOn_adjointConnection hA
  have hmA := adjointConnection_isMetricOn hL hA
  have hΓ0 := contDiffOn_gaugeConnection P hA
  have hm0 := gaugeConnection_isMetricOn hL hA
  have hjs : D.jetNormSq P k = fun x => (∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) +
      iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x := rfl
  have hsF1 : ∀ i, ContDiffOn ℝ ∞ (fun x => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) D.domain :=
    fun i => ContDiffOn.sum fun j _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs i j) k
  have hsF : ContDiffOn ℝ ∞ (fun x => ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x) D.domain :=
    ContDiffOn.sum fun i _ => hsF1 i
  have hsΦ := contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓ0 hΦs (k + 1)
  refine ⟨by rw [hjs]; exact hsF.add hsΦ, fun x hx => ⟨?_, fun t hB hJ => ⟨?_, ?_⟩⟩⟩
  · have hdi : ∀ i, D.frame.directionalDeriv i (D.jetNormSq P k) x =
        (∑ a, ∑ b, D.frame.directionalDeriv i (iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent a b)) x) +
          D.frame.directionalDeriv i (iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor) x := by
      intro i
      rw [hjs, directionalDeriv_add he.isOpen _ _ hsF hsΦ hx, directionalDeriv_finset_sum he.isOpen _ _ (fun a _ => hsF1 a) hx]
      congr 1
      exact Finset.sum_congr rfl fun a _ =>
        directionalDeriv_finset_sum he.isOpen _ _ (fun b _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) k) hx i
    have hsq : ∀ i, (D.frame.directionalDeriv i (D.jetNormSq P k) x) ^ 2 ≤ 4 * D.jetNormSq P k x *
        ((∑ a, ∑ b, ∑ I : Fin k → Fin 4,
          ‖covariantDerivAlong D.frame (adjointConnection D.potential) i (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b)) x‖ ^ 2) +
        ∑ I : Fin (k + 1) → Fin 4,
          ‖covariantDerivAlong D.frame (P.gaugeConnection D.potential) i (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x‖ ^ 2) := by
      intro i
      rw [hdi i]
      refine sq_add_le_four_mul_add_mul_add
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
        (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun I _ => sq_nonneg _)
        (Finset.sum_nonneg fun I _ => sq_nonneg _) ?_ (sq_directionalDeriv_iteratedCovariantDerivNormSq_le hcomm he hΓ0 hΦs hm0 (k + 1) hx i)
      refine sq_sum_le_four_mul_sum_mul_sum _ _ _ _ (fun a _ => Finset.sum_nonneg fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
        (fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun I _ => sq_nonneg _)
        fun a _ => sq_sum_le_four_mul_sum_mul_sum _ _ _ _ (fun b _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
          (fun b _ => Finset.sum_nonneg fun I _ => sq_nonneg _)
          fun b _ => sq_directionalDeriv_iteratedCovariantDerivNormSq_le hcomm he hΓA (hFs a b) hmA k hx i
    unfold frameGradientSq
    refine (Finset.sum_le_sum fun i _ => hsq i).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib]
    show _ = (∑ a, ∑ b, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) (k + 1) (D.fieldStrengthComponent a b) x) +
      iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1 + 1) D.spinor x
    rw [sum_sq_norm_covariantDerivAlong_eq_normSq_succ D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => sum_sq_norm_covariantDerivAlong_eq_normSq_succ _ _ _ _ _
  · have ht := hB.nonneg
    obtain ⟨T, htT, hhT, hTt⟩ := exists_ge_pow_le_pow_add t (D.jetNormSq P (k + 1) x) ht
      (jetNormSq_nonneg (k + 1) x) (2 * k + 6) (by omega)
    obtain ⟨hB', hJ'⟩ := jetBounds_succ_of_jetNormSq_le hB hJ htT hhT
    have hlap : frameSumSecondDeriv D.frame (D.jetNormSq P k) x =
        (∑ a, ∑ b, (2 * iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) (k + 1) (D.fieldStrengthComponent a b) x + 2 * ∑ I : Fin k → Fin 4,
          ⟪iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b) x,
            sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b)) x⟫)) +
        (2 * iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1 + 1) D.spinor x + 2 * ∑ I : Fin (k + 1) → Fin 4,
          ⟪iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x,
            sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x⟫) := by
      rw [hjs, ((hLB D.frame D.domain he).2.1 _ _ hsF hsΦ x hx).2,
        frameSumSecondDeriv_finset_sum hLB he _ _ (fun a _ => hsF1 a) hx, frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓ0 hΦs hLB hm0 (k + 1) hx]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frameSumSecondDeriv_finset_sum hLB he _ _ (fun b _ => contDiffOn_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) k) hx]
      exact Finset.sum_congr rfl fun b _ => frameSumSecondDeriv_iteratedCovariantDerivNormSq hcomm he hΓA (hFs a b) hLB hmA k hx
    have hSF := fun a b => neg_le_sum_inner_of_norm_le
      (fun I : Fin k → Fin 4 => iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b) x)
      (fun I => sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent a b)) x)
      (pow_nonneg ht (k + 2))
      (fun I => by
        have := hJ.fieldStrength_jetLe a b (List.ofFn I) (by simp only [List.length_ofFn]; omega)
        rw [List.length_ofFn] at this; exact this)
      (fun I => hbF (a, b, I) D hD x hx T hB' hJ')
    have hSΦ := neg_le_sum_inner_of_norm_le
      (fun I : Fin (k + 1) → Fin 4 => iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x)
      (fun I => sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x)
      (pow_nonneg ht (k + 2))
      (fun I => by
        have := hJ.spinor_jetLe (List.ofFn I) (by simp only [List.length_ofFn]; omega)
        rw [List.length_ofFn] at this; exact this)
      (fun I => hbΦ I D hD x hx T hB' hJ')
    rw [hlap]
    refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hSF a b) two_pos.le))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSΦ two_pos.le)))
    have hh : D.jetNormSq P (k + 1) x = (∑ a, ∑ b, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) (k + 1) (D.fieldStrengthComponent a b) x) +
      iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1 + 1) D.spinor x := rfl
    have hid : 2 * (16 * (4 ^ k * (t ^ (k + 2) * (C0F * T ^ (k + 4))))) +
        2 * (4 ^ (k + 1) * (t ^ (k + 2) * (C0Φ * T ^ (k + 4)))) =
        M * (t ^ (k + 2) * T ^ (k + 4)) := by rw [hMdef]; ring
    have hYt := hY t T _ ht htT hTt
    have hCt : C1 * t ^ (2 * k + 6) ≤ (C1 + |C2| + 1) * t ^ (2 * k + 6) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C2]) (pow_nonneg ht _)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  · have h1 := hC2 ⟨D, hD⟩ x hx t ⟨backgroundJetBound_of_weight_le hB (by omega), fieldJetBound_of_weight_le hJ (by omega)⟩ [] rfl
    have h2 : C2 * t ^ (3 + 0) ≤ (C1 + |C2| + 1) * t ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C2]) (pow_nonneg hB.nonneg _)
    exact h1.trans h2

end PointwiseCovariantJetEstimates

theorem jetNormSqSecondDerivLowerBound [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] [Fact HasWeightTraceSecondDerivRule] [Fact BasicFieldWeights]
    [Fact SecondCovariantDerivFieldStrengthWeight] : JetNormSqSecondDerivLowerBound :=
  PointwiseCovariantJetEstimates.jetNormSqSecondDerivLowerBound_of_rules Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out

instance instFactJetNormSqSecondDerivLowerBound
    [Fact FrameSumSecondDerivRules] [Fact CovariantDerivCommutatorIdentities] [Fact RepresentationBracketIdentities] [Fact HasWeightTraceSecondDerivRule] [Fact BasicFieldWeights] [Fact SecondCovariantDerivFieldStrengthWeight] :
    Fact JetNormSqSecondDerivLowerBound := ⟨jetNormSqSecondDerivLowerBound⟩

end MonopoleEquations
