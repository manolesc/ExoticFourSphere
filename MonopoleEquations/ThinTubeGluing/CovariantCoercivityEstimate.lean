import MonopoleEquations.ThinTubeGluing.JetNormSquared
import MonopoleEquations.ThinTubeGluing.CovariantIntegralInequality
open scoped Topology RealInnerProductSpace ContDiff ENNReal NNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations

open CovariantJetNormEstimates in
theorem covariantCoercivityEstimate_of_localJetEstimates [Fact LocalJetEstimates] : CovariantCoercivityEstimate := by
  intro W _ _ _ W' _ _ _ K K' U O k e Γ b hN hconv he hΓs hΓ hb hO hne hOsub hinj
  have JC := (Fact.out : LocalJetEstimates)
  have hKK' : K ⊆ K' := hN.subset_interior.trans interior_subset
  have hKU : K ⊆ U := hKK'.trans hN.subset_open
  obtain ⟨C1, hC1, hj⟩ := exists_jetNormSq_succ_le_covariantDeriv_add_norm_sq K U hN.isCompact_inner hN.isOpen hKU e he Γ hΓs k
  obtain ⟨P, hP, hp⟩ := exists_integral_norm_sq_le_integral_covariantDeriv_add K K' U O hN.isCompact_inner hN.isCompact_outer hN.isOpen hKK' hN.subset_open hconv e he Γ hΓs hΓ b hb hO hne
    hOsub hinj
  refine ⟨C1 * (1 + P), by positivity, fun ξ hξ => ?_⟩
  have hcov := contDiffOn_covariantDeriv he hΓs hξ
  have hbξ : ContDiffOn ℝ ∞ (fun x => b x (ξ x)) U := hb.clm_apply hξ
  have cξ : ContinuousOn (jetNormSq (k + 1) ξ) U := ((JC W W W K U (k + 1) hN.isCompact_inner hN.isOpen hKU).2.2.2.2 ξ ξ hξ hξ).1
  have cc : ContinuousOn (jetNormSq k (covariantDeriv e Γ ξ)) U :=
    ((JC (CotangentTensor W) W W K U k hN.isCompact_inner hN.isOpen hKU).2.2.2.2 _ _ hcov hcov).1
  have cc0 : ContinuousOn (jetNormSq 0 (covariantDeriv e Γ ξ)) U :=
    ((JC (CotangentTensor W) W W K U 0 hN.isCompact_inner hN.isOpen hKU).2.2.2.2 _ _ hcov hcov).1
  have cs : ContinuousOn (fun x => ‖ξ x‖ ^ 2) U := hξ.continuousOn.norm.pow 2
  have iξ : IntegrableOn (jetNormSq (k + 1) ξ) K := (cξ.mono hKU).integrableOn_compact hN.isCompact_inner
  have icK : IntegrableOn (jetNormSq k (covariantDeriv e Γ ξ)) K := (cc.mono hKU).integrableOn_compact hN.isCompact_inner
  have icK' : IntegrableOn (jetNormSq k (covariantDeriv e Γ ξ)) K' := (cc.mono hN.subset_open).integrableOn_compact hN.isCompact_outer
  have ic0K' : IntegrableOn (jetNormSq 0 (covariantDeriv e Γ ξ)) K' := (cc0.mono hN.subset_open).integrableOn_compact hN.isCompact_outer
  have isK : IntegrableOn (fun x => ‖ξ x‖ ^ 2) K := (cs.mono hKU).integrableOn_compact hN.isCompact_inner
  have i1 : integralJetNormSq K (k + 1) ξ ≤ ∫ x in K, C1 * (jetNormSq k (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2) :=
    setIntegral_mono_on iξ ((icK.add isK).const_mul C1) hN.isCompact_inner.measurableSet
      (fun x hx => hj ξ hξ x hx)
  have i2 : ∫ x in K, C1 * (jetNormSq k (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2) =
      C1 * ((∫ x in K, jetNormSq k (covariantDeriv e Γ ξ) x) + ∫ x in K, ‖ξ x‖ ^ 2) := by
    rw [integral_const_mul, integral_add icK isK]
  have i3 : ∫ x in K, jetNormSq k (covariantDeriv e Γ ξ) x ≤ integralJetNormSq K' k (covariantDeriv e Γ ξ) :=
    setIntegral_mono_set icK' (Filter.Eventually.of_forall fun x => jetNormSq_nonneg _ _ _)
      (Filter.Eventually.of_forall hKK')
  have i4 : ∫ x in K', ‖covariantDeriv e Γ ξ x‖ ^ 2 ≤ integralJetNormSq K' k (covariantDeriv e Γ ξ) := by
    have : ∫ x in K', ‖covariantDeriv e Γ ξ x‖ ^ 2 = ∫ x in K', jetNormSq 0 (covariantDeriv e Γ ξ) x := by simp [jetNormSq_zero]
    rw [this]
    exact setIntegral_mono_on ic0K' icK' hN.isCompact_outer.measurableSet
      (fun x _ => jetNormSq_mono (Nat.zero_le k) _ _)
  have i5 : ∫ x in K', ‖b x (ξ x)‖ ^ 2 = integralJetNormSq K' 0 (fun x => b x (ξ x)) := by simp [integralJetNormSq, jetNormSq_zero]
  have h0 : 0 ≤ ∫ x in K, ‖ξ x‖ ^ 2 := setIntegral_nonneg hN.isCompact_inner.measurableSet fun x _ => by positivity
  have hF : 0 ≤ integralJetNormSq K' k (covariantDeriv e Γ ξ) :=
    setIntegral_nonneg hN.isCompact_outer.measurableSet fun x _ => jetNormSq_nonneg _ _ _
  have hG : 0 ≤ integralJetNormSq K' 0 (fun x => b x (ξ x)) :=
    setIntegral_nonneg hN.isCompact_outer.measurableSet fun x _ => jetNormSq_nonneg _ _ _
  have hpξ := hp ξ hξ
  rw [i5] at hpξ
  have h6 : ∫ x in K, ‖ξ x‖ ^ 2 ≤ P * (integralJetNormSq K' k (covariantDeriv e Γ ξ) + integralJetNormSq K' 0 (fun x => b x (ξ x))) :=
    hpξ.trans (mul_le_mul_of_nonneg_left (by linarith) hP)
  calc integralJetNormSq K (k + 1) ξ ≤ C1 * ((∫ x in K, jetNormSq k (covariantDeriv e Γ ξ) x) + ∫ x in K, ‖ξ x‖ ^ 2) := i1.trans i2.le
    _ ≤ C1 * (integralJetNormSq K' k (covariantDeriv e Γ ξ) + P * (integralJetNormSq K' k (covariantDeriv e Γ ξ) + integralJetNormSq K' 0 (fun x => b x (ξ x)))) := by
        gcongr
    _ ≤ C1 * (1 + P) * (integralJetNormSq K' k (covariantDeriv e Γ ξ) + integralJetNormSq K' 0 fun x => b x (ξ x)) := by
        have : 0 ≤ C1 * (integralJetNormSq K' 0 (fun x => b x (ξ x))) := by positivity
        nlinarith

instance instFactCovariantInequalityOfJetCalculus [Fact LocalJetEstimates] : Fact CovariantCoercivityEstimate := ⟨covariantCoercivityEstimate_of_localJetEstimates⟩

end MonopoleEquations
