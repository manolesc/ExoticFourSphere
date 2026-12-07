import MonopoleEquations.BubblingCompactness.ElementaryJetBoundInequalities
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace PointwiseCovariantJetEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_sumCovariantDerivSq_fieldStrength_le (hWL : HasWeightTraceSecondDerivRule) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) (hL : P.BracketIdentities)
    (hWP : BasicFieldWeights) (hWC : SecondCovariantDerivFieldStrengthWeight) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a : Fin 4 × Fin 4 × (Fin k → Fin 4), ∀ D : LocalConfiguration r s V, ∀ _hD : D.IsSmooth, ∀ x ∈ D.domain, ∀ T,
      D.BackgroundJetBound P τ (k + 3) x T → D.FieldJetBound P (k + 3) x T →
      ‖sumCovariantDerivSq D.frame (adjointConnection D.potential) (iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn a.2.2) (D.fieldStrengthComponent a.1 a.2.1)) x‖ ≤
        C * T ^ (k + 4) := by
  obtain ⟨hc, hF, -, -, hcurv, -⟩ := hWP r s V P τ hP
  refine exists_nonneg_forall_of_mono _ (fun a c c' hcc h D hD x hx T hB hJ =>
    (h D hD x hx T hB hJ).trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg hB.nonneg _))) ?_
  rintro ⟨i, j, I⟩
  have hW := hWL {D : LocalConfiguration r s V // D.IsSmooth} (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s) (LocalConfiguration.smoothFamily P τ)
    (fun D => adjointConnection D.1.potential) (fun D => adjointConnection D.1.potential) InfinitesimalGaugeAlgebra.bracket (fun i j D => D.1.fieldStrengthComponent i j)
    (fun n x i u v => by
      simp only [adjointConnection]
      generalize n.1.potential x i = a
      have := congrArg (fun L => L v) (hL.bracket_bracket a u)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at this
      rw [this]; abel)
    (fun n x hx i j => (hcurv n.1 n.2 x hx i j).2) (fun i j => hF i j) hc
    (fun D => D.1.fieldStrengthComponent i j) 2 (by norm_num) (hF i j) (hWC r s V P τ hP i j) (List.ofFn I)
  obtain ⟨c, hc'⟩ := hW.norm_iteratedCovariantDeriv_le 0
  refine ⟨c, fun D hD x hx T hB hJ => ?_⟩
  have e1 : 2 + (List.ofFn I).length + 1 + 0 = k + 3 := by simp; omega
  have e2 : 2 + (List.ofFn I).length + 2 + 0 = k + 4 := by simp; omega
  have := hc' ⟨D, hD⟩ x hx T (by rw [e1]; exact ⟨hB, hJ⟩) [] rfl
  rw [e2] at this
  exact this

theorem norm_sumCovariantDerivSq_spinor_le (hWL : HasWeightTraceSecondDerivRule) (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary)
    (hL : P.BracketIdentities) (hWP : BasicFieldWeights) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ I : Fin (k + 1) → Fin 4, ∀ D : LocalConfiguration r s V, ∀ _hD : D.IsSmooth, ∀ x ∈ D.domain, ∀ T,
      D.BackgroundJetBound P τ (k + 3) x T → D.FieldJetBound P (k + 3) x T →
      ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) (iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor) x‖ ≤
        C * T ^ (k + 4) := by
  obtain ⟨hc, hF, hΦ, -, hcurv, hlap⟩ := hWP r s V P τ hP
  refine exists_nonneg_forall_of_mono _ (fun a c c' hcc h D hD x hx T hB hJ =>
    (h D hD x hx T hB hJ).trans (mul_le_mul_of_nonneg_right hcc (pow_nonneg hB.nonneg _))) ?_
  intro I
  have hW := hWL {D : LocalConfiguration r s V // D.IsSmooth} (InfinitesimalGaugeAlgebra r s) V (LocalConfiguration.smoothFamily P τ)
    (fun D => adjointConnection D.1.potential) (fun D => P.gaugeConnection D.1.potential) P.infinitesimalAction (fun i j D => D.1.fieldStrengthComponent i j)
    (fun n x i u v => by
      simp only [adjointConnection, QuaternionicRepresentation.gaugeConnection]
      generalize n.1.potential x i = a
      have := congrArg (fun L => L v) (hL.infinitesimalAction_bracket a u)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply] at this
      rw [this]; abel)
    (fun n x hx i j => (hcurv n.1 n.2 x hx i j).1) (fun i j => hF i j) hc
    (fun D => D.1.spinor) 1 le_rfl hΦ hlap (List.ofFn I)
  obtain ⟨c, hc'⟩ := hW.norm_iteratedCovariantDeriv_le 0
  refine ⟨c, fun D hD x hx T hB hJ => ?_⟩
  have e1 : 1 + (List.ofFn I).length + 1 + 0 = k + 3 := by simp; omega
  have e2 : 1 + (List.ofFn I).length + 2 + 0 = k + 4 := by simp; omega
  have := hc' ⟨D, hD⟩ x hx T (by rw [e1]; exact ⟨hB, hJ⟩) [] rfl
  rw [e2] at this
  exact this

end PointwiseCovariantJetEstimates
end MonopoleEquations
