import MonopoleEquations.SectionSpacesAndFibreAlgebras.ZerothOrderSubsequenceEstimate
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

theorem exists_subseq_integralJetNormSq_zero_sub_small [Fact MollifierConvolutionEstimates] [Fact FlatPointwiseJetBound] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K' : Set RealFourSpace} (hK' : IsCompact K') (u : ℕ → RealFourSpace → V) (B : ℝ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hs : ∀ n, tsupport (u n) ⊆ K')
    (hB : ∀ n, integralJetNormSq K' 1 (u n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N,
      integralJetNormSq K' 0 (u (φ a) - u (φ b)) < ε := by
  let T : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set Tn := ‖(T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))‖
  set S := ‖(T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V)‖
  let v : ℕ → RealFourSpace → EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := fun n => T ∘ u n
  have hv : ∀ n, ContDiff ℝ ∞ (v n) := fun n =>
    (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).contDiff.comp (hu n)
  have hvs : ∀ n, tsupport (v n) ⊆ K' := fun n =>
    (tsupport_comp_subset (map_zero T) (u n)).trans (hs n)
  have hvB : ∀ n, integralJetNormSq K' 1 (v n) ≤ Tn ^ 2 * B := by
    intro n
    have e : integralJetNormSq K' 1 (v n) ≤ ∫ x in K', Tn ^ 2 * jetNormSq 1 (u n) x := by
      apply setIntegral_mono ((continuous_jetNormSq (hv n) 1).continuousOn.integrableOn_compact hK')
        ((continuous_const.mul (continuous_jetNormSq (hu n) 1)).continuousOn.integrableOn_compact hK')
      intro x
      show jetNormSq 1 (v n) x ≤ Tn ^ 2 * jetNormSq 1 (u n) x
      simp only [jetNormSq_one]
      have d : fderiv ℝ (v n) x = (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).comp
          (fderiv ℝ (u n) x) := T.comp_fderiv
      rw [d]
      have a1 : ‖v n x‖ ≤ Tn * ‖u n x‖ :=
        (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).le_opNorm (u n x)
      have a2 := ContinuousLinearMap.opNorm_comp_le
        (T : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) (fderiv ℝ (u n) x)
      have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      have b2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
      rw [mul_pow] at b1 b2
      nlinarith
    rw [integral_const_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left (hB n) (sq_nonneg _))
  obtain ⟨φ, hφ, hc⟩ := exists_subseq_integralJetNormSq_zero_sub_small_of_inner hK' v (Tn ^ 2 * B) hv hvs hvB
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hc (ε / (S ^ 2 + 1)) (by positivity)
  refine ⟨N, fun a ha b hb => ?_⟩
  have key : integralJetNormSq K' 0 (u (φ a) - u (φ b)) ≤ S ^ 2 * integralJetNormSq K' 0 (v (φ a) - v (φ b)) := by
    have e : integralJetNormSq K' 0 (u (φ a) - u (φ b)) ≤
        ∫ x in K', S ^ 2 * jetNormSq 0 (v (φ a) - v (φ b)) x := by
      apply setIntegral_mono
        ((continuous_jetNormSq ((hu (φ a)).sub (hu (φ b))) 0).continuousOn.integrableOn_compact hK')
        ((continuous_const.mul (continuous_jetNormSq ((hv (φ a)).sub (hv (φ b))) 0)).continuousOn.integrableOn_compact hK')
      intro x
      show jetNormSq 0 (u (φ a) - u (φ b)) x ≤ S ^ 2 * jetNormSq 0 (v (φ a) - v (φ b)) x
      simp only [jetNormSq_zero, Pi.sub_apply]
      have r : u (φ a) x - u (φ b) x = T.symm (v (φ a) x - v (φ b) x) := by
        simp [v, map_sub]
      have a1 : ‖u (φ a) x - u (φ b) x‖ ≤ S * ‖v (φ a) x - v (φ b) x‖ := by
        rw [r]
        exact (T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V).le_opNorm _
      have b1 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      rw [mul_pow] at b1
      exact b1
    rw [integral_const_mul] at e
    exact e
  have hN' := hN a ha b hb
  have hS0 : 0 ≤ S ^ 2 := sq_nonneg _
  calc integralJetNormSq K' 0 (u (φ a) - u (φ b)) ≤ S ^ 2 * integralJetNormSq K' 0 (v (φ a) - v (φ b)) := key
    _ ≤ S ^ 2 * (ε / (S ^ 2 + 1)) := mul_le_mul_of_nonneg_left hN'.le hS0
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

end JetNormCompactness
end MonopoleEquations
