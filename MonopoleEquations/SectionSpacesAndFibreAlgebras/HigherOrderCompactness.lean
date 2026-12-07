import MonopoleEquations.SectionSpacesAndFibreAlgebras.ZerothOrderCompactness
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace JetNormCompactness

theorem integralJetNormSq_succ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : RealFourSpace → V} {S : Set RealFourSpace}
    (hS : IsCompact S) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    integralJetNormSq S (k + 1) f = integralJetNormSq S 0 f + integralJetNormSq S k (fderiv ℝ f) := by
  have hf' := (contDiff_infty_iff_fderiv.mp hf).2
  unfold integralJetNormSq
  rw [← integral_add ((continuous_jetNormSq hf 0).continuousOn.integrableOn_compact hS)
    ((continuous_jetNormSq hf' k).continuousOn.integrableOn_compact hS)]
  congr 1
  ext x
  rw [jetNormSq_succ, jetNormSq_zero]

theorem exists_subseq_integralJetNormSq_sub_small [Fact MollifierConvolutionEstimates] [Fact FlatPointwiseJetBound] (k : ℕ) : ∀ {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K' : Set RealFourSpace} (_ : IsCompact K')
    (u : ℕ → RealFourSpace → V) (B : ℝ), (∀ n, ContDiff ℝ ∞ (u n)) → (∀ n, tsupport (u n) ⊆ K') →
    (∀ n, integralJetNormSq K' (k + 1) (u n) ≤ B) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N,
      integralJetNormSq K' k (u (φ a) - u (φ b)) < ε := by
  induction k with
  | zero =>
    intro V _ _ _ K' hK' u B hu hs hB
    exact exists_subseq_integralJetNormSq_zero_sub_small hK' u B hu hs hB
  | succ k ih =>
    intro V _ _ _ K' hK' u B hu hs hB
    obtain ⟨φ1, hφ1, hc1⟩ := exists_subseq_integralJetNormSq_zero_sub_small hK' u B hu hs
      (fun n => (integralJetNormSq_mono_order hK' (hu n) (by omega)).trans (hB n))
    have hd : ∀ n, ContDiff ℝ ∞ (fderiv ℝ (u n)) := fun n => (contDiff_infty_iff_fderiv.mp (hu n)).2
    have hdd : ∀ n, Differentiable ℝ (u n) := fun n => (contDiff_infty_iff_fderiv.mp (hu n)).1
    obtain ⟨φ2, hφ2, hc2⟩ := ih hK' (fun n => fderiv ℝ (u (φ1 n))) B (fun n => hd (φ1 n))
      (fun n => (tsupport_fderiv_subset ℝ).trans (hs (φ1 n)))
      (fun n => by
        have := hB (φ1 n)
        rw [integralJetNormSq_succ hK' (hu (φ1 n)) (k + 1)] at this
        have := integralJetNormSq_nonneg K' 0 (u (φ1 n))
        linarith)
    refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, fun ε hε => ?_⟩
    obtain ⟨N1, hN1⟩ := hc1 (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := hc2 (ε / 2) (by positivity)
    refine ⟨max N1 N2, fun a ha b hb => ?_⟩
    have ha1 : φ2 a ≥ N1 := le_trans (le_max_left _ _) (ha.trans (hφ2.id_le a))
    have hb1 : φ2 b ≥ N1 := le_trans (le_max_left _ _) (hb.trans (hφ2.id_le b))
    have e1 := hN1 (φ2 a) ha1 (φ2 b) hb1
    have e2 := hN2 a (le_trans (le_max_right _ _) ha) b (le_trans (le_max_right _ _) hb)
    have hfd : fderiv ℝ (u (φ1 (φ2 a)) - u (φ1 (φ2 b))) =
        fderiv ℝ (u (φ1 (φ2 a))) - fderiv ℝ (u (φ1 (φ2 b))) :=
      funext fun x => fderiv_sub (hdd _ x) (hdd _ x)
    simp only [Function.comp]
    rw [integralJetNormSq_succ (f := u (φ1 (φ2 a)) - u (φ1 (φ2 b))) hK' ((hu _).sub (hu _)) k, hfd]
    linarith

end JetNormCompactness
end MonopoleEquations
