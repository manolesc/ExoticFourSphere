import Mathlib
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology Manifold
noncomputable section
namespace MonopoleEquations.PointwiseJetBound

theorem norm_iteratedFDeriv_iteratedFDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ∀ k l : ℕ, ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ l f) x‖ = ‖iteratedFDeriv ℝ (k + l) f x‖
  | 0, l => by rw [norm_iteratedFDeriv_zero, Nat.zero_add]
  | k + 1, l => by
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_iteratedFDeriv f x k (l + 1),
      show k + 1 + l = k + (l + 1) by omega]

theorem exists_contDiff_cutoff_eventuallyEq_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K K' : Set E} (hK : IsCompact K) (hsub : K ⊆ interior K') :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ interior K' ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨V₂, hV2o, hKV2, hV2c, hV2k⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_interior hsub
  obtain ⟨V₁, hV1o, hKV1, hV1c, -⟩ := exists_open_between_and_isCompact_closure hK hV2o hKV2
  obtain ⟨χ, hχ, -, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hV2o
    isClosed_closure hV1c
  refine ⟨χ, contMDiff_iff_contDiff.1 hχ, ?_, ?_, fun x hx => ?_⟩
  · refine HasCompactSupport.intro hV2k (fun y hy => ?_)
    rw [← Function.notMem_support, hsupp]
    exact fun h => hy (subset_closure h)
  · rw [tsupport, hsupp]; exact hV2c
  · filter_upwards [hV1o.mem_nhds (hKV1 hx)] with y hy
    exact (h1 y).1 (subset_closure hy)

theorem sq_setLIntegral_le {α : Type} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    (f : α → ℝ≥0∞) (hf : AEMeasurable f (μ.restrict S)) :
    (∫⁻ x in S, f x ∂μ) ^ 2 ≤ μ S * ∫⁻ x in S, f x ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := f) aemeasurable_const hf
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, univ_inter] at H
  calc (∫⁻ x in S, f x ∂μ) ^ 2
      ≤ (μ S ^ (1 / (2 : ℝ)) * (∫⁻ x in S, f x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (zero_le) H 2
    _ = μ S * ∫⁻ x in S, f x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ _), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num [ENNReal.rpow_two]

end MonopoleEquations.PointwiseJetBound
