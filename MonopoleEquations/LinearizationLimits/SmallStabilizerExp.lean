import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.LinearizationLimits.GroupActionDerivative
import MonopoleEquations.LinearizationLimits.CutoffInfinitesimalGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations

namespace SmallStabilizerLogarithm

theorem abs_re_le_norm (q : ℍ) : |q.re| ≤ ‖q‖ := by
  have h : q.re ^ 2 ≤ ‖q‖ ^ 2 := by
    rw [sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have := sq_le_sq.mp h; rwa [abs_norm] at this

theorem abs_realPartOnFactors_sub_one_lt {r s : ℕ} (g : GaugeAmbientAlgebra r s) (e : ℝ) (h : ‖g - 1‖ < e) (f : GaugeFactor r s) : |realPartOnFactors g f - 1| < e := by
  rcases f with i | j
  · have h1 : ‖(g - 1).1 i‖ ≤ ‖g - 1‖ := (norm_le_pi_norm ((g - 1).1) i).trans (norm_fst_le _)
    have h2 := abs_re_le_norm ((g - 1).1 i)
    have e2 : ((g - 1).1 i).re = realPartOnFactors g (Sum.inl i) - 1 := by simp [realPartOnFactors]
    rw [e2] at h2; linarith
  · have h1 : ‖(g - 1).2 j‖ ≤ ‖g - 1‖ := (norm_le_pi_norm ((g - 1).2) j).trans (norm_snd_le _)
    have h2 := Complex.abs_re_le_norm ((g - 1).2 j)
    have e2 : ((g - 1).2 j).re = realPartOnFactors g (Sum.inr j) - 1 := by simp [realPartOnFactors]
    rw [e2] at h2; linarith

end SmallStabilizerLogarithm

open SmallStabilizerLogarithm in
theorem stabilizerNearOneEqExp_of_gaugeCovariance [Fact CurvatureGaugeCovariant] : StabilizerNearOneEqExp := by
  intro r s V _ _ _ P τ hP
  set K : ℝ := (Fintype.card (GaugeAlgebraBasisIndex r s) : ℝ) with hK
  set Cρ : ℝ := ‖P.infinitesimalAction‖ with hCρ
  set η : ℝ := 1 / (4 * (K + 1) * (Cρ + 1)) with hηd
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hC0 : 0 ≤ Cρ := norm_nonneg _
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδη⟩ := Metric.continuousAt_iff.mp (Real.continuous_arccos.continuousAt (x := 1)) η hη
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  intro X _ _ _ _ _ _ 𝒜 B M c g hc hg hA hΦ ⟨a0, x0, hx0, hsm⟩
  have hρ := abs_realPartOnFactors_sub_one_lt (g a0 x0) _ hsm
  have hρ' : ∀ f, Real.arccos (realPartOnFactors (g a0 x0) f) ≤ η := by
    intro f
    have h1 := hδη (x := realPartOnFactors (g a0 x0) f) (by rw [Real.dist_eq]; exact (hρ f).trans_le (min_le_left _ _))
    rw [Real.dist_eq, Real.arccos_one, sub_zero, abs_of_nonneg (Real.arccos_nonneg _)] at h1
    exact h1.le
  have hgt : ∀ f, -1 < realPartOnFactors (g a0 x0) f := by
    intro f; have := (hρ f).trans_le (min_le_right _ _); rw [abs_lt] at this; linarith
  let cf : GaugeFactor r s → ℝ := fun f => arccosDivSqrtOneSubSq (realPartOnFactors (g a0 x0) f)
  refine ⟨cutoffInfinitesimalGauge cf g, cutoffInfinitesimalGauge_mem_smoothSections hg cf, fun a x hx => ?_⟩
  have hre : realPartOnFactors (g a x) = realPartOnFactors (g a0 x0) := realPartOnFactors_eq_of_realPart_eq (realPart_apply_eq_realPart_apply hc hg hA a x hx a0 x0 hx0)
  have hu := hg.mem_unitary a x hx
  have hexp : NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (cutoffInfinitesimalGauge cf g a x)) = g a x := by
    rw [cutoffInfinitesimalGauge_apply_of_mem cf g a x hx]
    exact exp_toGaugeAlgebra_ofGaugeAlgebra_mul_eq_self hu (by rw [hre]; exact hgt) cf (fun f => by rw [hre])
  refine ⟨?_, hexp.symm⟩
  have hcov := covariantDeriv_cutoffInfinitesimalGauge_eq_zero hc hg hA cf a x hx
  have hnorm : ‖P.infinitesimalAction (cutoffInfinitesimalGauge cf g a x)‖ < 1 / 2 := by
    have h1 : ‖cutoffInfinitesimalGauge cf g a x‖ ≤ K * η := by
      rw [cutoffInfinitesimalGauge_apply_of_mem cf g a x hx]
      exact norm_ofGaugeAlgebra_centralOfReal_mul_le hu cf (fun f => by rw [hre]) η (fun f => by rw [hre]; exact hρ' f)
    calc ‖P.infinitesimalAction (cutoffInfinitesimalGauge cf g a x)‖ ≤ Cρ * ‖cutoffInfinitesimalGauge cf g a x‖ := P.infinitesimalAction.le_opNorm _
      _ ≤ Cρ * (K * η) := mul_le_mul_of_nonneg_left h1 hC0
      _ < 1 / 2 := by
        rw [hηd, show Cρ * (K * (1 / (4 * (K + 1) * (Cρ + 1)))) = (Cρ * K) / (4 * (K + 1) * (Cρ + 1)) by
          ring, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hC0 hK0]
  have hfix : NormedSpace.exp (P.infinitesimalAction (cutoffInfinitesimalGauge cf g a x)) (c.matterField a x) = c.matterField a x := by
    rw [← groupAction_exp_toGaugeAlgebra hP, hexp]; exact (hΦ a hx).symm
  have hrho := apply_eq_zero_of_exp_apply_eq_self _ hnorm _ hfix
  show WithLp.toLp 2 (-covariantDeriv (M.frame a) (adjointConnection (c.potential a)) (cutoffInfinitesimalGauge cf g a) x, P.infinitesimalAction (cutoffInfinitesimalGauge cf g a x) (c.matterField a x)) = 0
  rw [hcov, hrho, neg_zero]; rfl

instance instFactSmallStabilizer [Fact CurvatureGaugeCovariant] : Fact StabilizerNearOneEqExp := ⟨stabilizerNearOneEqExp_of_gaugeCovariance⟩

end MonopoleEquations
