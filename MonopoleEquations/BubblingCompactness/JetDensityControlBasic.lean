import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace JetDensityControlLocalization
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem iteratedCovariantDerivNormSq_zero (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem contDiffOn_associatedConnection (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) {A : GaugePotential r s} {U : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (associatedConnection ρ A) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => A x i) U := by
    have := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA
    exact this
  exact ρ.contDiff.comp_contDiffOn h1

theorem associatedConnection_isMetricOn {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W} (hρ : IsSkewAdjointRepresentation ρ) {A : GaugePotential r s} {U : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A U) : (associatedConnection ρ A).IsMetricOn U :=
  ⟨contDiffOn_associatedConnection ρ hA, fun _ _ i v w => hρ.inner_apply_left_eq_neg (A _ i) v w⟩
end

theorem norm_fieldStrength_sq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖fieldStrength e A x‖ ^ 2 = ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => PiLp.norm_sq_eq_of_L2 _ _

theorem fieldSpinorJetNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (x : RealFourSpace) :
    fieldSpinorJetNormSq ρ e A ψ 0 x = (∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2) + iteratedCovariantDerivNormSq e (associatedConnection ρ A) 1 ψ x := by
  simp only [fieldSpinorJetNormSq, iteratedCovariantDerivNormSq_zero]

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k : ℕ} {K K' : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hK : K ≤ K') : FrameBoundedOn e S' k K' := fun x hx =>
  ⟨(h x (hS hx)).1.trans hK, fun j hj => ((h x (hS hx)).2 j hj).trans hK⟩

theorem isSmoothOn_mono {e : Frame} {S S' : Set RealFourSpace} (h : e.IsSmoothOn S) (ho : IsOpen S')
    (hS : S' ⊆ S) : e.IsSmoothOn S' := ⟨ho, h.contDiffOn.mono hS, fun x hx => h.isInvertible x (hS hx)⟩

theorem lt_of_ball_two_mul_subset_ball {x y : RealFourSpace} {ρ R : ℝ} (hρ : 0 < ρ) (h : ball y (2 * ρ) ⊆ ball x R) : ρ < R := by
  set v : RealFourSpace := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have h1 : y + ρ • v ∈ ball x R := h (by
    rw [mem_ball, dist_eq_norm]; simp [norm_smul, hv, abs_of_pos hρ]; linarith)
  have h2 : y - ρ • v ∈ ball x R := h (by
    rw [mem_ball, dist_eq_norm]; simp [norm_smul, hv, abs_of_pos hρ]; linarith)
  have h3 : dist (y + ρ • v) (y - ρ • v) = 2 * ρ := by
    rw [dist_eq_norm]
    have : y + ρ • v - (y - ρ • v) = (2 * ρ) • v := by
      rw [mul_smul]; simp [two_smul]
    rw [this, norm_smul, hv]; simp [abs_of_pos hρ]
  have := dist_triangle (y + ρ • v) x (y - ρ • v)
  rw [mem_ball] at h1 h2
  rw [dist_comm] at h2
  linarith

theorem setIntegral_le_of_subset_of_nonneg {f : RealFourSpace → ℝ} {S T : Set RealFourSpace} (hT : MeasurableSet T) (hi : IntegrableOn f T)
    (h0 : ∀ y ∈ T, 0 ≤ f y) (hST : S ⊆ T) : (∫ y in S, f y) ≤ ∫ y in T, f y :=
  setIntegral_mono_set hi ((ae_restrict_iff' hT).2 (Eventually.of_forall h0)) hST.eventuallyLE

end JetDensityControlLocalization
end MonopoleEquations
