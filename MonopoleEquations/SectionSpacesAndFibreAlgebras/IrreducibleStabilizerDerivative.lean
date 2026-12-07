import MonopoleEquations.SectionSpacesAndFibreAlgebras.IrreducibleStabilizerFibreAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace IrreducibleStabilizer
variable {r s : ℕ}

theorem fderiv_eq_zero_of_directionalDeriv_mul_star_eq_zero (e : Frame) {U : Set RealFourSpace} (he : e.IsSmoothOn U) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {x : RealFourSpace} (hx : x ∈ U)
    (h : ∀ i, InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i g x * star (g x)) = 0) : fderiv ℝ g x = 0 := by
  have hd : DifferentiableAt ℝ g x := he.differentiableAt hg hx
  have hdi : ∀ i, e.directionalDeriv i g x = 0 := by
    intro i
    have hs : DifferentiableAt ℝ (fun y => GaugeAlgebraBracketFormulas.starCLM (g y)) x :=
      GaugeAlgebraBracketFormulas.starCLM.differentiableAt.comp x hd
    have h1 : e.directionalDeriv i (fun y => g y * GaugeAlgebraBracketFormulas.starCLM (g y)) x = 0 := by
      rw [Frame.directionalDeriv_congr (show (fun y => g y * GaugeAlgebraBracketFormulas.starCLM (g y)) =ᶠ[𝓝 x] fun _ => (1 : GaugeAmbientAlgebra r s) from
        eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => by
          show g y * GaugeAlgebraBracketFormulas.starCLM (g y) = 1
          rw [GaugeAlgebraBracketFormulas.starCLM_apply]; exact Unitary.mul_star_self_of_mem (hu y hy))]
      simp
    rw [Frame.directionalDeriv_mul hd hs, Frame.directionalDeriv_continuousLinearMap GaugeAlgebraBracketFormulas.starCLM hd i, GaugeAlgebraBracketFormulas.starCLM_apply,
      GaugeAlgebraBracketFormulas.starCLM_apply] at h1
    have hX : star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) := by
      rw [star_mul, star_star]
      exact eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact h1)
    have hX0 : e.directionalDeriv i g x * star (g x) = 0 := by
      rw [← InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hX, h i, map_zero]
    calc e.directionalDeriv i g x = e.directionalDeriv i g x * (star (g x) * g x) := by
          rw [Unitary.star_mul_self_of_mem (hu x hx), mul_one]
      _ = e.directionalDeriv i g x * star (g x) * g x := by rw [mul_assoc]
      _ = 0 := by rw [hX0, zero_mul]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.zero_apply, ← he.frame_apply_coframe hx w, Frame.apply_eq_sum_basisVector, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, show fderiv ℝ g x (e.basisVector i x) = e.directionalDeriv i g x from rfl, hdi i, smul_zero]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem negDerivMulStar_covDeriv_eq_zero_of_fderiv_eq_zero (H : MkProjectionsEq r s V) {Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hLg : ∀ w, Lg w = w.gaugePart)
    (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {f : RealFourSpace → FibreAlgebra r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    {x : RealFourSpace} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) {g0 : RealFourSpace → GaugeAmbientAlgebra r s}
    (hfg : ∀ y ∈ U, (f y).gaugePart = g0 y) (hd : fderiv ℝ g0 x = 0) (hc : ∀ h, g0 x * h = h * g0 x) :
    FibreAlgebra.negDerivMulStar (P.fibreAlgebraCovariantDeriv e A f x) (f x) = 0 := by
  have mul_g : ∀ w w' : FibreAlgebra r s V, (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := fun w w' => (H _ _ _ _).1
  have key : ∀ i, Lg (e.directionalDeriv i f x) = 0 := by
    intro i
    rw [← Frame.directionalDeriv_continuousLinearMap Lg hf i, Frame.directionalDeriv_congr (show (fun y => Lg (f y)) =ᶠ[𝓝 x] g0 from
      eventually_of_mem (hU.mem_nhds hx) fun y hy => by show Lg (f y) = g0 y; rw [hLg]; exact hfg y hy) i]
    show fderiv ℝ g0 x _ = 0
    rw [hd]; rfl
  have hgi : ∀ i, ((P.fibreAlgebraCovariantDeriv e A f x) i).gaugePart = 0 := by
    intro i
    rw [← hLg]
    show Lg (e.directionalDeriv i f x + ((FibreAlgebra.mk _ _ _ _ : FibreAlgebra r s V).mul (f x) - (f x).mul (FibreAlgebra.mk _ _ _ _))) = 0
    rw [map_add, map_sub, key i, hLg, hLg, mul_g, mul_g, hfg x hx, hc, sub_self, add_zero]
  unfold FibreAlgebra.negDerivMulStar
  refine withLp_prod_ext ?_ ?_
  · ext i; simp [hgi i]
  · simp

end IrreducibleStabilizer
end MonopoleEquations
