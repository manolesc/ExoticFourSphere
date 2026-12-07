import MonopoleEquations.ProductDecompositionDegree.GaugeExponentialContinuity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeExponential

theorem exp_snd_apply {r s : ℕ} (b₀ : Fin s) (g : GaugeAmbientAlgebra r s) :
    (NormedSpace.exp g).2 b₀ = NormedSpace.exp (g.2 b₀) := by
  let f : GaugeAmbientAlgebra r s →+* ℂ := (Pi.evalRingHom (fun _ : Fin s => ℂ) b₀).comp (RingHom.snd _ _)
  have hf : Continuous f := (continuous_apply b₀).comp continuous_snd
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf g
    ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)

theorem fderiv_cexp_smul_I (ψ : RealFourSpace → ℝ) (x v : RealFourSpace) (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (fun y => Complex.exp (ψ y • Complex.I)) x v =
      Complex.exp (ψ x • Complex.I) * (fderiv ℝ ψ x v • Complex.I) := by
  have h := (hψ.hasFDerivAt.smul_const Complex.I).cexp
  rw [h.fderiv]
  simp [smul_eq_mul]

theorem exp_toGaugeAlgebra_snd_eq_cexp {r s : ℕ} (b₀ : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) :
    NormedSpace.exp ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b₀) = Complex.exp (InfinitesimalGaugeAlgebra.circleFactorCoord b₀ ξ • Complex.I) := by
  rw [← Complex.exp_eq_exp_ℂ]
  congr 1
  apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, InfinitesimalGaugeAlgebra.circleFactorCoord]

theorem covariantDeriv_g_eq_add_commutator {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V)
    (Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s) (hLg : ∀ w, Lg w = w.gaugePart)
    (hmk : ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g) (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V)
    (x : RealFourSpace) (i : Fin 4) :
    (P.fibreAlgebraCovariantDeriv e A w x i).gaugePart = (e.directionalDeriv i w x).gaugePart + (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * (w x).gaugePart - (w x).gaugePart * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) := by
  show FibreAlgebra.gaugePart (e.directionalDeriv i w x + ((FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i)).mul (w x) -
    (w x).mul (FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i)))) = _
  rw [← hLg, map_add, map_sub, hLg, hLg, hLg, FibreAlgebra.mul, FibreAlgebra.mul, hmk, hmk, hmk]

end GaugeExponential
end MonopoleEquations
