import MonopoleEquations.ProductDecompositionDegree.ConstantCentralGaugeAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantCentralGauge
variable {r s : ℕ}

def factorCircle (b₀ : Fin s) (θ : ℝ) : GaugeAmbientAlgebra r s := NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s))

theorem factorCircle_fst (b₀ : Fin s) (θ : ℝ) : (factorCircle (r := r) b₀ θ).1 = 1 := by
  have h : (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s))).1 =
      NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)).1 :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (RingHom.fst (Fin r → ℍ) (Fin s → ℂ)) continuous_fst _
      ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)
  have h0 : (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)).1 = 0 := by
    funext a
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst]
    ext <;> simp [imaginaryQuaternion, InfinitesimalGaugeAlgebra.basisVector]
  rw [h0, NormedSpace.exp_zero] at h
  exact h

theorem factorCircle_snd_of_ne (b₀ : Fin s) (θ : ℝ) {b : Fin s} (hb : b ≠ b₀) : (factorCircle (r := r) b₀ θ).2 b = 1 := by
  have h : (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s))).2 b =
      NormedSpace.exp ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)).2 b) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
      ((Pi.evalRingHom (fun _ : Fin s => ℂ) b).comp (RingHom.snd (Fin r → ℍ) (Fin s → ℂ)))
      ((continuous_apply b).comp continuous_snd) _
      ((NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)).symm ▸ edist_lt_top _ _)
  have h0 : (InfinitesimalGaugeAlgebra.toGaugeAlgebra (θ • InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)).2 b = 0 := by
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd]
    apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.basisVector, hb]
  rw [h0, NormedSpace.exp_zero] at h
  exact h

theorem factorCircle_mul_comm (b₀ : Fin s) (θ : ℝ) (y : GaugeAmbientAlgebra r s) : factorCircle b₀ θ * y = y * factorCircle b₀ θ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => mul_comm _ _)
  simp [factorCircle_fst]

theorem factorCircle_mem_unitary (b₀ : Fin s) (θ : ℝ) : factorCircle (r := r) b₀ θ ∈ unitary (GaugeAmbientAlgebra r s) := exp_toGaugeAlgebra_mem_unitary _

theorem res_factorCircle_of_not_mem_range {s₁ : ℕ} {σ : Fin s₁ → Fin s} {b₀ : Fin s} (hb : b₀ ∉ Set.range σ) (θ : ℝ) :
    GaugeAmbientAlgebra.restrict σ (factorCircle (r := r) b₀ θ) = 1 := by
  refine Prod.ext (factorCircle_fst b₀ θ) (funext fun b' => ?_)
  exact factorCircle_snd_of_ne b₀ θ fun h => hb ⟨b', h⟩

theorem groupAction_factorCircle {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) (b₀ : Fin s)
    (hJ : Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) * Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) = -1) (θ : ℝ) :
    Q.groupAction (factorCircle b₀ θ) = Real.cos θ • 1 + Real.sin θ • Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) := by
  rw [factorCircle, hQ.groupAction_exp, map_smul]
  set J := Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀) : InfinitesimalGaugeAlgebra r s)
  let f := Complex.liftAux J hJ
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have h1 : f (NormedSpace.exp ((θ : ℂ) * Complex.I)) = NormedSpace.exp (f ((θ : ℂ) * Complex.I)) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) f hf _
      ((NormedSpace.expSeries_radius_eq_top ℝ ℂ).symm ▸ edist_lt_top _ _)
  have h2 : f ((θ : ℂ) * Complex.I) = θ • J := by
    rw [Complex.liftAux_apply]; simp
  rw [h2, ← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, Complex.liftAux_apply] at h1
  rw [← h1, Algebra.algebraMap_eq_smul_one]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem exists_cos_sin_eq_of_sq_add_sq (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ∃ θ, Real.cos θ = a ∧ Real.sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hn : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨Complex.arg z, ?_, ?_⟩
  · rw [Complex.cos_arg hz, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

end ConstantCentralGauge
end MonopoleEquations
