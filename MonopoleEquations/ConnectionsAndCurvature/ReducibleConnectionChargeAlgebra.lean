import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ReducibleConnectionCharge
variable {r s : ℕ}

theorem ofGaugeAlgebra_eq_half_sub_star (x : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((1 / 2 : ℝ) • (x - star x)) := by
  conv_lhs => rw [← InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra x), InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star]

theorem ofGaugeAlgebra_eq_zero_of_star_eq {x : GaugeAmbientAlgebra r s} (h : star x = x) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra x = 0 := by
  rw [ofGaugeAlgebra_eq_half_sub_star, h, sub_self, smul_zero, map_zero]

theorem ofGaugeAlgebra_mul_mul_star (k h : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (k * h * star k) = InfinitesimalGaugeAlgebra.adjointAction k (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) := by
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, ofGaugeAlgebra_eq_half_sub_star]
  congr 1
  simp only [star_mul, star_star, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun p : SpinGaugeMonoid r s => p.2.2) hk.1, congrArg (fun p : SpinGaugeMonoid r s => p.2.2) hk.2⟩

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [Quaternion.re_mul]; ring

theorem directionalDeriv_eq_of_gaugeTransform_eq {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (hd : DifferentiableAt ℝ g x)
    (hu : ∀ᶠ y in 𝓝 x, g y ∈ unitary (GaugeAmbientAlgebra r s)) (hA : gaugeTransform e g A x = A x) (i : Fin 4) :
    e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * g x := by
  have h1 := congrArg (fun w : CotangentTensor (InfinitesimalGaugeAlgebra r s) => InfinitesimalGaugeAlgebra.toGaugeAlgebra (w i)) hA
  simp only [gaugeTransform] at h1
  have hsk := (star_fderiv_mul_star_eq_neg_of_unitary hd.hasFDerivAt hu (e.basisVector i x)).1
  have hsk' : star (e.directionalDeriv i g x * star (g x)) = -(e.directionalDeriv i g x * star (g x)) := hsk
  rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hsk'] at h1
  have hgu := hu.self_of_nhds
  have h2 := congrArg (fun y : GaugeAmbientAlgebra r s => y * g x) h1
  simp only [sub_mul, mul_assoc, Unitary.star_mul_self_of_mem hgu, mul_one] at h2
  rw [← h2]; abel

theorem eq_re_of_imCoords_eq_zero {p : ℍ} (h : ∀ m, imCoords p m = 0) : p = (p.re : ℍ) := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp [imCoords] at h0 h1 h2
  ext <;> simp [h0, h1, h2]

theorem sum_sq_mul_sum_sq_eq_sq_of_bracket_eq_zero (w η : InfinitesimalGaugeAlgebra r s) (f : Fin r) (h : InfinitesimalGaugeAlgebra.bracket w η = 0) :
    (∑ k, w (.inl (f, k)) ^ 2) * (∑ k, η (.inl (f, k)) ^ 2) =
      (∑ k, w (.inl (f, k)) * η (.inl (f, k))) ^ 2 := by
  have hc : crossProduct (fun l => w (.inl (f, l))) (fun l => η (.inl (f, l))) = 0 := by
    funext k
    have := congrArg (fun ζ : InfinitesimalGaugeAlgebra r s => ζ (.inl (f, k))) h
    simp only [InfinitesimalGaugeAlgebra.bracket_inl] at this
    simp only [Pi.zero_apply]
    have h0 : (0 : InfinitesimalGaugeAlgebra r s) (.inl (f, k)) = 0 := rfl
    linarith
  have key := cross_dot_cross (fun l => w (.inl (f, l))) (fun l => η (.inl (f, l)))
    (fun l => w (.inl (f, l))) (fun l => η (.inl (f, l)))
  rw [hc] at key
  simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at key
  have e2 : ∑ x, η (.inl (f, x)) * w (.inl (f, x)) = ∑ x, w (.inl (f, x)) * η (.inl (f, x)) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e2] at key
  simp only [sq]
  linarith

end ReducibleConnectionCharge
end MonopoleEquations
