import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraExponentialDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations.FibreAlgebraExponential
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

theorem exists_mem_nhds_injOn_of_hasStrictFDerivAt_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E}
    (hf : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0) :
    ∃ S ∈ 𝓝 (0 : E), ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := by
  refine ⟨_, hf.eventually_left_inverse, fun x hx y hy hxy ↦ ?_⟩
  simp only [Set.mem_setOf_eq] at hx hy
  rw [← hx, ← hy, hxy]

theorem hasStrictFDerivAt_exp_zero_id :
    HasStrictFDerivAt (NormedSpace.exp : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s)
      ((ContinuousLinearEquiv.refl ℝ (GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s) 0 :=
  (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := GaugeAmbientAlgebra r s)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

theorem exp_neg_mul_exp_and_exp_mul_exp_neg (x : GaugeAmbientAlgebra r s) :
    NormedSpace.exp (-x) * NormedSpace.exp x = 1 ∧ NormedSpace.exp x * NormedSpace.exp (-x) = 1 := by
  have hr := NormedSpace.expSeries_radius_eq_top ℝ (GaugeAmbientAlgebra r s)
  constructor
  · rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl x).neg_left)
      (hr.symm ▸ edist_lt_top _ _) (hr.symm ▸ edist_lt_top _ _), neg_add_cancel, NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) ((Commute.refl x).neg_right)
      (hr.symm ▸ edist_lt_top _ _) (hr.symm ▸ edist_lt_top _ _), add_neg_cancel, NormedSpace.exp_zero]

section
variable [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary)
include hP

theorem mul_mk_one (w : FibreAlgebra r s V) : w.mul (FibreAlgebra.mk 1 1 1 1) = w := by
  rw [mul_eq_mk, gaugePart_mk hP, adjointPart_mk hP, positivePart_mk hP, negativePart_mk hP, mul_one, mul_one, mul_one, mul_one, (mk_projections_and_star_inner hP).2.1]

theorem hasStrictFDerivAt_exp_apply_one (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w') :
    HasStrictFDerivAt (fun η ↦ NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V))
      ((ContinuousLinearEquiv.refl ℝ (FibreAlgebra r s V) : FibreAlgebra r s V ≃L[ℝ] FibreAlgebra r s V) : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) 0 := by
  have h0 : HasStrictFDerivAt (NormedSpace.exp : (FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) → _)
      (1 : (FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) →L[ℝ] (FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V)) (L 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  have h1 := (ContinuousLinearMap.apply ℝ (FibreAlgebra r s V) (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V)).hasStrictFDerivAt.comp 0
    (h0.comp 0 L.hasStrictFDerivAt)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun η ↦ ?_)
  show L η (FibreAlgebra.mk 1 1 1 1) = η
  rw [hL, mul_mk_one hP]

theorem eq_infinitesimalToFibreAlgebra_of_exp_apply_one_eq (L : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V) (hL : ∀ w w', L w w' = w.mul w') :
    ∃ ε > 0, ∀ η : FibreAlgebra r s V, ‖η‖ < ε → ∀ g ∈ unitary (GaugeAmbientAlgebra r s),
      NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1) = P.gaugeToFibreAlgebra g → η = P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart) := by
  obtain ⟨SA, hSA, injA⟩ := exists_mem_nhds_injOn_of_hasStrictFDerivAt_id (hasStrictFDerivAt_exp_zero_id (r := r) (s := s))
  obtain ⟨SE, hSE, injE⟩ := exists_mem_nhds_injOn_of_hasStrictFDerivAt_id (hasStrictFDerivAt_exp_apply_one hP L hL)
  obtain ⟨π, hπ⟩ := (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).1
  obtain ⟨J, hJ⟩ := (exists_continuousLinear_and_contDiff_gaugeToFibreAlgebra hP).2.2.1
  let f3 : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s := QuaternionStarNorm.starContinuousLinearMap ∘L π
  let f4 : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V := J ∘L InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L π
  have m1 : π ⁻¹' SA ∈ 𝓝 (0 : FibreAlgebra r s V) := (π.continuous.tendsto' 0 0 (map_zero π)) hSA
  have m2 : (-π) ⁻¹' SA ∈ 𝓝 (0 : FibreAlgebra r s V) := ((-π).continuous.tendsto' 0 0 (map_zero _)) hSA
  have m3 : f3 ⁻¹' SA ∈ 𝓝 (0 : FibreAlgebra r s V) := (f3.continuous.tendsto' 0 0 (map_zero _)) hSA
  have m4 : f4 ⁻¹' SE ∈ 𝓝 (0 : FibreAlgebra r s V) := (f4.continuous.tendsto' 0 0 (map_zero _)) hSE
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (inter_mem (inter_mem hSE m1) m2) m3) m4)
  refine ⟨ε, hε, fun η hη g hg hE ↦ ?_⟩
  obtain ⟨⟨⟨⟨n0, n1⟩, n2⟩, n3⟩, n4⟩ := hball (mem_ball_zero_iff.2 hη)
  have n1' : η.gaugePart ∈ SA := by simpa only [Set.mem_preimage, hπ] using n1
  have n2' : -η.gaugePart ∈ SA := by
    simpa only [Set.mem_preimage, ContinuousLinearMap.neg_apply, hπ] using n2
  have n3' : star η.gaugePart ∈ SA := by
    simpa only [Set.mem_preimage, f3, ContinuousLinearMap.coe_comp', Function.comp_apply, hπ,
      QuaternionStarNorm.starContinuousLinearMap_apply] using n3
  have n4' : P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart) ∈ SE := by
    simpa only [Set.mem_preimage, f4, ContinuousLinearMap.coe_comp', Function.comp_apply, hπ, hJ] using n4
  have e1 : NormedSpace.exp η.gaugePart = g := by rw [← gaugePart_exp_apply_one hP L hL η, hE, gaugeToFibreAlgebra_eq_mk, gaugePart_mk hP]
  have h3 : g * NormedSpace.exp (-η.gaugePart) = 1 := by rw [← e1, (exp_neg_mul_exp_and_exp_mul_exp_neg η.gaugePart).2]
  have e2 : star g = NormedSpace.exp (-η.gaugePart) := by
    calc star g = star g * (g * NormedSpace.exp (-η.gaugePart)) := by rw [h3, mul_one]
      _ = star g * g * NormedSpace.exp (-η.gaugePart) := (mul_assoc _ _ _).symm
      _ = NormedSpace.exp (-η.gaugePart) := by rw [Unitary.star_mul_self_of_mem hg, one_mul]
  have e3 : NormedSpace.exp (star η.gaugePart) = NormedSpace.exp (-η.gaugePart) := by
    rw [← NormedSpace.star_exp, e1, e2]
  have hskew : star η.gaugePart = -η.gaugePart := injA _ n3' _ n2' e3
  have e4 : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart) = η.gaugePart := InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hskew
  have e5 : NormedSpace.exp (L (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra η.gaugePart))) (FibreAlgebra.mk 1 1 1 1) =
      NormedSpace.exp (L η) (FibreAlgebra.mk 1 1 1 1) := by
    rw [exp_infinitesimalToFibreAlgebra_apply_one hP L hL, e4, e1, hE]
  exact (injE _ n4' _ n0 e5).symm

end
end MonopoleEquations.FibreAlgebraExponential
