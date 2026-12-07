import MonopoleEquations.RoundFourSphere.ParallelTransportUnitarity
open scoped Topology
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ParallelTransportEquation
variable {r s : ℕ}

theorem norm_toGaugeAlgebra_le (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ‖ ≤ ‖ξ‖ := by
  have hsq : ‖ξ‖ ^ 2 = (∑ a : Fin r, ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2) + ∑ c : Fin s, ξ (.inr c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Real.norm_eq_abs, sq_abs]
  have hA : 0 ≤ ∑ a : Fin r, ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ ∑ c : Fin s, ξ (.inr c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun c => ?_⟩
  · have h1 : ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a‖ ^ 2 = ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
      simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion, quaternionMk]
    have h2 : ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2 ≤ ∑ a : Fin r, ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2 :=
      Finset.single_le_sum (f := fun a => ∑ k : Fin 3, ξ (.inl (a, k)) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [norm_nonneg ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a), norm_nonneg ξ]
  · have h1 : ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 c‖ ^ 2 = ξ (.inr c) ^ 2 := by
      rw [Complex.sq_norm]; simp [InfinitesimalGaugeAlgebra.toGaugeAlgebra, Complex.normSq_apply, sq]
    have h2 : ξ (.inr c) ^ 2 ≤ ∑ c : Fin s, ξ (.inr c) ^ 2 :=
      Finset.single_le_sum (f := fun c => ξ (.inr c) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
    nlinarith [norm_nonneg ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 c), norm_nonneg ξ]

theorem norm_sub_le_integral_norm_sub {b b' : ℝ → InfinitesimalGaugeAlgebra r s} (hb : ContinuousOn b (Icc 0 1)) (hb' : ContinuousOn b' (Icc 0 1))
    {T S : ℝ → GaugeAmbientAlgebra r s} (hT : IsParallelTransportSolution b T) (hS : IsParallelTransportSolution b' S) :
    ‖T 1 - S 1‖ ≤ ∫ σ in (0 : ℝ)..1, ‖b σ - b' σ‖ := by
  set f : ℝ → GaugeAmbientAlgebra r s := fun τ => star (S τ) * T τ with hf
  set f' : ℝ → GaugeAmbientAlgebra r s := fun τ => star (S τ) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' τ - b τ) * T τ with hf'
  have hd : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' σ) (Icc 0 1) σ := fun σ hσ => by
    have h := hasDerivWithinAt_star_mul (hS.2 σ hσ) (hT.2 σ hσ)
    convert h using 1
    simp only [hf', map_sub]
    rw [star_mul, star_neg, star_toGaugeAlgebra]; noncomm_ring
  have hTc : ContinuousOn T (Icc 0 1) := fun σ hσ => (hT.2 σ hσ).continuousWithinAt
  have hSc : ContinuousOn S (Icc 0 1) := fun σ hσ => (hS.2 σ hσ).continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 1) := fun σ hσ => (hd σ hσ).continuousWithinAt
  have hf'c : ContinuousOn f' (Icc 0 1) :=
    ((ParallelTransportIntegralEquation.starL.continuous.comp_continuousOn hSc).mul
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp_continuousOn (hb'.sub hb))).mul hTc
  have hint : ∫ σ in (0 : ℝ)..1, f' σ = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hfc
      (fun σ hσ => ((hd σ (Ioo_subset_Icc_self hσ)).hasDerivAt
        (Icc_mem_nhds hσ.1 hσ.2)).hasDerivWithinAt)
      (hf'c.intervalIntegrable_of_Icc zero_le_one)
  have hbound : ‖∫ σ in (0 : ℝ)..1, f' σ‖ ≤ ∫ σ in (0 : ℝ)..1, ‖b σ - b' σ‖ := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun σ hσ => ?_)
      ((hb.sub hb').norm.intervalIntegrable_of_Icc zero_le_one)
    have hσ' : σ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hσ
    have hu1 : star (S σ) ∈ unitary (GaugeAmbientAlgebra r s) := Unitary.star_mem (mem_unitary_of_isParallelTransportSolution hS σ hσ')
    have hu2 := mem_unitary_of_isParallelTransportSolution hT σ hσ'
    calc ‖f' σ‖ = ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra (b' σ - b σ)‖ := by
          simp only [hf']
          rw [norm_mul_unitary hu2, norm_unitary_mul hu1]
      _ ≤ ‖b' σ - b σ‖ := norm_toGaugeAlgebra_le _
      _ = ‖b σ - b' σ‖ := norm_sub_rev _ _
  have hS1 := mem_unitary_of_isParallelTransportSolution hS 1 ⟨zero_le_one, le_rfl⟩
  have he : T 1 - S 1 = S 1 * (f 1 - f 0) := by
    simp only [hf, hS.1, hT.1, star_one, mul_one]
    rw [mul_sub, ← mul_assoc, (Unitary.mem_iff.mp hS1).2, one_mul, mul_one]
  rw [he, norm_unitary_mul hS1, ← hint]
  exact hbound

theorem isParallelTransportSolution_comp {b : ℝ → InfinitesimalGaugeAlgebra r s} {T : ℝ → GaugeAmbientAlgebra r s} (hT : IsParallelTransportSolution b T) (φ φ' : ℝ → ℝ)
    (hφ : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hd : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' σ) (Icc 0 1) σ) :
    IsParallelTransportSolution (fun σ => φ' σ • b (φ σ)) (fun σ => T (φ σ) * star (T (φ 0))) := by
  have h0 : φ 0 ∈ Icc (0 : ℝ) 1 := hφ ⟨le_rfl, zero_le_one⟩
  refine ⟨(Unitary.mem_iff.mp (mem_unitary_of_isParallelTransportSolution hT _ h0)).2, fun σ hσ => ?_⟩
  have h := ((hT.2 (φ σ) (hφ hσ)).scomp σ (hd σ hσ) hφ).mul_const (star (T (φ 0)))
  refine h.congr_deriv ?_
  simp only [map_smul, smul_mul_assoc, neg_mul, smul_neg, mul_assoc]

theorem adjointAction_eq_ofGaugeAlgebra_mul_star (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]

theorem star_deriv_mul_star_eq_neg_of_unitary {g g' : ℝ → GaugeAmbientAlgebra r s}
    (hg : ∀ σ ∈ Icc (0 : ℝ) 1, g σ ∈ unitary (GaugeAmbientAlgebra r s) ∧ HasDerivWithinAt g (g' σ) (Icc 0 1) σ)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : star (g' σ * star (g σ)) = -(g' σ * star (g σ)) := by
  have h1 := (hg σ hσ).2.mul (hasDerivWithinAt_star (hg σ hσ).2)
  have h2 : HasDerivWithinAt (fun τ => g τ * star (g τ)) 0 (Icc 0 1) σ :=
    (hasDerivWithinAt_const σ (Icc (0 : ℝ) 1) (1 : GaugeAmbientAlgebra r s)).congr
      (fun τ hτ => (Unitary.mem_iff.mp (hg τ hτ).1).2) (Unitary.mem_iff.mp (hg σ hσ).1).2
  have h3 := (uniqueDiffOn_Icc zero_lt_one σ hσ).eq_deriv _ h1 h2
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_right h3

theorem isParallelTransportSolution_gaugeTransform {b : ℝ → InfinitesimalGaugeAlgebra r s} {T : ℝ → GaugeAmbientAlgebra r s} (hT : IsParallelTransportSolution b T) (g g' : ℝ → GaugeAmbientAlgebra r s)
    (hg : ∀ σ ∈ Icc (0 : ℝ) 1, g σ ∈ unitary (GaugeAmbientAlgebra r s) ∧ HasDerivWithinAt g (g' σ) (Icc 0 1) σ) :
    IsParallelTransportSolution (fun σ => InfinitesimalGaugeAlgebra.adjointAction (g σ) (b σ) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g' σ * star (g σ)))
      (fun σ => g σ * T σ * star (g 0)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, fun σ hσ => ?_⟩
  · show g 0 * T 0 * star (g 0) = 1
    rw [hT.1, mul_one]; exact (Unitary.mem_iff.mp (hg 0 h0).1).2
  have h := ((hg σ hσ).2.mul (hT.2 σ hσ)).mul_const (star (g 0))
  refine h.congr_deriv ?_
  set u := g σ
  set B := InfinitesimalGaugeAlgebra.toGaugeAlgebra (b σ)
  have hu : star u * u = 1 := (Unitary.mem_iff.mp (hg σ hσ).1).1
  have hsk1 : star (u * B * star u) = -(u * B * star u) := by
    rw [star_mul, star_mul, star_star, star_toGaugeAlgebra]; noncomm_ring
  have hsk2 := star_deriv_mul_star_eq_neg_of_unitary hg hσ
  have ht : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction u (b σ) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g' σ * star u)) = u * B * star u - g' σ * star u := by
    rw [map_sub, adjointAction_eq_ofGaugeAlgebra_mul_star, InfinitesimalActionBracket.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hsk1, InfinitesimalActionBracket.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hsk2]
  rw [ht]
  have key : (u * B * star u - g' σ * star u) * u = u * B - g' σ := by
    rw [sub_mul, mul_assoc (u * B), mul_assoc (g' σ), hu, mul_one, mul_one]
  symm
  calc -(u * B * star u - g' σ * star u) * (u * T σ * star (g 0))
      = -(((u * B * star u - g' σ * star u) * u) * T σ * star (g 0)) := by noncomm_ring
    _ = _ := by rw [key]; noncomm_ring

end ParallelTransportEquation
end MonopoleEquations
