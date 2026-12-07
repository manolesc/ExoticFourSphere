import MonopoleEquations.RadialAndCylinderGauges.DbarTopOrderEstimate
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

namespace NonlinearDbarData
variable {ρ' K M β : ℝ} {j : ℕ} (d : NonlinearDbarData ρ' K M β j)

theorem integral_pow_four_iteratedFDerivNorm_succ_le {i : ℕ} {r2 X : ℝ} (hr2 : r2 < ρ')
    (hD : ∀ τ : Fin (i + 1) → Bool, ∫ z in ball d.center r2, ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution z‖ ^ 4 ≤ X) :
    ∫ z in ball d.center r2, iteratedFDerivNorm (i + 1) d.solution z ^ 4 ≤ (2 ^ (i + 1)) ^ 3 * (2 ^ (i + 1) * X) := by
  have h := setIntegral_ball_le_of_le_mul_sum (ι := Fin (i + 1) → Bool) (φ := fun z => iteratedFDerivNorm (i + 1) d.solution z ^ 4)
    (g := fun τ z => ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution z‖ ^ 4) (c := (2 ^ (i + 1)) ^ 3) (B := X)
    (integrableOn_ball_of_continuousOn_ball_of_lt hr2 ((continuousOn_iteratedFDerivNorm isOpen_ball d.contDiffOn_solution _).pow 4))
    (fun τ => integrableOn_ball_of_continuousOn_ball_of_lt hr2 ((contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution _ _).continuousOn.norm.pow 4))
    (by positivity) ?_ hD
  · rwa [card_fun_fin_bool] at h
  intro z hz
  have hz' : z ∈ ball d.center ρ' := ball_subset_ball hr2.le hz
  have h1 := iteratedFDerivNorm_le_sum_norm_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution (i + 1) hz'
  have h2 := pow_four_sum_le_card_pow_three_mul_sum_pow_four (fun τ : Fin (i + 1) → Bool => ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution z‖)
  rw [card_fun_fin_bool] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 4).trans h2

end NonlinearDbarData

theorem exists_bound_iteratedFDerivNorm_succ (hD : DbarInteriorEstimates) (hC : CompositionDerivBounds) (hR : RadialIntegralBounds) {ρ' K M β : ℝ} {j i : ℕ} (hij : i + 1 ≤ j)
    {r0 r : ℝ} (hr : 0 < r) (hrr0 : r < r0) (hr0 : r0 < ρ') {C0 : ℝ} (hC0 : 0 ≤ C0)
    (IH : ∀ d : NonlinearDbarData ρ' K M β j, d.IteratedFDerivBoundedOnBall i C0 r0) :
    ∃ C, ∀ d : NonlinearDbarData ρ' K M β j, ∀ z ∈ ball d.center r,
      iteratedFDerivNorm (i + 1) d.solution z ≤ C ∧ iteratedFDerivNorm (i + 1) d.dxCoeff z ≤ C ∧ iteratedFDerivNorm (i + 1) d.dyCoeff z ≤ C := by
  obtain ⟨Cc, hCc⟩ := exists_compositionDerivBound hC i (max K C0)
  have hK : K ≤ max K C0 := le_max_left _ _
  have hCK : C0 ≤ max K C0 := le_max_right _ _
  obtain ⟨r1, h01, hr1⟩ : ∃ r1, r1 < r0 ∧ r + (r0 - r) / 3 < r1 := ⟨r + 2 * (r0 - r) / 3, by linarith, by linarith⟩
  obtain ⟨r2, h12, hr2⟩ : ∃ r2, r2 < r1 ∧ r < r2 := ⟨r + (r0 - r) / 3, hr1, by linarith⟩
  have hρ1 : r1 < ρ' := h01.trans hr0
  have hρ2 : r2 < ρ' := h12.trans hρ1
  obtain ⟨Cd1, hCd1⟩ := exists_dbarInteriorEstimate hD (by linarith : 0 < r1) h01
  obtain ⟨Cd2, hCd2⟩ := exists_dbarInteriorEstimate hD (by linarith : 0 < r2) h12
  obtain ⟨Cd3, hCd3⟩ := exists_dbarInteriorEstimate hD hr hr2
  have m1 : 0 ≤ max Cd1 0 := le_max_right _ _
  have m2 : 0 ≤ max Cd2 0 := le_max_right _ _
  have m3 : 0 ≤ max Cd3 0 := le_max_right _ _
  have harea₀ := discArea_nonneg r0
  have hA₁ := discArea_nonneg r1
  have hA₂ := discArea_nonneg r2
  obtain ⟨I2, hI2⟩ : ∃ x : ℝ, x = 2 ^ (i + 1) * (2 ^ (i + 1) *
      (max Cd1 0 * ((C0 ^ 2 + (2 * (β * 2 ^ i * (3 * C0 ^ 2)) + Cc) ^ 2) * discArea r0))) := ⟨_, rfl⟩
  have pI2 : 0 ≤ I2 := by rw [hI2]; positivity
  obtain ⟨I3, hI3⟩ : ∃ x : ℝ, x = 3 * Cc ^ 2 * discArea r1 + 3 * Cc ^ 2 * I2 := ⟨_, rfl⟩
  have pI3 : 0 ≤ I3 := by rw [hI3]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ x : ℝ, x = I2 + (3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * discArea r1 + 3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * I2 +
      3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * I3) := ⟨_, rfl⟩
  have hK₂_nonneg : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨I5, hI5⟩ : ∃ x : ℝ, x = (2 ^ (i + 1)) ^ 3 * (2 ^ (i + 1) * (max Cd2 0 * K₂ ^ 2)) := ⟨_, rfl⟩
  have pI5 : 0 ≤ I5 := by rw [hI5]; positivity
  obtain ⟨I6, hI6⟩ : ∃ x : ℝ, x = 27 * Cc ^ 4 * discArea r2 + 27 * Cc ^ 4 * I5 := ⟨_, rfl⟩
  have pI6 : 0 ≤ I6 := by rw [hI6]; positivity
  obtain ⟨K₃, hK₃⟩ : ∃ x : ℝ, x = I5 + (27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * discArea r2 + 27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * I5 +
      27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * I6) := ⟨_, rfl⟩
  have hK₃_nonneg : 0 ≤ K₃ := by rw [hK₃]; positivity
  obtain ⟨G3, hG3⟩ : ∃ x : ℝ, x = max 1 (max Cd3 0 * K₃) := ⟨_, rfl⟩
  obtain ⟨Yb, hYb⟩ : ∃ x : ℝ, x = 2 ^ (i + 1) * G3 := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x : ℝ, x = Cc * (1 + Yb) := ⟨_, rfl⟩
  refine ⟨max Yb (max ρ' 1 * 2 ^ (i + 1) * (Wb + Cc)), fun d z hz => ?_⟩
  have hIH := IH d
  have hz₀ : d.center ∈ ball d.center r0 := mem_ball_self (by linarith)
  have hCc0 : 0 ≤ Cc :=
    (norm_nonneg _).trans ((d.iteratedFDerivNorm_alongGraph_le hCc hij hK hCK hr0 hIH hz₀).1 0 (Nat.zero_le _))
  have hA := d.integral_sq_deriv_iteratedPartialDeriv_le hR hCc hij hK hCK hr0 hC0 hIH hCd1
  have hB : ∫ x in ball d.center r1, iteratedFDerivNorm (i + 1) d.solution x ^ 2 ≤ I2 := (d.integral_sq_iteratedFDerivNorm_succ_le hρ1 hA).trans hI2.ge
  have hW2 : ∫ x in ball d.center r1, iteratedFDerivNorm (i + 1) d.radialPrimitive x ^ 2 ≤ I3 := by
    have := d.integral_pow_iteratedFDerivNorm_radialIntegral_le hR hCc hij hK hCK hr0 hC0 hCc0 hIH h01 2 (Or.inl rfl)
    norm_num at this
    refine this.trans ?_
    rw [hI3]; gcongr
  have hD4 : ∀ τ : Fin (i + 1) → Bool,
      ∫ x in ball d.center r2, ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution x‖ ^ 4 ≤ max Cd2 0 * K₂ ^ 2 := by
    intro τ
    have hg := contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution (i + 1) (fun k => complexBasisVec (τ k))
    have hgdb := contDiffOn_dbar isOpen_ball d.complexStructure hg
    refine (integral_sq_deriv_and_pow_four_le hCd2 d.complexStructure d.isOrthogonalComplexStructure_complexStructure d.center _ (hg.mono (ball_subset_ball hρ1.le)) hK₂_nonneg
      (integrableOn_ball_of_continuousOn_ball_of_lt hρ1 (hg.continuousOn.norm.pow 2)) ?_ (integrableOn_ball_of_continuousOn_ball_of_lt hρ1 (hgdb.continuousOn.norm.pow 2)) ?_).2
    · exact (d.integral_norm_iteratedPartialDeriv_pow_le hρ1 τ 2).trans (hB.trans (by rw [hK₂]; exact le_add_of_nonneg_right (by positivity)))
    · have := d.integral_norm_dbar_iteratedPartialDeriv_pow_le hR hCc hij hK hCK hr0 hC0 hCc0 hIH h01 τ 2 (Or.inl rfl)
      norm_num at this
      refine this.trans ?_
      calc _ ≤ 3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * discArea r1 + 3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * I2 +
            3 * topOrderEstimateConst ρ' β C0 Cc i ^ 2 * I3 := by gcongr
        _ ≤ K₂ := by rw [hK₂]; exact le_add_of_nonneg_left pI2
  have hE : ∫ x in ball d.center r2, iteratedFDerivNorm (i + 1) d.solution x ^ 4 ≤ I5 := (d.integral_pow_four_iteratedFDerivNorm_succ_le hρ2 hD4).trans hI5.ge
  have hW4 : ∫ x in ball d.center r2, iteratedFDerivNorm (i + 1) d.radialPrimitive x ^ 4 ≤ I6 := by
    have := d.integral_pow_iteratedFDerivNorm_radialIntegral_le hR hCc hij hK hCK hr0 hC0 hCc0 hIH (h12.trans h01) 4 (Or.inr rfl)
    norm_num at this
    refine this.trans ?_
    rw [hI6]; gcongr
  have hG : ∀ τ : Fin (i + 1) → Bool, ∀ x ∈ ball d.center r,
      ‖iteratedPartialDeriv (i + 1) (fun k => complexBasisVec (τ k)) d.solution x‖ ≤ G3 := by
    intro τ
    have hg := contDiffOn_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution (i + 1) (fun k => complexBasisVec (τ k))
    have hgdb := contDiffOn_dbar isOpen_ball d.complexStructure hg
    rw [hG3]
    refine norm_le_of_integral_pow_four_le hCd3 d.complexStructure d.isOrthogonalComplexStructure_complexStructure d.center _ (hg.mono (ball_subset_ball hρ2.le)) hK₃_nonneg
      (integrableOn_ball_of_continuousOn_ball_of_lt hρ2 (hg.continuousOn.norm.pow 4)) ?_ (integrableOn_ball_of_continuousOn_ball_of_lt hρ2 (hgdb.continuousOn.norm.pow 4)) ?_
    · exact (d.integral_norm_iteratedPartialDeriv_pow_le hρ2 τ 4).trans (hE.trans (by rw [hK₃]; exact le_add_of_nonneg_right (by positivity)))
    · have := d.integral_norm_dbar_iteratedPartialDeriv_pow_le hR hCc hij hK hCK hr0 hC0 hCc0 hIH (h12.trans h01) τ 4 (Or.inr rfl)
      norm_num at this
      refine this.trans ?_
      calc _ ≤ 27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * discArea r2 + 27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * I5 +
            27 * topOrderEstimateConst ρ' β C0 Cc i ^ 4 * I6 := by gcongr
        _ ≤ K₃ := by rw [hK₃]; exact le_add_of_nonneg_left pI5
  have hY : ∀ x ∈ ball d.center r, iteratedFDerivNorm (i + 1) d.solution x ≤ Yb := by
    intro x hx
    have hx' : x ∈ ball d.center ρ' := ball_subset_ball (hr2.trans hρ2).le hx
    refine (iteratedFDerivNorm_le_sum_norm_iteratedPartialDeriv isOpen_ball d.contDiffOn_solution (i + 1) hx').trans ?_
    refine (Finset.sum_le_sum (fun τ _ => hG τ x hx)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin_bool, hYb]
  have hr0' : r < ρ' := (hr2.trans hρ2)
  have hzr0 : z ∈ ball d.center r0 := ball_subset_ball hrr0.le hz
  have hW : iteratedFDerivNorm (i + 1) d.radialPrimitive z ≤ Wb :=
    ((hR d.coefficientSpace d.center ρ' d.alongGraph d.contDiffOn_alongGraph).2 (i + 1) r Wb hr0').1 (fun x hx => by
      have h1 := (d.iteratedFDerivNorm_succ_pointwise_bounds hR hCc hij hK hCK hr0 hC0 hCc0 hIH (ball_subset_ball hrr0.le hx)).1
      refine h1.trans ?_
      rw [hWb]; gcongr; exact hY x hx) z hz
  have hT := d.iteratedFDerivNorm_succ_pointwise_bounds hR hCc hij hK hCK hr0 hC0 hCc0 hIH hzr0
  have hP : 0 ≤ max ρ' 1 * 2 ^ (i + 1) := by positivity
  refine ⟨(hY z hz).trans (le_max_left _ _), (hT.2.1.trans ?_).trans (le_max_right _ _),
    (hT.2.2.1.trans ?_).trans (le_max_right _ _)⟩
  · gcongr
  · gcongr

end NonlinearDbarRegularity
end MonopoleEquations
