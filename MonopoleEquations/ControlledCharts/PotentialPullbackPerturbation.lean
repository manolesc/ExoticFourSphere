import MonopoleEquations.ControlledCharts.WeightedAdjointConjugationBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.NearIdentityCoordinateChange

theorem potentialPullbackPerturbation [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact UniformDerivBoundsClosedUnderComp] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] : PotentialPullbackPerturbation := by
  intro B hB
  have hB0 : (0 : ℝ) < B := by linarith
  obtain ⟨CX, hCX0, hCX⟩ := exists_norm_le_of_hasUniformDerivBounds (hasUniformDerivBounds_complexSecondDeriv_transformed_sub (B := B) hB0.le)
  obtain ⟨CN, hCN0, hCN⟩ := exists_norm_le_of_hasUniformDerivBounds (hasUniformDerivBounds_complexLinearPart_inv (B := B)).2.2
  obtain ⟨Cv, hCv0, hCv⟩ := (hasUniformDerivBounds_transformedPotential (B := B) hB0.le).2
  obtain ⟨C3c, -, h3⟩ := (hasUniformDerivBounds_weight_smul_complexLinearPart_comp_sub (B := B)).2
  obtain ⟨C4c, -, h4⟩ := (hasUniformDerivBounds_weight_smul_adjointConj_sub (B := B) hB0.le).2
  obtain ⟨C5c, -, h5⟩ := (hasUniformDerivBounds_weight_mul_potentialLogVolume_sub (B := B) hB0).2
  have he1 : 0 < min (1 / 2 : ℝ) (min (B⁻¹ / (2 * (CX + 1))) (1 / (2 * (CN + 1)))) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨min (1 / 2 : ℝ) (min (B⁻¹ / (2 * (CX + 1))) (1 / (2 * (CN + 1)))),
    max (2 * B) (max Cv (max C3c (max C4c C5c))), he1, le_max_of_le_left (by linarith), ?_⟩
  intro um b G ε W hε hεe hW hum hpos hG hmap hb
  set e1 := min (1 / 2 : ℝ) (min (B⁻¹ / (2 * (CX + 1))) (1 / (2 * (CN + 1)))) with he1d
  set C := max (2 * B) (max Cv (max C3c (max C4c C5c))) with hCd
  have hε1 : ε ≤ 1 / 2 := hεe.trans (min_le_left _ _)
  let i : SmallNearIdentityData B := ⟨um, b, G, ε, W, hε, hε1, hW, hum, hpos, hG, hmap, hb⟩
  have hPos : FirstOrderErrorsSmall i := by
    intro y hy
    constructor
    · calc ‖complexSecondDeriv (transformedPotential i) y - complexSecondDeriv i.potential (i.map y)‖ ≤ CX * ε := hCX i y hy
        _ ≤ CX * (B⁻¹ / (2 * (CX + 1))) := by
            gcongr; exact hεe.trans ((min_le_right _ _).trans (min_le_left _ _))
        _ ≤ B⁻¹ / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [inv_pos.mpr hB0]
    · calc ‖complexLinearPart (fderiv ℝ i.map y).inverse - 1‖ ≤ CN * ε := hCN i y hy
        _ ≤ CN * (1 / (2 * (CN + 1))) := by
            gcongr; exact hεe.trans ((min_le_right _ _).trans (min_le_right _ _))
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  let j : HalfMarginData B := ⟨i, hPos⟩
  have hWe : 0 ≤ W * ε := mul_nonneg hW hε
  have fin : ∀ {C0 t : ℝ}, C0 ≤ C → t ≤ C0 * (W * ε) → t ≤ C * ε * W := fun hC ht =>
    ht.trans (by rw [show C * ε * W = C * (W * ε) by ring]; exact mul_le_mul_of_nonneg_right hC hWe)
  have hC3 : C3c ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC4 : C4c ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hC5 : C5c ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hCv' : Cv ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCinv : C⁻¹ ≤ B⁻¹ / 2 := by
    have h2B : 2 * B ≤ C := le_max_left _ _
    calc C⁻¹ ≤ (2 * B)⁻¹ := inv_anti₀ (by positivity) h2B
      _ = B⁻¹ / 2 := by rw [mul_inv]; ring
  intro v
  refine ⟨fun x hx => ⟨(hasUniformDerivBounds_transformedPotential hB0.le).1 i x hx, fun n hn => (hCv i x hx n hn).trans (by simpa using hCv')⟩,
    fun y hy => ⟨fun z => ?_, isInvertible_of_norm_sub_one_lt_one ((norm_fderiv_map_sub_one_le i y hy).trans_lt (by linarith)),
      isInvertible_of_norm_sub_one_lt_one ((hPos y hy).2.trans_lt (by norm_num))⟩,
    fun x hx => ⟨(hasUniformDerivBounds_weight_smul_complexLinearPart_comp_sub (B := B)).1 j x hx, fun n hn => fin hC3 (h3 j x hx n hn)⟩,
    fun x hx => ⟨(hasUniformDerivBounds_weight_smul_adjointConj_sub (B := B) hB0.le).1 j x hx, fun n hn => fin hC4 (h4 j x hx n hn)⟩,
    fun x hx => ⟨(hasUniformDerivBounds_weight_mul_potentialLogVolume_sub (B := B) hB0).1 j x hx, fun n hn => fin hC5 (h5 j x hx n hn)⟩⟩
  exact (mul_le_mul_of_nonneg_right hCinv (by positivity)).trans (norm_sq_le_inner_complexSecondDeriv_transformedPotential hB0.le j y hy z)

instance instFactPotentialPullbackPerturbation
    [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformBoundsInvLogDetInvSqrt] [Fact UniformDerivBoundsClosedUnderComp] [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] : Fact PotentialPullbackPerturbation :=
  ⟨potentialPullbackPerturbation⟩

end MonopoleEquations.BubbleGluing
