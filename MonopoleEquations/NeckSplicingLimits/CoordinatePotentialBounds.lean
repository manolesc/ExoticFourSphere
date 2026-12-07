import MonopoleEquations.NeckSplicingLimits.DeterminantNormBounds
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFlatLimit
variable {r s : ℕ}

theorem sum_smul_single_eq (v : RealFourSpace) : ∑ j, v j • (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) = v := by
  simpa using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

theorem sum_coframe_smul_fderiv_apply_frame (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) (hx : (e x).IsInvertible) (i : Fin 4) :
    ∑ j, e.coframe x (EuclideanSpace.single i 1) j • (fderiv ℝ g x (e x (EuclideanSpace.single j 1)))
      = fderiv ℝ g x (EuclideanSpace.single i 1) := by
  calc ∑ j, e.coframe x (EuclideanSpace.single i 1) j • (fderiv ℝ g x ∘L e x) (EuclideanSpace.single j 1)
        = (fderiv ℝ g x ∘L e x) (∑ j, e.coframe x (EuclideanSpace.single i 1) j •
            (EuclideanSpace.single j 1 : RealFourSpace)) := by rw [map_sum]; simp only [map_smul]
    _ = fderiv ℝ g x (EuclideanSpace.single i 1) := by
        rw [sum_smul_single_eq]; simp [Frame.coframe, hx.self_apply_inverse]

theorem coordinatePotential_gaugeTransform (e : Frame) (A : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) (hx : (e x).IsInvertible) :
    coordinatePotential e (gaugeTransform e g A) x = gaugeTransform Frame.flat g (coordinatePotential e A) x := by
  refine PiLp.ext fun i => ?_
  simp only [coordinatePotential, pullbackPotential, gaugeTransform, pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply, piLpProj_apply,
    ContinuousLinearMap.id_apply, PiLp.toLp_apply, id]
  have hf : Frame.flat.directionalDeriv i g x = fderiv ℝ g x (EuclideanSpace.single i 1) := rfl
  have hd : ∀ j, e.directionalDeriv j g x = fderiv ℝ g x (e x (EuclideanSpace.single j 1)) := fun _ => rfl
  simp only [hd]
  rw [hf, ← sum_coframe_smul_fderiv_apply_frame e g x hx i]
  simp [smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, Frame.directionalDeriv, Frame.basisVector, Frame.flat,
    Finset.sum_mul, smul_mul_assoc]

theorem flat_isSmoothOn (U : Set RealFourSpace) (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem norm_le_of_eq_sum_matrixEntry_smul (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (O : RealFourSpace →L[ℝ] RealFourSpace) (K : ℝ) (hO : ‖O‖ ≤ K)
    (h : ∀ i j, F' i j = ∑ m, ∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n) : ‖F'‖ ≤ 64 * K ^ 2 * ‖F‖ := by
  have hK : 0 ≤ K := le_trans (norm_nonneg _) hO
  have hF : 0 ≤ ‖F‖ := norm_nonneg _
  have hij : ∀ i j, ‖F' i j‖ ≤ 16 * K ^ 2 * ‖F‖ := fun i j => by
    rw [h i j]
    calc ‖∑ m, ∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n‖
        ≤ ∑ m, ‖∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n‖ := norm_sum_le _ _
      _ ≤ ∑ m : Fin 4, ∑ n : Fin 4, K * K * ‖F‖ := Finset.sum_le_sum fun m _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (mul_le_mul ((abs_matrixEntry_le_norm O m i).trans hO) ((abs_matrixEntry_le_norm O n j).trans hO)
              (abs_nonneg _) hK) ((PiLp.norm_apply_le _ n).trans (PiLp.norm_apply_le _ m))
              (norm_nonneg _) (by positivity))
      _ = 16 * K ^ 2 * ‖F‖ := by simp; ring
  have := norm_piLp_fin_four_le_two_mul F' _ fun i => norm_piLp_fin_four_le_two_mul (F' i) _ fun j => hij i j
  linarith

theorem exists_coordinatePotential_bounds [Fact FieldStrengthPullbackNaturality] [Fact GaugeConnectionIdentities] [Fact TwoFormDecomposition] (r s : ℕ) (K : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s),
    e.IsSmoothOn U → FrameBoundedOn e U 0 K → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ (coordinatePotential e A) U ∧ ∀ x ∈ U,
    ‖fieldStrength Frame.flat (coordinatePotential e A) x‖ ≤ C * ‖fieldStrength e A x‖ ∧ ‖antiSelfDualFieldStrength e A x‖ ≤ ‖fieldStrength e A x‖ ∧
    C⁻¹ ≤ e.volumeDensity x ∧ e.volumeDensity x ≤ C ∧ ∀ g : RealFourSpace → GaugeAmbientAlgebra r s,
      coordinatePotential e (gaugeTransform e g A) x = gaugeTransform Frame.flat g (coordinatePotential e A) x := by
  refine ⟨1 + 64 * K ^ 2 + 24 * K ^ 4, by positivity, fun e U A he hb hA => ?_⟩
  have hPC := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A (flat_isSmoothOn U he.isOpen) he
    contDiffOn_id (mapsTo_id U) (fun x hx => by
      rw [fderiv_id]; ext1 v; simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]) hA
  refine ⟨hPC.1, fun x hx => ⟨?_, ?_, ?_, ?_, fun g => coordinatePotential_gaugeTransform e A g x (he.isInvertible x hx)⟩⟩
  · have hco : ‖e.coframe x‖ ≤ K := (hb x hx).1
    have := norm_le_of_eq_sum_matrixEntry_smul (fieldStrength e A x) (fieldStrength Frame.flat (coordinatePotential e A) x) (e.coframe x) K hco (hPC.2.1 x hx)
    have : 0 ≤ ‖fieldStrength e A x‖ := norm_nonneg _
    nlinarith [sq_nonneg K, pow_nonneg (sq_nonneg K) 2]
  · have hanti := ((Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA).2.2.2.1 x
    have hs := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (fieldStrength e A x) fun i j => hanti i j).2.1
    have h1 : ‖antiSelfDualFieldStrength e A x‖ ^ 2 ≤ ‖fieldStrength e A x‖ ^ 2 := by
      rw [hs]; simp only [antiSelfDualFieldStrength]; nlinarith [sq_nonneg ‖selfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength e A x)‖]
    nlinarith [norm_nonneg (antiSelfDualFieldStrength e A x), norm_nonneg (fieldStrength e A x)]
  all_goals
    have hco : ‖e.coframe x‖ ≤ K := (hb x hx).1
    have hK : 0 ≤ K := le_trans (norm_nonneg _) hco
    have he0 : ‖e x‖ ≤ K := by
      have := (hb x hx).2 0 le_rfl; rwa [norm_iteratedFDeriv_zero] at this
    have hd1 := abs_det_le_mul_norm_pow_four (e x)
    have hd2 := abs_det_le_mul_norm_pow_four (e.coframe x)
    have hm := det_mul_det_coframe_eq_one e x (he.isInvertible x hx)
    have hm' : |(e x).det| * |(e.coframe x).det| = 1 := by rw [← abs_mul, hm, abs_one]
    have hp1 : ‖e x‖ ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (norm_nonneg _) he0 4
    have hp2 : ‖e.coframe x‖ ^ 4 ≤ K ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hco 4
    have hpos : 0 < |(e x).det| := by
      rcases (abs_nonneg (e x).det).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hm'; exact absurd hm' zero_ne_one
    have hvol : e.volumeDensity x = |(e.coframe x).det| := by
      rw [Frame.volumeDensity]; field_simp; linarith
  · rw [Frame.volumeDensity]
    exact inv_anti₀ hpos (by nlinarith [sq_nonneg K])
  · rw [hvol]; nlinarith [sq_nonneg K]

end BlowUpFlatLimit
end MonopoleEquations
