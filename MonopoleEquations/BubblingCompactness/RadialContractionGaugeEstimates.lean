import MonopoleEquations.BubblingCompactness.LogRadiusInterpolation
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set Real
noncomputable section
namespace MonopoleEquations
namespace RadialContractionGauge

variable {r s : ℕ}

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ m, Frame.flat.basisVector m = fun _ => EuclideanSpace.single m 1 := fun m => by funext; rfl
  simp [Frame.structureCoeff, hv, VectorField.lieBracket]

theorem contDiffOn_gaugePotential_apply {U : Set RealFourSpace} {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => A x j) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA

theorem contDiffOn_fieldStrength_flat {U : Set RealFourSpace} (hU : IsOpen U) {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A U)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fieldStrength Frame.flat A x i j) U := by
  have hd : ∀ a k, ContDiffOn ℝ ∞ (fun x => Frame.flat.directionalDeriv a (fun y => A y k) x) U := fun a k =>
    ((contDiffOn_gaugePotential_apply hA k).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ ∞ (fun x => InfinitesimalGaugeAlgebra.bracket (A x i) (A x j)) U :=
    (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i)).clm_apply (contDiffOn_gaugePotential_apply hA j)
  have := ((hd i j).sub (hd j i)).add hb
  simpa [fieldStrength, flat_structureCoeff] using this

theorem bracket_skew (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem fieldStrength_flat_antisymm (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength Frame.flat A x j i = -fieldStrength Frame.flat A x i j := by
  simp [fieldStrength, flat_structureCoeff]
  rw [bracket_skew]; abel

theorem continuousOn_adjointAction {T : Type} [TopologicalSpace T] {S : Set T} {g : T → GaugeAmbientAlgebra r s} {ξ : T → InfinitesimalGaugeAlgebra r s}
    (hg : ContinuousOn g S) (hξ : ContinuousOn ξ S) :
    ContinuousOn (fun t => InfinitesimalGaugeAlgebra.adjointAction (g t) (ξ t)) S := by
  have : (fun t => InfinitesimalGaugeAlgebra.adjointAction (g t) (ξ t)) = fun t => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g t * InfinitesimalGaugeAlgebra.toGaugeAlgebra (ξ t) * star (g t)) :=
    rfl
  rw [this]
  exact InfinitesimalGaugeAlgebra.ofGaugeAlgebra.continuous.comp_continuousOn
    ((hg.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.continuous.comp_continuousOn hξ)).mul hg.star)

theorem norm_adjointAction_of_mem_unitary [Fact CurvatureGaugeCovariant] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    ‖InfinitesimalGaugeAlgebra.adjointAction u ξ‖ = ‖ξ‖ :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ 0 (fun _ => u) (flat_isSmoothOn isOpen_univ)
    contDiffOn_const ⟨contDiffOn_const, fun _ _ => hu⟩).2.2.2.2.2.1 0 (mem_univ _) ξ

theorem coordinatePotential_flat (A : GaugePotential r s) (x : RealFourSpace) : coordinatePotential Frame.flat A x = A x := by
  ext m
  simp [coordinatePotential, pullbackPotential, pullbackTensorMap, Frame.coframe, Frame.flat, EuclideanSpace.single_apply]

theorem apply_eq_sum_single (L : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) (n : Fin 4) :
    L v n = ∑ k, v k * L (EuclideanSpace.single k 1) n := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [map_sum, map_smul]

theorem apply_zero_prod_eq_sum_single (L : ℝ × RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) (n : Fin 4) :
    L (0, v) n = ∑ k, v k * L (0, EuclideanSpace.single k 1) n :=
  apply_eq_sum_single (L ∘L ContinuousLinearMap.inr ℝ ℝ RealFourSpace) v n

theorem sum_smul_sum_apply_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℝ × RealFourSpace →L[ℝ] RealFourSpace)
    (v : RealFourSpace) (w : Fin 4 → W) :
    ∑ k, v k • ∑ n, L (0, EuclideanSpace.single k 1) n • w n = ∑ n, L (0, v) n • w n := by
  simp only [apply_zero_prod_eq_sum_single L v, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem sum_smul_sum_sum_apply_single {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℝ × RealFourSpace →L[ℝ] RealFourSpace)
    (v c : RealFourSpace) (F : Fin 4 → Fin 4 → W) :
    ∑ k, v k • ∑ m, ∑ n, (c m * L (0, EuclideanSpace.single k 1) n) • F m n =
      ∑ m, ∑ n, (c m * L (0, v) n) • F m n := by
  simp only [apply_zero_prod_eq_sum_single L v, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
  ring_nf

theorem sum_sum_smul_antisymm_eq_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : Fin 4 → Fin 4 → W)
    (hF : ∀ m n, F n m = -F m n) (v : RealFourSpace) (α β : ℝ) :
    ∑ m, ∑ n, ((α * v m) * (β * v n)) • F m n = 0 := by
  have h : ∑ m, ∑ n, ((α * v m) * (β * v n)) • F m n =
      -∑ m, ∑ n, ((α * v m) * (β * v n)) • F m n := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← smul_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hF i j]; congr 1; ring
  have h2 : (2 : ℝ) • ∑ m, ∑ n, ((α * v m) * (β * v n)) • F m n = 0 := by
    rw [two_smul]; nth_rw 1 [h]; simp
  simpa using h2

theorem norm_cotangentTensor_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : CotangentTensor W) (K : ℝ)
    (h : ∀ i, ‖w i‖ ≤ K) : ‖w‖ ≤ 2 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  have h2 : ‖w‖ ^ 2 ≤ (2 * K) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    have := fun i => pow_le_pow_left₀ (norm_nonneg (w i)) (h i) 2
    nlinarith [this 0, this 1, this 2, this 3]
  nlinarith [norm_nonneg w]

theorem norm_sum_smul_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c : RealFourSpace) (w : CotangentTensor W) :
    ‖∑ n, c n • w n‖ ≤ 4 * (‖c‖ * ‖w‖) := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ (Finset.univ : Finset (Fin 4)), ‖c n • w n‖ ≤ ‖c‖ * ‖w‖ := fun n _ => by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le c n) (PiLp.norm_apply_le w n) (norm_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp

theorem norm_sum_sum_mul_smul_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (c d : RealFourSpace)
    (F : Fin 4 → Fin 4 → W) (M : ℝ) (hF : ∀ m n, ‖F m n‖ ≤ M) :
    ‖∑ m, ∑ n, (c m * d n) • F m n‖ ≤ 16 * (‖c‖ * ‖d‖ * M) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hF 0 0)
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m ∈ (Finset.univ : Finset (Fin 4)), ‖∑ n, (c m * d n) • F m n‖ ≤ 4 * (‖c‖ * ‖d‖ * M) :=
    fun m _ => by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ n ∈ (Finset.univ : Finset (Fin 4)), ‖(c m * d n) • F m n‖ ≤ ‖c‖ * ‖d‖ * M :=
        fun n _ => by
          rw [norm_smul, norm_mul]
          exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le c m) (PiLp.norm_apply_le d n)
            (norm_nonneg _) (norm_nonneg _)) (hF m n) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
      simp
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp; ring_nf; rfl

theorem div_rpow_eq_exp_log_sub {a ρ : ℝ} (d : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    (a / ρ) ^ d = exp (d * (log a - log ρ)) := by
  rw [rpow_def_of_pos (div_pos ha hρ), log_div ha.ne' hρ.ne', mul_comm]

theorem div_rpow_eq_exp_mul_log_sub {b ρ : ℝ} (d : ℝ) (hb : 0 < b) (hρ : 0 < ρ) :
    (ρ / b) ^ d = exp (d * (log ρ - log b)) := by
  rw [rpow_def_of_pos (div_pos hρ hb), log_div hρ.ne' hb.ne', mul_comm]

theorem contractionScale_mul_norm_sub (m : ℝ) (p : RealFourSpace) (t : ℝ) (x : RealFourSpace) :
    contractionScale m p (t, x) * ‖x - p‖ = ‖radialContraction m p (t, x) - p‖ := by
  simp [radialContraction, norm_smul, abs_of_pos (contractionScale_pos m p (t, x))]

end RadialContractionGauge
end MonopoleEquations
