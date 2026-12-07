import MonopoleEquations.ThinTubeGluing.RadialDerivContDiffBound
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

theorem branchedCoverMetric_orthonormalFrame_isSmoothOn [Fact CoverCoordinateDeckProperties] : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := (Fact.out : CoverCoordinateDeckProperties).1

theorem threeHalvesRadius_eq_norm_complexCoord_rpow [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : threeHalvesRadius x = ‖PlanarFieldEquations.planeComplexCoord x‖ ^ (3 / 2 : ℝ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x).1

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1

theorem complexCoord_uPlaneProjection (x : RealFourSpace) : PlanarFieldEquations.planeComplexCoord (uPlaneProjection x) = PlanarFieldEquations.planeComplexCoord x := by
  apply Complex.ext <;> simp [PlanarFieldEquations.planeComplexCoord, uPlaneProjection_apply]

theorem orthonormalFrame_uPlaneProjection (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame (uPlaneProjection x) = branchedCoverMetric.orthonormalFrame x := by
  simp only [WarpedMetric.orthonormalFrame, complexCoord_uPlaneProjection]

theorem uPlaneProjection_eq_complexEmbedding_complexCoord (x : RealFourSpace) : uPlaneProjection x = complexEmbedding (PlanarFieldEquations.planeComplexCoord x) := by
  ext i; fin_cases i <;> simp [uPlaneProjection_apply, complexEmbedding, PlanarFieldEquations.planeComplexCoord]

theorem complexCoord_complexEmbedding (u : ℂ) : PlanarFieldEquations.planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [PlanarFieldEquations.planeComplexCoord, complexEmbedding]

theorem uPlaneProjection_complexEmbedding (u : ℂ) : uPlaneProjection (complexEmbedding u) = complexEmbedding u := by
  rw [uPlaneProjection_eq_complexEmbedding_complexCoord, complexCoord_complexEmbedding]

theorem basePointShift_complexEmbedding (u : ℂ) (x : RealFourSpace) : basePointShift (complexEmbedding u) x = ofCoords u (x 1) (x 3) := by
  ext i; fin_cases i <;> simp [basePointShift, uPlaneProjection_apply, complexEmbedding, ofCoords]

theorem complexCoord_basePointShift_complexEmbedding (u : ℂ) (x : RealFourSpace) : PlanarFieldEquations.planeComplexCoord (basePointShift (complexEmbedding u) x) = u := by
  apply Complex.ext <;> simp [PlanarFieldEquations.planeComplexCoord, basePointShift, uPlaneProjection_apply, complexEmbedding]

theorem orthonormalFrame_coframe_uPlaneProjection (x : RealFourSpace) : branchedCoverMetric.orthonormalFrame.coframe (uPlaneProjection x) = branchedCoverMetric.orthonormalFrame.coframe x := by
  simp only [Frame.coframe, orthonormalFrame_uPlaneProjection]

theorem mem_tube_iff {ρ : ℝ} {x : RealFourSpace} : x ∈ tube ρ ↔ threeHalvesRadius x < ρ := Iff.rfl

theorem isPartiallyStarShaped_tube [Fact CoverCoordinateDeckProperties] (J : ℝ) : IsPartiallyStarShaped (tube J) := by
  intro x hx t ht
  rw [mem_tube_iff] at hx ⊢
  rw [threeHalvesRadius_eq_norm_complexCoord_rpow] at hx ⊢
  have h : PlanarFieldEquations.planeComplexCoord (x - uPlaneProjection x + t • uPlaneProjection x) = (t : ℂ) * PlanarFieldEquations.planeComplexCoord x := by
    apply Complex.ext <;> simp [PlanarFieldEquations.planeComplexCoord, uPlaneProjection_apply]
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  refine lt_of_le_of_lt (Real.rpow_le_rpow (mul_nonneg ht.1 (norm_nonneg _)) ?_ (by norm_num)) hx
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem norm_complexCoord_le_of_mem_tube [Fact CoverCoordinateDeckProperties] {J : ℝ} {x : RealFourSpace} (hx : x ∈ tube J) : ‖PlanarFieldEquations.planeComplexCoord x‖ ≤ max 1 J := by
  rw [mem_tube_iff, threeHalvesRadius_eq_norm_complexCoord_rpow] at hx
  by_contra h
  push_neg at h
  have h1 : 1 ≤ ‖PlanarFieldEquations.planeComplexCoord x‖ := (le_max_left _ _).trans h.le
  have h2 : ‖PlanarFieldEquations.planeComplexCoord x‖ ^ (1 : ℝ) ≤ ‖PlanarFieldEquations.planeComplexCoord x‖ ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_one] at h2
  linarith [le_max_right 1 J]

def complexEmbeddingClosedBall (J : ℝ) : Set RealFourSpace := complexEmbedding '' closedBall (0 : ℂ) (max 1 J)

theorem continuous_complexEmbedding : Continuous complexEmbedding := by
  have : complexEmbedding = fun z : ℂ => WithLp.toLp 2 ![z.re, 0, z.im, 0] := rfl
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem isCompact_complexEmbeddingClosedBall (J : ℝ) : IsCompact (complexEmbeddingClosedBall J) := (isCompact_closedBall _ _).image continuous_complexEmbedding

theorem uPlaneProjection_mem_complexEmbeddingClosedBall [Fact CoverCoordinateDeckProperties] {J : ℝ} {x : RealFourSpace} (hx : x ∈ tube J) : uPlaneProjection x ∈ complexEmbeddingClosedBall J := by
  rw [uPlaneProjection_eq_complexEmbedding_complexCoord]
  exact ⟨PlanarFieldEquations.planeComplexCoord x, by simpa using norm_complexCoord_le_of_mem_tube hx, rfl⟩

theorem exists_norm_uPlaneProjection_le_of_mem_tube [Fact CoverCoordinateDeckProperties] (J : ℝ) : ∃ R, ∀ x ∈ tube J, ‖uPlaneProjection x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_complexEmbeddingClosedBall J).exists_bound_of_continuousOn continuous_norm.continuousOn
  exact ⟨R, fun x hx => by simpa using hR _ (uPlaneProjection_mem_complexEmbeddingClosedBall hx)⟩

theorem continuous_orthonormalFrame_coframe [Fact CoverCoordinateDeckProperties] : Continuous branchedCoverMetric.orthonormalFrame.coframe := by
  have hs := branchedCoverMetric_orthonormalFrame_isSmoothOn
  have hwf : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.mp hs.contDiffOn
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨e, he⟩ := hs.isInvertible y (mem_univ _)
  have h1 : ContinuousAt ContinuousLinearMap.inverse (branchedCoverMetric.orthonormalFrame y) := by
    rw [← he]; exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  exact h1.comp hwf.continuous.continuousAt

theorem uniformlyBoundedFrames_orthonormalFrame_tube [Fact CoverCoordinateDeckProperties] {ι : Type} (l : Filter ι) (J : ℝ) :
    UniformlyBoundedFrames l (fun _ => tube J) (fun _ => branchedCoverMetric.orthonormalFrame) := by
  intro k
  have hs := branchedCoverMetric_orthonormalFrame_isSmoothOn
  have hwf : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.mp hs.contDiffOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_complexEmbeddingClosedBall J).exists_bound_of_continuousOn continuous_orthonormalFrame_coframe.continuousOn
  have hc : Continuous fun y => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖ :=
    continuous_finsetSum _ fun j _ =>
      (hwf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_complexEmbeddingClosedBall J).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M₀ (M₁ * (1 + ‖uPlaneProjection‖) ^ k), Eventually.of_forall fun _ =>
    ⟨⟨isOpen_tube J, hs.contDiffOn.mono (subset_univ _), fun x _ => hs.isInvertible x (mem_univ _)⟩,
      fun x hx => ⟨?_, fun j hj => ?_⟩⟩⟩
  · rw [← orthonormalFrame_coframe_uPlaneProjection]
    exact (hM₀ _ (uPlaneProjection_mem_complexEmbeddingClosedBall hx)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hcomp : branchedCoverMetric.orthonormalFrame = branchedCoverMetric.orthonormalFrame ∘ uPlaneProjection := funext fun y => (orthonormalFrame_uPlaneProjection y).symm
    have h1 : iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x =
        (iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame (uPlaneProjection x)).compContinuousLinearMap fun _ => uPlaneProjection := by
      conv_lhs => rw [hcomp]
      exact uPlaneProjection.iteratedFDeriv_comp_right hwf x (by exact_mod_cast le_top)
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame (uPlaneProjection x)‖ ≤ M₁ := by
      refine le_trans ?_ ((le_abs_self _).trans (by simpa using hM₁ _ (uPlaneProjection_mem_complexEmbeddingClosedBall hx)))
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame (uPlaneProjection x)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
    have h3 : ‖uPlaneProjection‖ ^ j ≤ (1 + ‖uPlaneProjection‖) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg uPlaneProjection]) hj)
    have hM : 0 ≤ M₁ := (norm_nonneg _).trans h2
    exact mul_le_mul h2 h3 (pow_nonneg (norm_nonneg _) _) hM

theorem hasFDerivAt_basePointShift (w₀ x : RealFourSpace) : HasFDerivAt (basePointShift w₀) uPlaneComplementProjection x := by
  refine ((uPlaneComplementProjection.hasFDerivAt (x := x)).const_add w₀).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y => by simp [basePointShift, uPlaneComplementProjection_apply]

theorem contDiff_basePointShift (w₀ : RealFourSpace) : ContDiff ℝ ∞ (basePointShift w₀) := by
  have : basePointShift w₀ = fun x => w₀ + uPlaneComplementProjection x := funext fun x => by simp [basePointShift, uPlaneComplementProjection_apply]
  rw [this]; exact contDiff_const.add uPlaneComplementProjection.contDiff

theorem uniformContDiffBound_comp_basePointShift [Fact CoverCoordinateDeckProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {l : Filter ι} {U : Set RealFourSpace} {w₀ : RealFourSpace} (hU : IsOpen U) (hmap : ∀ x ∈ U, basePointShift w₀ x ∈ U)
    {k : ℕ} {s : ι → RealFourSpace → W} (hs : UniformContDiffBound l (fun _ => U) k s) :
    UniformContDiffBound l (fun _ => U) k fun n x => s n (basePointShift w₀ x) := by
  cases k with
  | zero =>
    obtain ⟨C, hC⟩ := hs
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn
    refine ⟨hU, hn.2.1.comp (contDiff_basePointShift w₀).contDiffOn hmap, fun j hj y hy => ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using hn.2.2 0 le_rfl _ (hmap y hy)
  | succ k =>
    have hfd : UniformContDiffBound l (fun _ => U) k fun _ => fderiv ℝ (basePointShift w₀) :=
      uniformContDiffBound_congr (uniformContDiffBound_const k uPlaneComplementProjection (Eventually.of_forall fun _ => hU))
        (Eventually.of_forall fun _ x _ => (hasFDerivAt_basePointShift w₀ x).fderiv)
    exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace W l (fun _ => U) k (fun _ => basePointShift w₀)).1 (fun _ => U) s hfd
      (Eventually.of_forall fun _ => ⟨(contDiff_basePointShift w₀).contDiffOn, hmap⟩) hs

end NormalFormSliceJets
end MonopoleEquations
