import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.GaugeRepresentations.WeightedMomentMapNormSq
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CouplingWeightedCurrentEstimate

def estimateConstant (X C K₀ G : ℝ) : ℝ :=
  66 + 12 * K₀ ^ 2 + 16 * X ^ 2 + ((96 + 256 * X ^ 2) * K₀) ^ 2 + ((24 + 64 * X ^ 2) * C * K₀) ^ 2 + 6 * G

set_option maxHeartbeats 800000 in
theorem energy_inequality_of_bounds {χ ζ T Ψ K₀ C X x ε N I G q m fm Fm Fp Es En D S W φ1 e0 e12 r1 r2 cwR Y : ℝ}
    (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hT : 0 ≤ T) (hΨ : 0 ≤ Ψ) (hK : Ψ ≤ K₀)
    (hC : 0 ≤ C) (hX : 0 < X) (hx0 : 0 < x) (hx1 : 1 ≤ X * x) (hx2 : x ≤ X) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hN0 : 0 ≤ N) (hN1 : N ≤ 1) (hI : χ * ζ ^ 2 ≤ I) (hG : 0 ≤ G) (hq : 0 ≤ q) (hm0 : 0 ≤ m)
    (hfm0 : 0 ≤ fm) (hfm : fm ≤ 3 * Fm) (hEs : Es ≤ 2 * En) (hEn : 0 ≤ En) (hD : 0 ≤ D)
    (hS : 2 * S = Y + Fp - Es) (hY : Y = Ψ ^ 4 / 3 + q) (hW : m / 4 ≤ W + En) (hφ : φ1 ≤ 1 + ε)
    (he0 : |e0| ≤ 8 * ε * T * Ψ) (he12 : |e12| ≤ 16 * ε * T * Ψ)
    (hr1 : |r1| ≤ 2 * χ * ζ * C * T * Ψ * N) (hr2 : |r2| ≤ 4 * χ * ζ * C * T * Ψ * N)
    (hcw : 3 - 9 * ε ≤ cwR) (hz : (1 - χ) * (Fp - Fm - cwR) = 0)
    (hg : χ * (1 - ζ ^ 2) * (Fp - cwR) ≤ G * N) :
    χ * ζ ^ 2 * (T ^ 2 + (q + (Ψ ^ 2 - 3) ^ 2 + m) + fm) + χ * fm ≤
      12 * (χ * ζ ^ 2 * (T ^ 2 - φ1 * Ψ ^ 2 + S - W + e0) + r1) +
      16 * X * (χ * ζ ^ 2 * x * (W - D + e12) + x * r2) - 6 * (Fp - Fm - cwR) +
      estimateConstant X C K₀ G * (χ * ζ ^ 2 * (D + En) + ε * I + N) := by
  set η := χ * ζ ^ 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have hζ2 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ0 hζ1
  have hηχ : η ≤ χ := mul_le_of_le_one_right hχ0 hζ2
  have hK0 : 0 ≤ K₀ := hΨ.trans hK
  have hW0 : 0 ≤ W + En := by linarith
  set A1 := (96 + 256 * X ^ 2) * K₀ with hA1
  set A2 := (24 + 64 * X ^ 2) * C * K₀ with hA2
  have hI0 : 0 ≤ I := hη0.trans hI
  have id1 : η * (2 * T ^ 2 + q + (Ψ ^ 2 - 3) ^ 2 / 3) + χ * Fm =
      2 * (η * (T ^ 2 - φ1 * Ψ ^ 2 + S - W + e0) + r1) - (Fp - Fm - cwR) + η * (3 - cwR) +
      2 * (η * ((φ1 - 1) * Ψ ^ 2)) + η * Es + 2 * (η * W) - 2 * (η * e0) - 2 * r1 +
      χ * (1 - ζ ^ 2) * (Fp - cwR) := by
    rw [hη]; linear_combination (-(χ * ζ ^ 2)) * hS - χ * ζ ^ 2 * hY + hz
  have t1 : η * (T ^ 2 + (q + (Ψ ^ 2 - 3) ^ 2 + m) + fm) + χ * fm ≤
      6 * (η * (2 * T ^ 2 + q + (Ψ ^ 2 - 3) ^ 2 / 3) + χ * Fm) - 11 * (η * T ^ 2) + 4 * (η * (W + En)) := by
    have a1 := mul_le_mul_of_nonneg_right hηχ hfm0
    have a2 := mul_le_mul_of_nonneg_left hfm hχ0
    have a3 := mul_le_mul_of_nonneg_left hW hη0
    have a4 := mul_nonneg hη0 hq
    have a5 := mul_nonneg hη0 (sq_nonneg (Ψ ^ 2 - 3))
    linarith
  have hεI : 0 ≤ ε * I := by positivity
  have hεη : ε * η ≤ ε * I := mul_le_mul_of_nonneg_left hI hε0
  have b1 : η * (3 - cwR) ≤ 9 * (ε * I) := by
    have := mul_le_mul_of_nonneg_left (show 3 - cwR ≤ 9 * ε by linarith) hη0
    linarith
  have b2 : η * ((φ1 - 1) * Ψ ^ 2) ≤ K₀ ^ 2 * (ε * I) := by
    have h1 : (φ1 - 1) * Ψ ^ 2 ≤ ε * K₀ ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΨ hK 2) hε0)
    have := mul_le_mul_of_nonneg_left h1 hη0
    have := mul_le_mul_of_nonneg_left hεη (sq_nonneg K₀)
    linarith
  have b3 : η * Es ≤ 2 * (η * En) := by linarith [mul_le_mul_of_nonneg_left hEs hη0]
  have hTΨ : T * Ψ ≤ T * K₀ := mul_le_mul_of_nonneg_left hK hT
  set u := η * ε * (T * K₀) with hu
  set w := χ * ζ * C * N * (T * K₀) with hw
  have hu' : η * ε * (T * Ψ) ≤ u := mul_le_mul_of_nonneg_left hTΨ (by positivity)
  have hw' : χ * ζ * C * N * (T * Ψ) ≤ w := mul_le_mul_of_nonneg_left hTΨ (by positivity)
  have c1 : -(η * e0) ≤ 8 * u := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs e0).trans he0) hη0
    linarith
  have c2 : -(η * e12) ≤ 16 * u := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs e12).trans he12) hη0
    linarith
  have c3 : -r1 ≤ 2 * w := by have := (neg_le_abs r1).trans hr1; linarith
  have c4 : -r2 ≤ 4 * w := by have := (neg_le_abs r2).trans hr2; linarith
  have hu0 : 0 ≤ u := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hR0 : 0 ≤ η * (D + En) := by positivity
  have d1 : η * (W + En) ≤ X * (η * x * (W - D + e12) + x * r2) +
      X ^ 2 * (η * (D + En) + 16 * u + 4 * w) := by
    have h1 : η * (W + En) ≤ X * x * (η * (W + En)) := le_mul_of_one_le_left (by positivity) hx1
    have h2 : x * (η * (D + En) + -(η * e12) + -r2) ≤ X * (η * (D + En) + 16 * u + 4 * w) :=
      (mul_le_mul_of_nonneg_left (by linarith) hx0.le).trans
        (mul_le_mul_of_nonneg_right hx2 (by positivity))
    have h3 := mul_le_mul_of_nonneg_left h2 hX.le
    linarith
  have y1 : (96 + 256 * X ^ 2) * u ≤ η * T ^ 2 + A1 ^ 2 * (ε * I) := by
    have h1 : (96 + 256 * X ^ 2) * u = η * (T * (ε * A1)) := by rw [hu, hA1]; ring
    have h2 : T * (ε * A1) ≤ T ^ 2 + A1 ^ 2 * ε := by
      have : ε ^ 2 * A1 ^ 2 ≤ ε * A1 ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε1]) (sq_nonneg _)
      linarith [sq_nonneg (T - ε * A1), sq_nonneg T, sq_nonneg (ε * A1)]
    have h3 := mul_le_mul_of_nonneg_left h2 hη0
    have h4 := mul_le_mul_of_nonneg_left hεη (sq_nonneg A1)
    linarith
  have y2 : (24 + 64 * X ^ 2) * w ≤ η * T ^ 2 + A2 ^ 2 * N := by
    have h1 : (24 + 64 * X ^ 2) * w = χ * ((ζ * T) * (N * A2)) := by rw [hw, hA2]; ring
    have h2 : (ζ * T) * (N * A2) ≤ (ζ * T) ^ 2 + A2 ^ 2 * N := by
      have : N ^ 2 * A2 ^ 2 ≤ N * A2 ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith only [hN0, hN1]) (sq_nonneg _)
      linarith [sq_nonneg (ζ * T - N * A2), sq_nonneg (ζ * T), sq_nonneg (N * A2)]
    have h3 := mul_le_mul_of_nonneg_left h2 hχ0
    have h4 : χ * (A2 ^ 2 * N) ≤ A2 ^ 2 * N := mul_le_of_le_one_left (by positivity) hχ1
    rw [h1, hη]; linarith
  have hηD : 0 ≤ η * D := by positivity
  have hηE : 0 ≤ η * En := by positivity
  have hηT : 0 ≤ η * T ^ 2 := by positivity
  have k1 : (12 + 16 * X ^ 2) * (η * (D + En)) ≤ estimateConstant X C K₀ G * (η * (D + En)) :=
    mul_le_mul_of_nonneg_right (by unfold estimateConstant; linarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg K₀]) hR0
  have k2 : (54 + 12 * K₀ ^ 2 + A1 ^ 2) * (ε * I) ≤ estimateConstant X C K₀ G * (ε * I) :=
    mul_le_mul_of_nonneg_right (by unfold estimateConstant; linarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg X]) hεI
  have k3 : (6 * G + A2 ^ 2) * N ≤ estimateConstant X C K₀ G * N :=
    mul_le_mul_of_nonneg_right
      (by unfold estimateConstant; linarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg X, sq_nonneg K₀]) hN0
  rw [id1] at t1
  linarith

theorem estimateConstant_pos {X C K₀ G : ℝ} (hG : 0 ≤ G) : 0 < estimateConstant X C K₀ G := by unfold estimateConstant; positivity

theorem energy_inequality_of_cutoff_mul_eq_zero {χ ζ K₀ C X ε N I G fm Fm Fp cwR : ℝ} (hχ0 : 0 ≤ χ) (h0 : χ * ζ = 0)
    (hε0 : 0 ≤ ε) (hN0 : 0 ≤ N) (hI : 0 ≤ I) (hG : 0 ≤ G) (hfm : fm ≤ 3 * Fm) (hfm0 : 0 ≤ fm)
    (hz : (1 - χ) * (Fp - Fm - cwR) = 0) (hg : χ * (1 - ζ ^ 2) * (Fp - cwR) ≤ G * N) :
    χ * fm ≤ -6 * (Fp - Fm - cwR) + estimateConstant X C K₀ G * (ε * I + N) := by
  have k3 : 6 * G * N ≤ estimateConstant X C K₀ G * N :=
    mul_le_mul_of_nonneg_right (by
      unfold estimateConstant; linarith [sq_nonneg ((96 + 256 * X ^ 2) * K₀), sq_nonneg ((24 + 64 * X ^ 2) * C * K₀), sq_nonneg X, sq_nonneg K₀]) hN0
  have k2 : 0 ≤ estimateConstant X C K₀ G * (ε * I) := mul_nonneg (estimateConstant_pos hG).le (by positivity)
  have e : χ * Fm = -(Fp - Fm - cwR) + χ * (1 - ζ ^ 2) * (Fp - cwR) := by
    linear_combination hz + ζ * (Fp - cwR) * h0
  have := mul_le_mul_of_nonneg_left hfm hχ0
  have := mul_nonneg hχ0 hfm0
  linarith

def weightedSelfDualNormSq (w : SelfDualTensor RankTwoGaugeAlgebra) : ℝ := ∑ a, ∑ α : GaugeAlgebraBasisIndex 2 2, w a α ^ 2 / firstRepCouplings α.factor
def couplingWeightedDensitySum (F : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra)) : ℝ := ∑ f, topologicalChargeDensity f F / firstRepCouplings f

theorem half_le_firstRepCouplings_and_le_three (f : GaugeFactor 2 2) : 1 / 2 ≤ firstRepCouplings f ∧ firstRepCouplings f ≤ 3 := by
  rcases f with f | f <;> fin_cases f <;> simp [firstRepCouplings, doubletCouplings] <;> norm_num

theorem couplingWeightedDensitySum_eq_selfDual_sub_antiSelfDual (F : CotangentTensor (CotangentTensor RankTwoGaugeAlgebra)) : couplingWeightedDensitySum F = weightedSelfDualNormSq (selfDualComponents _ F) - weightedSelfDualNormSq (antiSelfDualComponents _ F) := by
  unfold couplingWeightedDensitySum weightedSelfDualNormSq topologicalChargeDensity
  simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α.factor (fun f _ hf => by rw [if_neg (Ne.symm hf), zero_div]) (by simp), if_pos rfl,
    sub_div]

theorem norm_sq_eq_sum_sq (w : SelfDualTensor RankTwoGaugeAlgebra) : ‖w‖ ^ 2 = ∑ a, ∑ α : GaugeAlgebraBasisIndex 2 2, w a α ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => EuclideanSpace.real_norm_sq_eq _

theorem norm_sq_le_weightedSelfDualNormSq_and_le (w : SelfDualTensor RankTwoGaugeAlgebra) : ‖w‖ ^ 2 ≤ 3 * weightedSelfDualNormSq w ∧ weightedSelfDualNormSq w ≤ 2 * ‖w‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq]; unfold weightedSelfDualNormSq
  simp only [Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun α _ => ?_
  · obtain ⟨h1, h2⟩ := half_le_firstRepCouplings_and_le_three α.factor
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (w a α)]
  · obtain ⟨h1, h2⟩ := half_le_firstRepCouplings_and_le_three α.factor
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (w a α)]

theorem inner_eq_sum_mul (ξ η : RankTwoGaugeAlgebra) : ⟪ξ, η⟫ = ∑ α, ξ α * η α := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun α _ => by simp [mul_comm]

theorem two_mul_sum_inner_momentMap_eq (F : SelfDualTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : 2 * ∑ m, ⟪F m, bifundamentalDoubletFirstRep.momentMap v m⟫ =
    bifundamentalDoubletFirstRep.weightedMomentMapNormSq firstRepCouplings v + weightedSelfDualNormSq F - weightedSelfDualNormSq (F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) := by
  unfold weightedSelfDualNormSq QuaternionicRepresentation.weightedMomentMapNormSq
  simp only [inner_eq_sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  have h : (F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) a α = F a α - firstRepCouplings α.factor * bifundamentalDoubletFirstRep.momentMap v a α := rfl
  have := (half_le_firstRepCouplings_and_le_three α.factor).1
  rw [h]; field_simp; ring

theorem norm_momentMap_sq_div_four_le (F : SelfDualTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) (b : Fin 3) :
    ‖bifundamentalDoubletFirstRep.momentMap v b‖ ^ 2 / 4 ≤ ⟪F b, bifundamentalDoubletFirstRep.momentMap v b⟫ + ‖(F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) b‖ ^ 2 := by
  rw [inner_eq_sum_mul, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  have h : (F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) b α = F b α - firstRepCouplings α.factor * bifundamentalDoubletFirstRep.momentMap v b α := rfl
  have h1 := (half_le_firstRepCouplings_and_le_three α.factor).1
  rw [h]
  generalize bifundamentalDoubletFirstRep.momentMap v b α = μ at *
  nlinarith [sq_nonneg (F b α - firstRepCouplings α.factor * μ + μ / 2), mul_le_mul_of_nonneg_right h1 (sq_nonneg μ)]

theorem sum_norm_momentMap_sq_div_four_le (F : SelfDualTensor RankTwoGaugeAlgebra) (v : RepresentationSpace) : (‖bifundamentalDoubletFirstRep.momentMap v 1‖ ^ 2 + ‖bifundamentalDoubletFirstRep.momentMap v 2‖ ^ 2) / 4 ≤
    ⟪F 1, bifundamentalDoubletFirstRep.momentMap v 1⟫ + ⟪F 2, bifundamentalDoubletFirstRep.momentMap v 2⟫ + ‖F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ (F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v), Fin.sum_univ_three]
  linarith [norm_momentMap_sq_div_four_le F v 1, norm_momentMap_sq_div_four_le F v 2, sq_nonneg ‖(F - bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v v) 0‖]

theorem weightedSelfDualNormSq_eq_three_mul_norm_sq (w : SelfDualTensor RankTwoGaugeAlgebra) (u : SelfDualTensor ℝ) (h : ∀ b, w b = u b • diagonalImagUnit) : weightedSelfDualNormSq w = 3 * ‖u‖ ^ 2 := by
  unfold weightedSelfDualNormSq
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ, diagonalImagUnit, InfinitesimalGaugeAlgebra.basisVector, firstRepCouplings, doubletCouplings, GaugeAlgebraBasisIndex.factor]
  ring

end CouplingWeightedCurrentEstimate
end MonopoleEquations
