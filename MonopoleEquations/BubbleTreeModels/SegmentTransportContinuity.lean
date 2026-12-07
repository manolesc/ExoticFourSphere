import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentTransportContinuity
variable {r s : ℕ}

def segmentTransportCoeff (A : GaugePotential r s) (x y : RealFourSpace) (σ : ℝ) : InfinitesimalGaugeAlgebra r s := ∑ m, (y - x) m • A (x + σ • (y - x)) m

theorem segmentParallelTransport_congr {A A' : GaugePotential r s} {x y x' y' : RealFourSpace}
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, segmentTransportCoeff A x y σ = segmentTransportCoeff A' x' y' σ) : segmentParallelTransport A x y = segmentParallelTransport A' x' y' := by
  have : IsSegmentParallelTransport A x y = IsSegmentParallelTransport A' x' y' := by
    funext T
    apply propext
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun σ hσ => ?_⟩
      have := h1 σ hσ
      have e := h σ hσ
      simp only [segmentTransportCoeff] at e
      rwa [e] at this
    · rintro ⟨h0, h1⟩
      refine ⟨h0, fun σ hσ => ?_⟩
      have := h1 σ hσ
      have e := h σ hσ
      simp only [segmentTransportCoeff] at e
      rwa [← e] at this
  unfold segmentParallelTransport
  rw [this]

def firstBasisVector : RealFourSpace := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
def clampUnitInterval (t : ℝ) : ℝ := max 0 (min 1 t)
theorem clampUnitInterval_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampUnitInterval t = t := by
  unfold clampUnitInterval; rw [min_eq_right ht.2, max_eq_right ht.1]
theorem clampUnitInterval_mem (t : ℝ) : clampUnitInterval t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem continuous_clampUnitInterval : Continuous clampUnitInterval :=
  continuous_const.max (continuous_const.min continuous_id)

def firstSlotInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) :=
  piLpCLM fun m => if m = 0 then ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s) else 0
theorem firstSlotInclusion_apply (v : InfinitesimalGaugeAlgebra r s) (m : Fin 4) : firstSlotInclusion v m = if m = 0 then v else 0 := by
  unfold firstSlotInclusion; rw [piLpCLM_apply]; split_ifs <;> simp
theorem norm_firstSlotInclusion (v : InfinitesimalGaugeAlgebra r s) : ‖(firstSlotInclusion v : CotangentTensor (InfinitesimalGaugeAlgebra r s))‖ = ‖v‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [firstSlotInclusion_apply, Fin.sum_univ_four]

def clampedLinePotential (a : ℝ → InfinitesimalGaugeAlgebra r s) : GaugePotential r s := fun u => firstSlotInclusion (a (clampUnitInterval (u 0)))
def linePotential (a : ℝ → InfinitesimalGaugeAlgebra r s) : GaugePotential r s := fun u => firstSlotInclusion (a (u 0))

theorem segmentTransportCoeff_clampedLinePotential (a : ℝ → InfinitesimalGaugeAlgebra r s) (σ : ℝ) : segmentTransportCoeff (clampedLinePotential a) 0 firstBasisVector σ = a (clampUnitInterval σ) := by
  simp [segmentTransportCoeff, clampedLinePotential, firstBasisVector, firstSlotInclusion_apply]
theorem segmentTransportCoeff_linePotential (a : ℝ → InfinitesimalGaugeAlgebra r s) (σ : ℝ) : segmentTransportCoeff (linePotential a) 0 firstBasisVector σ = a σ := by
  simp [segmentTransportCoeff, linePotential, firstBasisVector, firstSlotInclusion_apply]

theorem segmentParallelTransport_eq_clampedLinePotential (A : GaugePotential r s) (x y : RealFourSpace) : segmentParallelTransport A x y = segmentParallelTransport (clampedLinePotential (segmentTransportCoeff A x y)) 0 firstBasisVector :=
  segmentParallelTransport_congr fun σ hσ => by rw [segmentTransportCoeff_clampedLinePotential, clampUnitInterval_of_mem hσ]

theorem continuous_clampedLinePotential {a : ℝ → InfinitesimalGaugeAlgebra r s} (ha : ContinuousOn a (Icc 0 1)) : Continuous (clampedLinePotential a) := by
  unfold clampedLinePotential
  refine firstSlotInclusion.continuous.comp (ha.comp_continuous (continuous_clampUnitInterval.comp ?_) fun u => clampUnitInterval_mem _)
  exact (PiLp.continuous_apply 2 _ 0)

theorem continuousOn_segmentTransportCoeff {A : GaugePotential r s} {x y : RealFourSpace} (hA : ContinuousOn A (segment ℝ x y)) :
    ContinuousOn (segmentTransportCoeff A x y) (Icc 0 1) := by
  have hp : ContinuousOn (fun σ : ℝ => A (x + σ • (y - x))) (Icc 0 1) := by
    refine hA.comp (by fun_prop) ?_
    intro σ hσ
    rw [segment_eq_image']
    exact ⟨σ, hσ, rfl⟩
  unfold segmentTransportCoeff
  refine continuousOn_finsetSum _ fun m _ => ?_
  exact (continuousOn_const (c := ((y - x) m : ℝ))).smul ((piLpProj (InfinitesimalGaugeAlgebra r s) m).continuous.comp_continuousOn hp)

theorem norm_sub_transport_clampedLinePotential_le [Fact SegmentTransportProperties] {a a' : ℝ → InfinitesimalGaugeAlgebra r s} {c : ℝ} (ha : ContinuousOn a (Icc 0 1))
    (ha' : ContinuousOn a' (Icc 0 1)) (h : ∀ σ ∈ Icc (0 : ℝ) 1, ‖a σ - a' σ‖ ≤ c) :
    ‖segmentParallelTransport (clampedLinePotential a) 0 firstBasisVector - segmentParallelTransport (clampedLinePotential a') 0 firstBasisVector‖ ≤ 2 * c := by
  have H := (((Fact.out : SegmentTransportProperties) r s ∅ (clampedLinePotential a) isOpen_empty convex_empty
    contDiffOn_empty).2.2.2 (clampedLinePotential a') 0 firstBasisVector (continuous_clampedLinePotential ha).continuousOn (continuous_clampedLinePotential ha').continuousOn).1
  have he : ‖firstBasisVector‖ = 1 := by simp [firstBasisVector]
  simp only [sub_zero, zero_add, he, one_mul] at H
  refine H.trans ?_
  have h2 : ‖∫ σ in (0 : ℝ)..1, ‖clampedLinePotential a (σ • firstBasisVector) - clampedLinePotential a' (σ • firstBasisVector)‖‖ ≤ c * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro σ hσ
    rw [Set.uIoc_of_le zero_le_one] at hσ
    have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
    have h0 : (σ • firstBasisVector) 0 = σ := by simp [firstBasisVector]
    simp only [clampedLinePotential, ← map_sub, norm_firstSlotInclusion, h0, norm_norm, clampUnitInterval_of_mem hσ']
    exact h σ hσ'
  have h3 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h2)
  norm_num at h3
  linarith

theorem exists_contDiff_norm_sub_le {a : ℝ → InfinitesimalGaugeAlgebra r s} (ha : ContinuousOn a (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ → InfinitesimalGaugeAlgebra r s, ContDiff ℝ ∞ b ∧ ∀ σ ∈ Icc (0 : ℝ) 1, ‖a σ - b σ‖ ≤ ε := by
  have hc : ∀ α, ContinuousOn (fun σ => a σ α) (Icc 0 1) := fun α =>
    (PiLp.continuous_apply 2 _ α).comp_continuousOn ha
  set N : ℕ := Fintype.card (GaugeAlgebraBasisIndex r s)
  choose p hp using fun α =>
    exists_polynomial_near_of_continuousOn 0 1 _ (hc α) (ε / (N + 1)) (by positivity)
  refine ⟨fun σ => ∑ α, (p α).eval σ • InfinitesimalGaugeAlgebra.basisVector α, ?_, fun σ hσ => ?_⟩
  · exact ContDiff.sum fun α _ => (by convert Polynomial.contDiff_aeval (𝕜 := ℝ) (p α) ∞ using 2 <;> first | rfl | simp [Polynomial.aeval_def] : ContDiff ℝ ∞ fun σ : ℝ => (p α).eval σ).smul contDiff_const
  · have : a σ - ∑ α, (p α).eval σ • InfinitesimalGaugeAlgebra.basisVector α = ∑ α, (a σ α - (p α).eval σ) • InfinitesimalGaugeAlgebra.basisVector α := by
      ext β
      simp [InfinitesimalGaugeAlgebra.basisVector, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, -Fintype.sum_sum_type]
    rw [this]
    calc _ ≤ ∑ α, ‖(a σ α - (p α).eval σ) • InfinitesimalGaugeAlgebra.basisVector α‖ := norm_sum_le _ _
      _ ≤ ∑ α : GaugeAlgebraBasisIndex r s, ε / (N + 1) := Finset.sum_le_sum fun α _ => by
          rw [norm_smul, InfinitesimalGaugeAlgebra.basisVector, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
            abs_sub_comm]
          exact (hp α σ hσ).le
      _ = N * (ε / (N + 1)) := by simp [N]
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith

theorem transport_linePotential_mem_unitary_of_contDiff [Fact SegmentTransportProperties] {b : ℝ → InfinitesimalGaugeAlgebra r s} (hb : ContDiff ℝ ∞ b) :
    segmentParallelTransport (linePotential b) 0 firstBasisVector ∈ unitary (GaugeAmbientAlgebra r s) := by
  have hs : ContDiff ℝ ∞ (linePotential b) := firstSlotInclusion.contDiff.comp (hb.comp (piLpProj ℝ (0 : Fin 4)).contDiff)
  exact (((Fact.out : SegmentTransportProperties) r s univ (linePotential b) isOpen_univ convex_univ hs.contDiffOn).1
    0 trivial firstBasisVector trivial).1

theorem transport_clampedLinePotential_mem_unitary [Fact SegmentTransportProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] {a : ℝ → InfinitesimalGaugeAlgebra r s} (ha : ContinuousOn a (Icc 0 1)) :
    segmentParallelTransport (clampedLinePotential a) 0 firstBasisVector ∈ unitary (GaugeAmbientAlgebra r s) := by
  have hcl : IsClosed (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1.isClosed
  refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨b, hb, hbs⟩ := exists_contDiff_norm_sub_le ha (ε / 4) (by positivity)
  refine ⟨segmentParallelTransport (linePotential b) 0 firstBasisVector, transport_linePotential_mem_unitary_of_contDiff hb, ?_⟩
  have he : segmentParallelTransport (linePotential b) 0 firstBasisVector = segmentParallelTransport (clampedLinePotential b) 0 firstBasisVector :=
    segmentParallelTransport_congr fun σ hσ => by rw [segmentTransportCoeff_linePotential, segmentTransportCoeff_clampedLinePotential, clampUnitInterval_of_mem hσ]
  rw [dist_eq_norm, he]
  have := norm_sub_transport_clampedLinePotential_le ha hb.continuous.continuousOn hbs
  linarith

theorem norm_sub_segmentParallelTransport_le_and_mem_unitary [Fact SegmentTransportProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] (A A' : GaugePotential r s) (x y x' y' : RealFourSpace) (c : ℝ)
    (hA : ContinuousOn A (segment ℝ x y)) (hA' : ContinuousOn A' (segment ℝ x' y'))
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, ‖∑ m, (y - x) m • A (x + σ • (y - x)) m -
      ∑ m, (y' - x') m • A' (x' + σ • (y' - x')) m‖ ≤ c) :
    ‖segmentParallelTransport A x y - segmentParallelTransport A' x' y'‖ ≤ 2 * c ∧ segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [segmentParallelTransport_eq_clampedLinePotential A, segmentParallelTransport_eq_clampedLinePotential A']
  exact ⟨norm_sub_transport_clampedLinePotential_le (continuousOn_segmentTransportCoeff hA) (continuousOn_segmentTransportCoeff hA') h, transport_clampedLinePotential_mem_unitary (continuousOn_segmentTransportCoeff hA)⟩

theorem cotangentTensorMap_apply_eq_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W)
    (i : Fin 4) : pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]

theorem sum_smul_single_eq (v : RealFourSpace) : ∑ m, v m • EuclideanSpace.single m (1 : ℝ) = v := by
  ext i
  simp [Pi.single_apply]

theorem segmentParallelTransport_pullbackPotential_affine (A : GaugePotential r s) (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace) :
    segmentParallelTransport (pullbackPotential A (fun u => b + L u) fun _ => L) x y = segmentParallelTransport A (b + L x) (b + L y) := by
  apply segmentParallelTransport_congr
  intro σ _
  have hp : b + L (x + σ • (y - x)) = b + L x + σ • (b + L y - (b + L x)) := by
    simp only [map_add, map_smul, map_sub]; abel
  have hv : ∀ j, (b + L y - (b + L x)) j = ∑ m, (y - x) m * L (EuclideanSpace.single m 1) j := by
    intro j
    have : b + L y - (b + L x) = ∑ m, (y - x) m • L (EuclideanSpace.single m 1) := by
      have e1 : b + L y - (b + L x) = L (y - x) := by rw [map_sub]; abel
      rw [e1]
      conv_lhs => rw [← sum_smul_single_eq (y - x)]
      simp only [map_sum, map_smul]
    rw [this]
    simp
  simp only [segmentTransportCoeff, pullbackPotential, cotangentTensorMap_apply_eq_sum, ContinuousLinearMap.id_apply, hp, hv]
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

end SegmentTransportContinuity
end MonopoleEquations
