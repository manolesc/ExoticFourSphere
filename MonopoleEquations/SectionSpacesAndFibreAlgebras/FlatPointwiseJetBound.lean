import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointwiseBoundByLineIntegral
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointwiseJetBoundCutoff
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
noncomputable section
namespace MonopoleEquations
namespace PointwiseJetBound

def coordEquivSymmNormPowFour : ℝ≥0∞ := ENNReal.ofReal (‖(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap‖ ^ 4)

theorem jetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : RealFourSpace → A)
    (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem enorm_iteratedFDeriv_sq_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (g : RealFourSpace → W) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g) (S : Set RealFourSpace)
    (hS : MeasurableSet S) (hsup : tsupport g ⊆ S) (j : ℕ) (x : RealFourSpace) :
    ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2 ≤
      coordEquivSymmNormPowFour ^ 2 * volume S * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ ^ 2 := by
  have hh : ContDiff ℝ ∞ (iteratedFDeriv ℝ j g) := hg.iteratedFDeriv_right
    (by rw [← WithTop.coe_natCast, ← WithTop.coe_add]; exact WithTop.coe_le_coe.2 le_top)
  have h1 : ‖iteratedFDeriv ℝ j g x‖ₑ ≤
      coordEquivSymmNormPowFour * ∫⁻ y, ‖iteratedFDeriv ℝ 4 (iteratedFDeriv ℝ j g) y‖ₑ :=
    enorm_le_lintegral_iteratedFDeriv_piLp 4 _ hh (hgs.iteratedFDeriv j) x
  have e : ∀ y, ‖iteratedFDeriv ℝ 4 (iteratedFDeriv ℝ j g) y‖ₑ =
      ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ := fun y => by
    rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_iteratedFDeriv, add_comm]
  simp only [e] at h1
  have hc : Continuous (iteratedFDeriv ℝ (j + 4) g) :=
    hg.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)
  have e2 : ∫⁻ y, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ =
      ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ := by
    rw [← lintegral_indicator hS]
    congr 1; funext y
    by_cases hy : y ∈ S
    · simp [hy]
    · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport
        (fun h => hy (hsup (tsupport_iteratedFDeriv_subset _ h))), enorm_zero]
  rw [e2] at h1
  calc ‖iteratedFDeriv ℝ j g x‖ₑ ^ 2
      ≤ (coordEquivSymmNormPowFour * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ) ^ 2 := pow_le_pow_left₀ zero_le h1 2
    _ = coordEquivSymmNormPowFour ^ 2 * (∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ) ^ 2 := mul_pow _ _ _
    _ ≤ coordEquivSymmNormPowFour ^ 2 * (volume S * ∫⁻ y in S, ‖iteratedFDeriv ℝ (j + 4) g y‖ₑ ^ 2) := by
        gcongr; exact sq_setLIntegral_le _ _ _ hc.enorm.measurable.aemeasurable
    _ = _ := (mul_assoc _ _ _).symm

end PointwiseJetBound
open PointwiseJetBound

theorem flatPointwiseJetBound [Fact LocalJetEstimates] : FlatPointwiseJetBound := by
  intro W _ _ _ K K' U k hN
  obtain ⟨χ, hχ, hχs, hχK', hχ1⟩ := exists_contDiff_cutoff_eventuallyEq_one hN.isCompact_inner hN.subset_interior
  have hJ := (Fact.out : LocalJetEstimates) W W W K' U (k + 4) hN.isCompact_outer hN.isOpen hN.subset_open
  obtain ⟨Cb, hCb⟩ := hJ.1 (fun y => χ y • ContinuousLinearMap.id ℝ W)
    (hχ.contDiffOn.smul contDiffOn_const)
  have hK'U : tsupport χ ⊆ U := hχK'.trans (interior_subset.trans hN.subset_open)
  have hvol : volume K' ≠ ⊤ := hN.isCompact_outer.measure_lt_top.ne
  have hA : coordEquivSymmNormPowFour ^ 2 * volume K' ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hvol
  refine ⟨((k + 1 : ℕ) : ℝ) * (coordEquivSymmNormPowFour ^ 2 * volume K').toReal * max Cb 0, fun f hf x hx => ?_⟩
  set g : RealFourSpace → W := fun y => χ y • f y with hgdef
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hN.isOpen.mem_nhds hy))
    · have h0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hK'U h))
      refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with z hz
      simp [g, hz]
  have hgs : HasCompactSupport g := hχs.smul_right
  have hgsup : tsupport g ⊆ K' :=
    (tsupport_smul_subset_left _ _).trans (hχK'.trans interior_subset)
  have hfg : ∀ j, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
    intro j
    have : f =ᶠ[𝓝 x] g := by
      filter_upwards [hχ1 x hx] with z hz
      simp [g, hz]
    exact (this.iteratedFDeriv ℝ j).eq_of_nhds
  have hgeq : (fun y => (χ y • ContinuousLinearMap.id ℝ W) (f y)) = g := by
    funext y; simp [g]
  have hcont := (hJ.2.2.2.2 f f hf hf).1
  have hint : IntegrableOn (jetNormSq (k + 4) f) K' :=
    (hcont.mono hN.subset_open).integrableOn_compact hN.isCompact_outer
  have hfn : ENNReal.ofReal (integralJetNormSq K' (k + 4) f) = ∫⁻ y in K', ENNReal.ofReal (jetNormSq (k + 4) f y) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => jetNormSq_nonneg _ _ _)
  have hj : ∀ j ∈ Finset.range (k + 1), ENNReal.ofReal (‖iteratedFDeriv ℝ j f x‖ ^ 2) ≤
      coordEquivSymmNormPowFour ^ 2 * volume K' * (ENNReal.ofReal (max Cb 0) * ENNReal.ofReal (integralJetNormSq K' (k + 4) f)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hfg j, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (enorm_iteratedFDeriv_sq_le g hg hgs K' hN.isCompact_outer.measurableSet hgsup j x).trans ?_
    gcongr
    rw [hfn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hN.isCompact_outer.measurableSet fun y hy => ?_
    rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖iteratedFDeriv ℝ (j + 4) g y‖ ^ 2 ≤ jetNormSq (k + 4) g y := by
          unfold jetNormSq
          exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g y‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
      _ ≤ Cb * jetNormSq (k + 4) f y := hgeq ▸ hCb f hf y hy
      _ ≤ max Cb 0 * jetNormSq (k + 4) f y :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormSq_nonneg _ _ _)
  have hsum : ENNReal.ofReal (jetNormSq k f x) ≤ ∑ j ∈ Finset.range (k + 1),
      coordEquivSymmNormPowFour ^ 2 * volume K' * (ENNReal.ofReal (max Cb 0) * ENNReal.ofReal (integralJetNormSq K' (k + 4) f)) := by
    rw [jetNormSq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact Finset.sum_le_sum hj
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hfn0 : 0 ≤ integralJetNormSq K' (k + 4) f := integral_nonneg fun y => jetNormSq_nonneg _ _ _
  have h3 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * (coordEquivSymmNormPowFour ^ 2 * volume K').toReal :=
    mul_nonneg h3 ENNReal.toReal_nonneg
  have h1 : 0 ≤ ((k + 1 : ℕ) : ℝ) * (coordEquivSymmNormPowFour ^ 2 * volume K').toReal * max Cb 0 :=
    mul_nonneg h2 (le_max_right _ _)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg h1 hfn0)]
  refine hsum.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h3, ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal hA]
  push_cast
  ring

instance instFactFlatPointwiseJetBoundOfLocalJetEstimates [Fact LocalJetEstimates] : Fact FlatPointwiseJetBound := ⟨flatPointwiseJetBound⟩

end MonopoleEquations
