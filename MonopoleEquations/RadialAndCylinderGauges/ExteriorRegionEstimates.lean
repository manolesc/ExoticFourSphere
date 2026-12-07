import MonopoleEquations.RadialAndCylinderGauges.ExteriorBoundedDerivativeClosure
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExteriorWeightedDerivBounds
open PlanarFieldEquations

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma allDerivsBounded_and_weightedL2_sub_of_linearSystem [Fact DiscSupInterpolationBounds] [FiniteDimensional ℝ A] (G : ℂ → A) (l : A) (L₁ L₂ : ℂ → A →L[ℝ] A)
    (hG : ContDiffOn ℝ ∞ G puncturedPlane) (h1 : ContDiffOn ℝ ∞ L₁ puncturedPlane) (h2 : ContDiffOn ℝ ∞ L₂ puncturedPlane)
    (hb : ∃ C, ∀ z ∈ puncturedPlane, ‖G z‖ ≤ C) (hl : ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C fun z => G z - l) (hF1 : AllDerivsWeightedL2AwayFromOrigin L₁)
    (hF2 : AllDerivsWeightedL2AwayFromOrigin L₂) (hd : ∀ z ∈ puncturedPlane, derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z)) :
    AllDerivsBoundedAwayFromOrigin G ∧ AllDerivsWeightedL2AwayFromOrigin fun z => G z - l := by
  let ev : (A →L[ℝ] A) →L[ℝ] A →L[ℝ] A := ContinuousLinearMap.id ℝ (A →L[ℝ] A)
  have q1 : EqOn (fun x => ev (L₁ x) (G x)) (derivAlongReal G) puncturedPlane := fun x hx => by rw [(hd x hx).1]; rfl
  have q2 : EqOn (fun x => ev (L₂ x) (G x)) (derivAlongImag G) puncturedPlane := fun x hx => by rw [(hd x hx).2]; rfl
  have hb1 := allDerivsBoundedAwayFromOrigin_of_weightedL2 h1 hF1
  have hb2 := allDerivsBoundedAwayFromOrigin_of_weightedL2 h2 hF2
  choose c1 hc1 using hb1
  choose c2 hc2 using hb2
  have key : ∀ n, ∃ C, ∀ i ≤ n, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → iteratedFDerivNorm i G z ≤ C := by
    intro n
    induction n with
    | zero =>
      obtain ⟨C, hC⟩ := hb
      exact ⟨C, fun i hi z hz => by
        obtain rfl : i = 0 := by omega
        rw [iteratedFDerivNorm_zero]; exact hC z (mem_puncturedPlane_of_mem_halfNormExterior hz)⟩
    | succ n ih =>
      obtain ⟨C, hC⟩ := ih
      have bnd : ∀ (L : ℂ → A →L[ℝ] A) (c : ℕ → ℝ), ContDiffOn ℝ ∞ L puncturedPlane →
          (∀ i z, 1 / 2 ≤ ‖z‖ → iteratedFDerivNorm i L z ≤ c i) → ∀ z : ℂ, 1 / 2 ≤ ‖z‖ →
          iteratedFDerivNorm n (fun x => ev (L x) (G x)) z ≤
            ‖ev‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * max (c i) 0 * max C 0 := by
        intro L c hL hc z hz
        refine (iteratedFDerivNorm_bilinear_le isOpen_puncturedPlane ev hL hG (mem_puncturedPlane_of_mem_halfNormExterior hz) n).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
        have a := (hc i z hz).trans (le_max_left _ (0 : ℝ))
        have b := (hC (n - i) (Nat.sub_le _ _) z hz).trans (le_max_left _ (0 : ℝ))
        have b0 := iteratedFDerivNorm_nonneg (n - i) G z
        have hch : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
        have m1 : (n.choose i : ℝ) * iteratedFDerivNorm i L z ≤ (n.choose i : ℝ) * max (c i) 0 :=
          mul_le_mul_of_nonneg_left a hch
        exact mul_le_mul m1 b b0 (mul_nonneg hch (le_max_right _ _))
      refine ⟨max C (fderivNormBoundConst A * (‖ev‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * max (c1 i) 0 * max C 0 +
          ‖ev‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * max (c2 i) 0 * max C 0)),
        fun i hi z hz => ?_⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact (hC i (by omega) z hz).trans (le_max_left _ _)
      · obtain rfl : i = n + 1 := by omega
        have hz' := mem_puncturedPlane_of_mem_halfNormExterior hz
        have s := iteratedFDerivNorm_succ_le isOpen_puncturedPlane hG hz' n
        have e1 := iteratedFDerivNorm_congr_of_eqOn isOpen_puncturedPlane q1 hz' n
        have e2 := iteratedFDerivNorm_congr_of_eqOn isOpen_puncturedPlane q2 hz' n
        have b1 := bnd L₁ c1 h1 hc1 z hz
        have b2 := bnd L₂ c2 h2 hc2 z hz
        rw [e1] at b1
        rw [e2] at b2
        have k := fderivNormBoundConst_nonneg (A := A)
        refine le_trans ?_ (le_max_right _ _)
        exact s.trans (mul_le_mul_of_nonneg_left (add_le_add b1 b2) k)
  have hbG : AllDerivsBoundedAwayFromOrigin G := fun j => let ⟨C, hC⟩ := key j; ⟨C, hC j le_rfl⟩
  refine ⟨hbG, ?_⟩
  have hdt : AllDerivsWeightedL2AwayFromOrigin (derivAlongReal G) := allDerivsWeightedL2AwayFromOrigin_congr (allDerivsWeightedL2AwayFromOrigin_bilinear h1 hF1 ev hG hbG) q1
  have hdh : AllDerivsWeightedL2AwayFromOrigin (derivAlongImag G) := allDerivsWeightedL2AwayFromOrigin_congr (allDerivsWeightedL2AwayFromOrigin_bilinear h2 hF2 ev hG hbG) q2
  have hGl : ContDiffOn ℝ ∞ (fun z => G z - l) puncturedPlane := hG.sub contDiffOn_const
  have et : derivAlongReal (fun z => G z - l) = derivAlongReal G := by funext z; simp only [derivAlongReal, fderiv_sub_const]
  have eh : derivAlongImag (fun z => G z - l) = derivAlongImag G := by funext z; simp only [derivAlongImag, fderiv_sub_const]
  refine allDerivsWeightedL2AwayFromOrigin_iff.2 fun j => ?_
  cases j with
  | zero => obtain ⟨C, hC⟩ := hl; exact (weightedL2BoundAwayFromOrigin_zero_iff.1 hC).1
  | succ j =>
    refine integrableOn_halfNormExterior_of_le (continuousOn_coshWeight_mul_iteratedFDerivNorm_sq hGl (j + 1)) (((allDerivsWeightedL2AwayFromOrigin_iff.1 hdt j).const_mul (2 * fderivNormBoundConst A ^ 2)).add
      ((allDerivsWeightedL2AwayFromOrigin_iff.1 hdh j).const_mul (2 * fderivNormBoundConst A ^ 2))) fun z hz => ?_
    have s := iteratedFDerivNorm_succ_le isOpen_puncturedPlane hGl (mem_puncturedPlane_of_mem_halfNormExterior hz) j
    rw [et, eh] at s
    have k := fderivNormBoundConst_nonneg (A := A)
    have a0 := iteratedFDerivNorm_nonneg j (derivAlongReal G) z
    have b0 := iteratedFDerivNorm_nonneg j (derivAlongImag G) z
    have s1 := pow_le_pow_left₀ (iteratedFDerivNorm_nonneg _ _ _) s 2
    have s2 : (fderivNormBoundConst A * (iteratedFDerivNorm j (derivAlongReal G) z + iteratedFDerivNorm j (derivAlongImag G) z)) ^ 2 ≤
        2 * fderivNormBoundConst A ^ 2 * iteratedFDerivNorm j (derivAlongReal G) z ^ 2 + 2 * fderivNormBoundConst A ^ 2 * iteratedFDerivNorm j (derivAlongImag G) z ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (fderivNormBoundConst A)) (sq_nonneg (iteratedFDerivNorm j (derivAlongReal G) z - iteratedFDerivNorm j (derivAlongImag G) z))]
    rw [Real.norm_of_nonneg (mul_nonneg (coshWeight_nonneg z) (sq_nonneg _))]
    have s3 := mul_le_mul_of_nonneg_left (s1.trans s2) (coshWeight_nonneg z)
    simp only [Pi.add_apply]
    nlinarith [s3]

end ExteriorWeightedDerivBounds
open ExteriorWeightedDerivBounds

theorem awayFromOriginCalculus [Fact DiscSupInterpolationBounds] : AwayFromOriginCalculus := by
  intro A _ _ _ A' _ _ _ A'' _ _ _
  refine ⟨fun f hf hF => ⟨allDerivsBoundedAwayFromOrigin_of_weightedL2 hf hF, tendsto_cocompact_zero_of_allDerivsWeightedL2 hf hF, allDerivsWeightedL2AwayFromOrigin_derivAlongReal hf hF, allDerivsWeightedL2AwayFromOrigin_derivAlongImag hf hF,
      fun g h => allDerivsWeightedL2AwayFromOrigin_congr hF h, fun g hg hG => allDerivsWeightedL2AwayFromOrigin_add hf hg hF hG, fun L => allDerivsWeightedL2AwayFromOrigin_clm_apply hf hF L,
      fun L g hg hG => allDerivsWeightedL2AwayFromOrigin_bilinear hf hF L hg hG, exists_radii_tendsto_semicircle_integral_zero hf hF⟩,
    fun f g R d hf hd he hg => allDerivsWeightedL2AwayFromOrigin_of_eq_outside_ball hf hd he hg,
    fun f g K R hf _ hg h => exists_weightedL2BoundAwayFromOrigin_of_norm_le hf hg h,
    fun f g hf hg hbf hbg => ⟨allDerivsBoundedAwayFromOrigin_prod hf hg hbf hbg, fun L => allDerivsBoundedAwayFromOrigin_bilinear hf hg hbf hbg L,
      fun G hG => allDerivsBoundedAwayFromOrigin_comp_contDiff hf hbf G hG⟩,
    fun G l L₁ L₂ hG h1 h2 hb hl hF1 hF2 hd => allDerivsBounded_and_weightedL2_sub_of_linearSystem G l L₁ L₂ hG h1 h2 hb hl hF1 hF2 hd⟩

instance instFactFarRegionEstimatesOfDiscEmbeddingInequality [Fact DiscSupInterpolationBounds] : Fact AwayFromOriginCalculus := ⟨awayFromOriginCalculus⟩

end MonopoleEquations
