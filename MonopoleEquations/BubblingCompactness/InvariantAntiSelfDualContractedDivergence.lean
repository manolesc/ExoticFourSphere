import MonopoleEquations.BubblingCompactness.InvariantAntiSelfDualContractedField
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace InvariantAntiSelfDualPotential
variable {r s : ℕ}

theorem piLp_finset_sum_apply {κ ι W : Type} [Fintype κ] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (t : Finset ι)
    (f : ι → PiLp 2 (fun _ : κ => W)) (j : κ) : (∑ i ∈ t, f i) j = ∑ i ∈ t, f i j := by
  rw [← piLpProj_apply, map_sum]; rfl

theorem contDiffOn_contractLeftMulVectorField {A : GaugePotential r s} {I : ℍ} (hA : ContDiffOn ℝ ∞ A {0}ᶜ) :
    ContDiffOn ℝ ∞ (contractLeftMulVectorField A I) {0}ᶜ := by
  rw [contractLeftMulVectorField_eq]
  exact ContDiffOn.sum fun m _ => ((piLpProj ℝ m ∘L leftRightMulCLM I 1).contDiff.contDiffOn).smul
    ((piLpProj (InfinitesimalGaugeAlgebra r s) m).contDiff.comp_contDiffOn hA)

theorem divCovariantDeriv_contractLeftMulVectorField_eq_zero {A : GaugePotential r s} {I : ℍ} (hA : ContDiffOn ℝ ∞ A {0}ᶜ)
    (hP : ∀ y, y ≠ 0 → selfDualFieldStrength Frame.flat A y = 0)
    (hinv : ∀ (σ : ℝ) y, y ≠ 0 → pullbackSimilarity A 0 (NormedSpace.exp (σ • I)) y = A y) (y : RealFourSpace) (hy : y ≠ 0) :
    divCovariantDeriv Frame.flat (adjointConnection A) (contractLeftMulVectorField A I) y = 0 := by
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have he := Frame.isSmoothOn_flat hU
  obtain ⟨hmet, hF, -, hskew, -, -⟩ := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA
  have hΓ : ContDiffOn ℝ ∞ (adjointConnection A) {0}ᶜ := hmet.contDiffOn
  have hu := contDiffOn_contractLeftMulVectorField (I := I) hA
  have hcov : DifferentiableAt ℝ (covariantDeriv Frame.flat (adjointConnection A) (contractLeftMulVectorField A I)) y :=
    he.differentiableAt (contDiffOn_covariantDeriv he hΓ hu) hy
  have hFd : ∀ m i, DifferentiableAt ℝ (fun z => fieldStrength Frame.flat A z m i) y := fun m i =>
    (cotangentTensorEntry (InfinitesimalGaugeAlgebra r s) m i).differentiableAt.comp y (he.differentiableAt hF hy)
  have hFd1 : ∀ m, DifferentiableAt ℝ (fun z => fieldStrength Frame.flat A z m) y := fun m =>
    (piLpProj (CotangentTensor (InfinitesimalGaugeAlgebra r s)) m).differentiableAt.comp y (he.differentiableAt hF hy)
  have hd : ∀ m, DifferentiableAt ℝ (fun z => leftRightMulCLM I 1 z m) y := fun m =>
    (piLpProj ℝ m ∘L leftRightMulCLM I 1).differentiableAt
  have hterm : ∀ i, iteratedCovariantDerivTwo Frame.flat (adjointConnection A) (contractLeftMulVectorField A I) y i i =
      -∑ m, (leftRightMulCLM I 1 (EuclideanSpace.single i 1) m • fieldStrength Frame.flat A y m i +
        leftRightMulCLM I 1 y m • covariantDerivAlong Frame.flat (adjointConnection A) i (fun z => fieldStrength Frame.flat A z m i) y) := by
    intro i
    rw [secondCovariantDeriv_apply hcov]
    simp only [Frame.connectionCoeff_flat, zero_smul, Finset.sum_const_zero, sub_zero]
    have hev : covariantDerivAlong Frame.flat (adjointConnection A) i (contractLeftMulVectorField A I) =ᶠ[𝓝 y]
        fun z => -∑ m, leftRightMulCLM I 1 z m • fieldStrength Frame.flat A z m i :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => covariantDerivAlong_contractLeftMulVectorField hA hinv z hz i
    rw [(covariantDerivAlong_congr hev i).eq_of_nhds, covariantDerivAlong_neg,
      covariantDerivAlong_finset_sum (f := fun m z => leftRightMulCLM I 1 z m • fieldStrength Frame.flat A z m i) _
        (fun m _ => (hd m).smul (hFd m i))]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [covariantDerivAlong_smul (hd m) (hFd m i), flat_directionalDeriv_leftRightMulCLM]
  have hdvg : ∀ m, ∑ i, covariantDerivAlong Frame.flat (adjointConnection A) i (fun z => fieldStrength Frame.flat A z m i) y = 0 := by
    intro m
    have hB := ((Fact.out : FieldStrengthIdentities).divergence_fieldStrength_eq he hA y hy).2
    have h0 : divergence Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) (fun z => selfDualToTwoTensor _ (selfDualFieldStrength Frame.flat A z)) y = 0 := by
      have hev : (fun z => selfDualToTwoTensor (InfinitesimalGaugeAlgebra r s) (selfDualFieldStrength Frame.flat A z)) =ᶠ[𝓝 y] fun _ => 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => by simp [hP z hz]
      rw [(divergence_congr hev).eq_of_nhds]
      ext j α
      simp [divergence, covariantDeriv, covariantDerivAlong, piLp_finset_sum_apply]
    rw [h0, smul_zero] at hB
    have hc : (divergence Frame.flat ((adjointConnection A).cotangentTensor Frame.flat) (fieldStrength Frame.flat A) y) m =
        ∑ i, covariantDerivAlong Frame.flat (adjointConnection A) i (fun z => fieldStrength Frame.flat A z i m) y := by
      simp only [divergence, covariantDeriv_apply]
      rw [piLp_finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covariantDerivAlong_cotangentTensor_apply (he.differentiableAt hF hy) i i]
      simp only [Frame.connectionCoeff_flat, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [covariantDerivAlong_cotangentTensor_apply (hFd1 i) i m]
      simp only [Frame.connectionCoeff_flat, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [hB] at hc
    have hneg : ∀ i, (fun z => fieldStrength Frame.flat A z i m) = fun z => -fieldStrength Frame.flat A z m i :=
      fun i => funext fun z => hskew z m i
    simp only [hneg, covariantDerivAlong_neg, Finset.sum_neg_distrib] at hc
    have : (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)) m = 0 := rfl
    rw [this] at hc
    exact neg_eq_zero.mp hc.symm
  have h1 : ∑ i, ∑ m, leftRightMulCLM I 1 (EuclideanSpace.single i 1) m • fieldStrength Frame.flat A y m i = 0 :=
    sum_leftRightMulCLM_single_smul_eq_zero_of_selfDualPart_eq_zero _ (fun i j => hskew y i j) (hP y hy) I
  have h2 : ∑ i, ∑ m, leftRightMulCLM I 1 y m • covariantDerivAlong Frame.flat (adjointConnection A) i
      (fun z => fieldStrength Frame.flat A z m i) y = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.smul_sum, hdvg]
  calc divCovariantDeriv Frame.flat (adjointConnection A) (contractLeftMulVectorField A I) y = ∑ i, -∑ m,
        (leftRightMulCLM I 1 (EuclideanSpace.single i 1) m • fieldStrength Frame.flat A y m i +
        leftRightMulCLM I 1 y m • covariantDerivAlong Frame.flat (adjointConnection A) i (fun z => fieldStrength Frame.flat A z m i) y) := by
        rw [traceSecondCovariantDeriv_eq_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ = -((∑ i, ∑ m, leftRightMulCLM I 1 (EuclideanSpace.single i 1) m • fieldStrength Frame.flat A y m i) +
        ∑ i, ∑ m, leftRightMulCLM I 1 y m • covariantDerivAlong Frame.flat (adjointConnection A) i
          (fun z => fieldStrength Frame.flat A z m i) y) := by
        rw [Finset.sum_neg_distrib]; simp only [Finset.sum_add_distrib]
    _ = 0 := by rw [h1, h2]; simp

end InvariantAntiSelfDualPotential
end MonopoleEquations
