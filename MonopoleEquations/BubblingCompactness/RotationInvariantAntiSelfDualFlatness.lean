import MonopoleEquations.BubblingCompactness.InvariantAntiSelfDualContractedDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace InvariantAntiSelfDualPotential
variable {r s : ℕ}

theorem norm_fieldStrength_flat_eq_of_selfDual_eq_zero {A : GaugePotential r s} (hA : ContDiffOn ℝ ∞ A {0}ᶜ)
    (hP : ∀ y, y ≠ 0 → selfDualFieldStrength Frame.flat A y = 0) (y : RealFourSpace) (hy : y ≠ 0) :
    ‖fieldStrength Frame.flat A y‖ = ‖antiSelfDualFieldStrength Frame.flat A y‖ := by
  have he := Frame.isSmoothOn_flat (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set RealFourSpace))
  obtain ⟨-, -, -, hskew, -, -⟩ := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA
  have h := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (fieldStrength Frame.flat A y) (fun i j => hskew y i j)).2.1
  have h0 : selfDualComponents (InfinitesimalGaugeAlgebra r s) (fieldStrength Frame.flat A y) = 0 := hP y hy
  rw [h0, norm_zero] at h
  have h2 : ‖fieldStrength Frame.flat A y‖ ^ 2 = ‖antiSelfDualFieldStrength Frame.flat A y‖ ^ 2 := by rw [h]; simp [antiSelfDualFieldStrength]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

end InvariantAntiSelfDualPotential

open InvariantAntiSelfDualPotential in
theorem rotationInvariantAntiSelfDualIsFlat [Fact DecayingSubharmonicSectionVanishes] : RotationInvariantAntiSelfDualIsFlat := by
  intro r s A I hI _hre hA hP hM hdec hinv y hy
  have hU : IsOpen ({0}ᶜ : Set RealFourSpace) := isOpen_compl_singleton
  have he := Frame.isSmoothOn_flat hU
  obtain ⟨hmet, -, -, hskew, -, -⟩ := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature he hA
  have hu := contDiffOn_contractLeftMulVectorField (I := I) hA
  obtain ⟨C0, hC0⟩ := hM
  have hbdd : ∃ C, ∀ y : RealFourSpace, y ≠ 0 → ‖y‖ < 1 → ‖contractLeftMulVectorField A I y‖ ≤ C := by
    refine exists_bound_near_zero_of_norm_covariantDerivAlong_le (adjointConnection A) (contractLeftMulVectorField A I) hmet hu (4 * ‖I‖ * max C0 0) (by positivity) ?_
    intro z hz hz1 j
    rw [covariantDerivAlong_contractLeftMulVectorField hA hinv z hz j, norm_neg]
    calc ‖∑ m, leftRightMulCLM I 1 z m • fieldStrength Frame.flat A z m j‖ ≤ 4 * ‖leftRightMulCLM I 1 z‖ * max C0 0 :=
          norm_sum_smul_le _ _ _ fun m => ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ m)).trans
            ((norm_fieldStrength_flat_eq_of_selfDual_eq_zero hA hP z hz).le.trans ((hC0 z hz).trans (le_max_left _ _)))
      _ ≤ 4 * ‖I‖ * max C0 0 := by
          rw [norm_leftRightMulCLM_one]
          have : ‖I‖ * ‖z‖ ≤ ‖I‖ := by
            calc ‖I‖ * ‖z‖ ≤ ‖I‖ * 1 := mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)
              _ = ‖I‖ := mul_one _
          have hm : 0 ≤ max C0 0 := le_max_right _ _
          nlinarith
  have htend := tendsto_contractLeftMulVectorField_cocompact (A := A) I hdec
  have hz := (Fact.out : DecayingSubharmonicSectionVanishes) (InfinitesimalGaugeAlgebra r s) (adjointConnection A) (contractLeftMulVectorField A I) hmet hu
    (fun y hy => by rw [divCovariantDeriv_contractLeftMulVectorField_eq_zero hA hP hinv y hy]; simp) hbdd htend
  have hcov0 : ∀ j, covariantDerivAlong Frame.flat (adjointConnection A) j (contractLeftMulVectorField A I) y = 0 := by
    intro j
    have hev : contractLeftMulVectorField A I =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz' => hz z hz'
    rw [(covariantDerivAlong_congr hev j).eq_of_nhds]
    simp [covariantDerivAlong]
  have hk : ∀ j, ∑ m, leftRightMulCLM I 1 y m • fieldStrength Frame.flat A y m j = 0 := fun j => by
    have := covariantDerivAlong_contractLeftMulVectorField hA hinv y hy j
    rw [hcov0 j] at this
    exact neg_eq_zero.mp this.symm
  exact antiSelfDualPart_eq_zero_of_contract_eq_zero _ (fun i j => hskew y i j) (hP y hy) _ (leftRightMulCLM_one_ne_zero I hI y hy) hk

instance instFactFlatnessInvariant [Fact DecayingSubharmonicSectionVanishes] : Fact RotationInvariantAntiSelfDualIsFlat := ⟨rotationInvariantAntiSelfDualIsFlat⟩

end MonopoleEquations
