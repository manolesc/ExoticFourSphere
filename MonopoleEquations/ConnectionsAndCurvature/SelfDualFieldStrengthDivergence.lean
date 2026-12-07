import MonopoleEquations.ConnectionsAndCurvature.FieldStrengthCyclicIdentity
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFieldStrengthDivergence

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sum_selfDualInclusion_eq_sum_antiSelfDualInclusion (B : Fin 4 → CotangentTensor (CotangentTensor W)) (hB : ∀ i j k, B i j k + B j k i + B k i j = 0) :
    ∑ i, selfDualToTwoTensor W (selfDualComponents W (antisymmetrize W (B i))) i = ∑ i, antiSelfDualInclusion W (antiSelfDualComponents W (antisymmetrize W (B i))) i := by
  refine PiLp.ext fun k => ?_
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [selfDualToTwoTensor, antiSelfDualInclusion, selfDualComponents, antiSelfDualComponents, piLpCLM_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  fin_cases k <;> simp [quaternionBasis, imCoords, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  all_goals first
    | linear_combination (norm := module) hB 1 2 3 - hB 1 3 2
    | linear_combination (norm := module) hB 1 3 2 - hB 1 2 3
    | linear_combination (norm := module) hB 0 2 3 - hB 0 3 2
    | linear_combination (norm := module) hB 0 3 2 - hB 0 2 3
    | linear_combination (norm := module) hB 0 1 3 - hB 0 3 1
    | linear_combination (norm := module) hB 0 3 1 - hB 0 1 3
    | linear_combination (norm := module) hB 0 1 2 - hB 0 2 1
variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {Γ : Connection W}

theorem covariantDerivAlong_swap_of_antisymm {w : RealFourSpace → CotangentTensor (CotangentTensor W)} (hU : IsOpen U) (hx : x ∈ U)
    (hw : ∀ y ∈ U, ∀ p q, w y q p = -w y p q) (hd : DifferentiableAt ℝ w x) (a p q : Fin 4) :
    covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) a w x q p = -covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) a w x p q := by
  have hev : (fun y => w y q p) =ᶠ[𝓝 x] (fun y => -w y p q) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hw y hy p q
  rw [covariantDerivAlong_cotangentTensor_two_apply hd, covariantDerivAlong_cotangentTensor_two_apply hd, (covariantDerivAlong_congr (e := e) (Γ := Γ) hev a).eq_of_nhds, covariantDerivAlong_neg]
  have h1 : ∑ m, e.connectionCoeff a q m x • w x m p = -∑ m, e.connectionCoeff a q m x • w x p m := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [hw x hx p m, smul_neg]
  have h2 : ∑ m, e.connectionCoeff a p m x • w x q m = -∑ m, e.connectionCoeff a p m x • w x m q := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [hw x hx m q, smul_neg]
  rw [h1, h2]; abel

theorem half_selfDualInclusion_add_antiSelfDualInclusion (hFA : TwoFormDecomposition) (X : CotangentTensor (CotangentTensor W)) (hX : ∀ i j, X j i = -X i j) :
    (1 / 2 : ℝ) • selfDualToTwoTensor W (selfDualComponents W (antisymmetrize W X)) + (1 / 2 : ℝ) • antiSelfDualInclusion W (antiSelfDualComponents W (antisymmetrize W X)) = X := by
  obtain ⟨h1, -, h3⟩ := hFA.eq_selfDual_add_antiSelfDual_of_skew X hX
  rw [h3, map_smul, map_smul, map_smul, map_smul, smul_smul, smul_smul]
  norm_num
  exact h1.symm
end

section
variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {x : RealFourSpace}

theorem antisymmetrize_fieldStrength (y : RealFourSpace) : antisymmetrize _ (fieldStrength e A y) = (2 : ℝ) • fieldStrength e A y :=
  PiLp.ext fun i => PiLp.ext fun j => by
    rw [antisymmetrize_apply, fieldStrength_swap e A y i j, PiLp.smul_apply, PiLp.smul_apply, two_smul, sub_neg_eq_add]

theorem covariantDerivAlong_selfDualFieldStrength (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (i : Fin 4) :
    covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x = (1 / 2 : ℝ) •
      selfDualToTwoTensor _ (selfDualComponents _ (antisymmetrize _ (covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (fieldStrength e A) x))) := by
  have hpar := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U (adjointConnection A)).2.2.1 (hFA.inclusions_projections_isParallel e U (adjointConnection A)).1
  have hfun : (fun y => selfDualToTwoTensor (InfinitesimalGaugeAlgebra r s) (selfDualFieldStrength e A y)) = fun y => (1 / 2 : ℝ) •
      (fun _ => selfDualToTwoTensor (InfinitesimalGaugeAlgebra r s) ∘L (selfDualComponents (InfinitesimalGaugeAlgebra r s) ∘L antisymmetrize (InfinitesimalGaugeAlgebra r s))) y (fieldStrength e A y) := by
    funext y
    simp only [ContinuousLinearMap.comp_apply, antisymmetrize_fieldStrength, map_smul, smul_smul]
    norm_num
    rfl
  rw [hfun, covariantDerivAlong_const_smul, hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt (contDiffOn_fieldStrength he hA) hx) i]
  rfl

theorem covariantDerivAlong_antiSelfDualFieldStrength (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) (i : Fin 4) :
    covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (fun y => antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)) x = (1 / 2 : ℝ) •
      antiSelfDualInclusion _ (antiSelfDualComponents _ (antisymmetrize _ (covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (fieldStrength e A) x))) := by
  have hpar := hPA.isParallel_comp he.isOpen (hFA.inclusions_projections_isParallel e U (adjointConnection A)).2.2.2 (hFA.inclusions_projections_isParallel e U (adjointConnection A)).2.1
  have hfun : (fun y => antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) (antiSelfDualFieldStrength e A y)) = fun y => (1 / 2 : ℝ) •
      (fun _ => antiSelfDualInclusion (InfinitesimalGaugeAlgebra r s) ∘L (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) ∘L antisymmetrize (InfinitesimalGaugeAlgebra r s))) y (fieldStrength e A y) := by
    funext y
    simp only [ContinuousLinearMap.comp_apply, antisymmetrize_fieldStrength, map_smul, smul_smul]
    norm_num
    rfl
  rw [hfun, covariantDerivAlong_const_smul, hPA.covariantDerivAlong_map_eq he.isOpen hpar x hx (he.differentiableAt (contDiffOn_fieldStrength he hA) hx) i]
  rfl

theorem divergence_selfDualFieldStrength_eq (hFA : TwoFormDecomposition) (hPA : ParallelMapProperties) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hx : x ∈ U) :
    divergence e ((adjointConnection A).cotangentTensor e) (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x =
        divergence e ((adjointConnection A).cotangentTensor e) (fun y => antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)) x ∧
      divergence e ((adjointConnection A).cotangentTensor e) (fieldStrength e A) x =
        (2 : ℝ) • divergence e ((adjointConnection A).cotangentTensor e) (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x := by
  set Bf : Fin 4 → CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) := fun i => covariantDerivAlong e (((adjointConnection A).cotangentTensor e).cotangentTensor e) i (fieldStrength e A) x
    with hBf
  have hP : divergence e ((adjointConnection A).cotangentTensor e) (fun y => selfDualToTwoTensor _ (selfDualFieldStrength e A y)) x =
      (1 / 2 : ℝ) • ∑ i, selfDualToTwoTensor _ (selfDualComponents _ (antisymmetrize _ (Bf i))) i := by
    unfold divergence
    simp only [covariantDeriv_apply, covariantDerivAlong_selfDualFieldStrength hFA hPA he hA hx, PiLp.smul_apply, Finset.smul_sum]
    rfl
  have hM : divergence e ((adjointConnection A).cotangentTensor e) (fun y => antiSelfDualInclusion _ (antiSelfDualFieldStrength e A y)) x =
      (1 / 2 : ℝ) • ∑ i, antiSelfDualInclusion _ (antiSelfDualComponents _ (antisymmetrize _ (Bf i))) i := by
    unfold divergence
    simp only [covariantDeriv_apply, covariantDerivAlong_antiSelfDualFieldStrength hFA hPA he hA hx, PiLp.smul_apply, Finset.smul_sum]
    rfl
  have hBi : ∀ i j k, Bf i j k + Bf j k i + Bf k i j = 0 := fun i j k => cyclic_covariantDeriv_fieldStrength_eq_zero he hA hx i j k
  have hsk : ∀ i j k, Bf i k j = -Bf i j k := fun i j k =>
    covariantDerivAlong_swap_of_antisymm he.isOpen hx (fun y _ p q => fieldStrength_swap e A y p q) (he.differentiableAt (contDiffOn_fieldStrength he hA) hx) i j k
  have hdF : divergence e ((adjointConnection A).cotangentTensor e) (fieldStrength e A) x = ∑ i, Bf i i := rfl
  refine ⟨by rw [hP, hM, sum_selfDualInclusion_eq_sum_antiSelfDualInclusion Bf hBi], ?_⟩
  calc divergence e ((adjointConnection A).cotangentTensor e) (fieldStrength e A) x
      = ∑ i, ((1 / 2 : ℝ) • selfDualToTwoTensor _ (selfDualComponents _ (antisymmetrize _ (Bf i))) + (1 / 2 : ℝ) • antiSelfDualInclusion _ (antiSelfDualComponents _ (antisymmetrize _ (Bf i)))) i := by
        rw [hdF]
        exact Finset.sum_congr rfl fun i _ => by rw [half_selfDualInclusion_add_antiSelfDualInclusion hFA (Bf i) (fun a b => hsk i a b)]
    _ = (1 / 2 : ℝ) • ∑ i, selfDualToTwoTensor _ (selfDualComponents _ (antisymmetrize _ (Bf i))) i +
        (1 / 2 : ℝ) • ∑ i, antiSelfDualInclusion _ (antiSelfDualComponents _ (antisymmetrize _ (Bf i))) i := by
        simp only [PiLp.add_apply, PiLp.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]
    _ = _ := by rw [hP, ← sum_selfDualInclusion_eq_sum_antiSelfDualInclusion Bf hBi]; module
end

end SelfDualFieldStrengthDivergence
end MonopoleEquations
