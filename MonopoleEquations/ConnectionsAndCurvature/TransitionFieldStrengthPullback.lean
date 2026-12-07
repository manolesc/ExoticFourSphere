import MonopoleEquations.ConnectionsAndCurvature.TransitionSelfDualTensorNorms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionFieldEquations
variable {r s : ℕ} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def bracketTensor (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (a i) (a j)

theorem fieldStrength_eq_antisymmetrize_add_bracketTensor {e : Frame} {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) :
    fieldStrength e A x = antisymmetrize _ (covariantDeriv e ((0 : Connection (InfinitesimalGaugeAlgebra r s)).cotangentTensor e) A x) + bracketTensor (A x) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have h1 : ∑ k, e.structureCoeff i j k x • A x k = ∑ k, e.connectionCoeff i j k x • A x k - ∑ k, e.connectionCoeff j i k x • A x k := by
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_smul, Frame.connectionCoeff_sub_swap]
  simp only [fieldStrength, bracketTensor, antisymmetrize_apply, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hA, PiLp.add_apply]
  simp only [covariantDerivAlong, Pi.zero_apply, zero_apply, add_zero, h1]
  abel

theorem antisymmetrize_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (T : CotangentTensor (CotangentTensor W)) :
    antisymmetrize W' (pullbackTensorMap O (pullbackTensorMap O κ) T) = pullbackTensorMap O (pullbackTensorMap O κ) (antisymmetrize W T) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp [antisymmetrize_apply, cotangentTensorMap_apply, map_sub, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem bracketTensor_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    bracketTensor (pullbackTensorMap O (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) a) = pullbackTensorMap O (pullbackTensorMap O 1) (bracketTensor a) := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp [bracketTensor, cotangentTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

theorem contDiffOn_cotangentTensorMap {U : Set RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {κ : RealFourSpace → (W →L[ℝ] W')}
    (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (O y) (κ y)) U := by
  refine contDiffOn_piLpCLM fun i => ContDiffOn.sum fun j _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun y => O y (EuclideanSpace.single i 1) j) U :=
    contDiffOn_piLp_iff.1 (hO.clm_apply contDiffOn_const) j
  exact h1.smul (hκ.clm_comp contDiffOn_const)

theorem fieldStrength_pullbackPotential [Fact NaturalUnderLocalIsometry] {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hI : e.IsLocalIsometry U e' U' ψ O) (hO : ContDiffOn ℝ ∞ O U) {A' : GaugePotential r s}
    (hA' : ContDiffOn ℝ ∞ A' U') {x : RealFourSpace} (hx : x ∈ U) :
    fieldStrength e (pullbackPotential A' ψ O) x = pullbackTensorMap (O x) (pullbackTensorMap (O x) 1) (fieldStrength e' A' (ψ x)) := by
  have hpull0 : (0 : Connection (InfinitesimalGaugeAlgebra r s)).pullback ψ O = 0 := by
    funext y i; simp [Connection.pullback]
  have hpar0 : IsParallel e U ((0 : Connection (InfinitesimalGaugeAlgebra r s)).pullback ψ O) (0 : Connection (InfinitesimalGaugeAlgebra r s))
      (fun _ => (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)) := by
    rw [hpull0]; exact ⟨contDiffOn_const, fun y _ i => by simp⟩
  have hpar := ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap hI hpar0).1
  have hsm : ContDiffOn ℝ ∞ (pullbackPotential A' ψ O) U :=
    contDiffOn_cotangentTensorMap hO contDiffOn_const |>.clm_apply (hA'.comp hI.contDiffOn hI.mapsTo)
  have hc := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hI hpar (contDiffOn_cotangentTensor hI.target_smoothOn contDiffOn_const) hA'
    (u := pullbackPotential A' ψ O) (fun y _ => rfl) x hx).1
  have hψx : ψ x ∈ U' := hI.mapsTo hx
  rw [fieldStrength_eq_antisymmetrize_add_bracketTensor (hI.source_smoothOn.differentiableAt hsm hx), fieldStrength_eq_antisymmetrize_add_bracketTensor (hI.target_smoothOn.differentiableAt hA' hψx), hc, map_add, antisymmetrize_cotangentTensorMap,
    show pullbackPotential A' ψ O x = pullbackTensorMap (O x) 1 (A' (ψ x)) from rfl, bracketTensor_cotangentTensorMap]

end TransitionFieldEquations
end MonopoleEquations
