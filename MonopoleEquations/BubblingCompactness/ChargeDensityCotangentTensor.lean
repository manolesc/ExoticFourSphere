import MonopoleEquations.BubblingCompactness.QuaternionFactorProjection
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargePullbackIntegral
open GaugeAlgebraBracketFormulas MonopoleEquations.InfinitesimalGaugeAlgebra
variable {r s : ℕ}

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def slotwiseLinearMap (L : W →L[ℝ] W') : CotangentTensor W →L[ℝ] CotangentTensor W' := piLpCLM fun i => L ∘L piLpProj W i
@[simp] theorem cotangentTensorMap_apply (L : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : slotwiseLinearMap L w i = L (w i) := rfl

theorem selfDualPart_cotangentTensorMap (L : W →L[ℝ] W') (F : CotangentTensor (CotangentTensor W)) (a : Fin 3) :
    selfDualComponents W' (slotwiseLinearMap (slotwiseLinearMap L) F) a = L (selfDualComponents W F a) := by
  fin_cases a <;> simp [selfDualComponents, cotangentTensorEntry]

theorem antiSelfDualPart_cotangentTensorMap (L : W →L[ℝ] W') (F : CotangentTensor (CotangentTensor W)) (a : Fin 3) :
    antiSelfDualComponents W' (slotwiseLinearMap (slotwiseLinearMap L) F) a = L (antiSelfDualComponents W F a) := by
  fin_cases a <;> simp [antiSelfDualComponents, cotangentTensorEntry]

theorem directionalDeriv_clm_comp (e : Frame) {u : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (L : W →L[ℝ] W')
    (i : Fin 4) : e.directionalDeriv i (fun y => L (u y)) x = L (e.directionalDeriv i u x) := by
  unfold Frame.directionalDeriv
  rw [show (fun y => L (u y)) = L ∘ u from rfl, (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl
end

theorem topologicalChargeDensity_eq_projFactorInfinitesimal (f : GaugeFactor r s) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    topologicalChargeDensity f F = topologicalChargeDensity (.inl 0) (slotwiseLinearMap (slotwiseLinearMap (projFactorInfinitesimal f)) F) := by
  simp only [topologicalChargeDensity, selfDualPart_cotangentTensorMap, antiSelfDualPart_cotangentTensorMap]
  cases f with
  | inl a =>
    simp only [GaugeAlgebraBasisIndex.factor, Fintype.sum_sum_type, Fintype.sum_prod_type, projFactorInfinitesimal_inl, Sum.map_inl,
      Sum.map_inr, Sum.inl.injEq, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, if_true, id]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single a (fun b hb => by simp [hb])]
    simp
  | inr b => simp [GaugeAlgebraBasisIndex.factor, Fintype.sum_sum_type, Fintype.sum_prod_type, projFactorInfinitesimal_inr, Fin.sum_univ_three]

theorem fieldStrength_cotangentTensorMap_projFactorInfinitesimal (e : Frame) {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) (f : GaugeFactor r s) :
    fieldStrength e (fun y => slotwiseLinearMap (projFactorInfinitesimal f) (A y)) x = slotwiseLinearMap (slotwiseLinearMap (projFactorInfinitesimal f)) (fieldStrength e A x) := by
  have hj : ∀ j, DifferentiableAt ℝ (fun y => A y j) x := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).differentiableAt.comp x hA
  ext1 i; ext1 j
  simp only [fieldStrength, cotangentTensorMap_apply, PiLp.toLp_apply]
  rw [directionalDeriv_clm_comp e (hj j), directionalDeriv_clm_comp e (hj i)]
  simp [map_sub, map_add, map_sum, map_smul, projFactorInfinitesimal_bracket]

theorem flatTopologicalChargeDensity_eq_projFactorInfinitesimal {A : GaugePotential r s} {x : RealFourSpace} (hA : DifferentiableAt ℝ A x) (f : GaugeFactor r s) :
    flatTopologicalChargeDensity f A x = flatTopologicalChargeDensity (.inl 0) (fun y => slotwiseLinearMap (projFactorInfinitesimal f) (A y)) x := by
  rw [flatTopologicalChargeDensity, flatTopologicalChargeDensity, fieldStrength_cotangentTensorMap_projFactorInfinitesimal _ hA, topologicalChargeDensity_eq_projFactorInfinitesimal]

theorem flatTopologicalChargeDensity_congr_of_eqOn {r s : ℕ} {A A' : GaugePotential r s} {U : Set RealFourSpace} (hU : IsOpen U) (h : EqOn A A' U) {x : RealFourSpace}
    (hx : x ∈ U) (f : GaugeFactor r s) : flatTopologicalChargeDensity f A x = flatTopologicalChargeDensity f A' x := by
  have hev : A =ᶠ[𝓝 x] A' := eventuallyEq_of_mem (hU.mem_nhds hx) h
  have hj : ∀ j, (fun y => A y j) =ᶠ[𝓝 x] fun y => A' y j := fun j =>
    hev.fun_comp (fun w => w j)
  unfold flatTopologicalChargeDensity
  congr 1
  simp only [fieldStrength, Frame.directionalDeriv, (hj _).fderiv_eq, h hx]

theorem flat_basisVector (i : Fin 4) : Frame.flat.basisVector i = fun _ => EuclideanSpace.single i 1 := rfl

theorem flat_structureCoeff (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  simp [Frame.structureCoeff, flat_basisVector, VectorField.lieBracket]

theorem continuous_topologicalChargeDensity {r s : ℕ} (f : GaugeFactor r s) : Continuous (topologicalChargeDensity f) := by
  unfold topologicalChargeDensity
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun α _ => ?_
  split_ifs <;> fun_prop

theorem continuousOn_flatTopologicalChargeDensity {r s : ℕ} {A : GaugePotential r s} {U : Set RealFourSpace} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (f : GaugeFactor r s) : ContinuousOn (flatTopologicalChargeDensity f A) U := by
  have hAj : ∀ j, ContDiffOn ℝ ∞ (fun y => A y j) U := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have hd : ∀ i j, ContinuousOn (fun x => Frame.flat.directionalDeriv i (fun y => A y j) x) U := fun i j =>
    ((hAj j).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hc : ∀ j, ContinuousOn (fun y => A y j) U := fun j => (hAj j).continuousOn
  have hF : ContinuousOn (fieldStrength Frame.flat A) U := by
    have hE : fieldStrength Frame.flat A = fun x => WithLp.toLp 2 (fun i => WithLp.toLp 2 fun j =>
        (Frame.flat.directionalDeriv i (fun y => A y j) x - Frame.flat.directionalDeriv j (fun y => A y i) x +
          InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) : InfinitesimalGaugeAlgebra r s)) := by
      funext x; simp only [fieldStrength, flat_structureCoeff, zero_smul, Finset.sum_const_zero, sub_zero]
    rw [hE]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => CotangentTensor (InfinitesimalGaugeAlgebra r s))).comp_continuousOn
    apply continuousOn_pi.2; intro i
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s)).comp_continuousOn
    apply continuousOn_pi.2; intro j
    exact ((hd i j).sub (hd j i)).add
      ((InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (hc i)).clm_apply (hc j))
  exact (continuous_topologicalChargeDensity f).comp_continuousOn hF

end TopologicalChargePullbackIntegral
end MonopoleEquations
