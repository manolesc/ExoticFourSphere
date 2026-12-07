import MonopoleEquations.BubbleTreeModels.FieldStrengthFDeriv
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A : Type} [PseudoMetricSpace A] {U : Set A} {r s : ℕ}

theorem boundedWithLinearDistBoundWhere_antiSelfDualEnergyDensity {E : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {O Q : Set RealFourSpace} (hO : IsOpen O)
    (hE : ContDiffOn ℝ ∞ E (univ ×ˢ O)) (hinv : ∀ p ∈ univ ×ˢ O, (E p).IsInvertible)
    (hQ : IsCompact Q) (hQO : Q ⊆ O) {τ : A → ℝ} (hτ : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q) (fun x _ => τ x))
    {Af : A → GaugePotential r s} (h0 : BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) Af)
    (h1 : BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) (fun x u => fderiv ℝ (Af x) u))
    (hd : ∀ x ∈ U, ∀ u ∈ Q, DifferentiableAt ℝ (Af x) u) :
    BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ Q) (fun x u => antiSelfDualEnergyDensity (fun v => E (τ x, v)) (Af x) u) := by
  obtain ⟨R, hR⟩ := hQ.isBounded.subset_closedBall 0
  have hu : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q) (fun _ u => u) :=
    boundedWithLinearDistBoundWhere_of_forall_norm_le R fun u x _ hu => mem_closedBall_zero_iff.1 (hR hu)
  have hEu : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q) (fun x u => E (τ x, u)) :=
    BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn hO (hE.of_le (by simp)) hQ hQO hτ hu fun u _ _ hu => hu
  have hc : ∀ i j k, BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q)
      (fun x u => Frame.structureCoeff (fun v => E (τ x, v)) i j k u) := fun i j k =>
    BoundedWithLinearDistBoundWhere.comp_prod_contDiffOn (Φ := fun p : ℝ × RealFourSpace => Frame.structureCoeff (fun u => E (p.1, u)) i j k p.2) hO
      ((contDiffOn_structureCoeff hO hE hinv i j k).of_le (by simp)) hQ hQO hτ hu fun u _ _ hu => hu
  have hf : BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q) (fun x u => fieldStrength (fun v => E (τ x, v)) (Af x) u) := by
    refine BoundedWithLinearDistBoundWhere.congr_of_forall_eq (BoundedWithLinearDistBoundWhere.toLp fun i => BoundedWithLinearDistBoundWhere.toLp fun j => ?_) fun u x hx hu => (fieldStrength_eq_fderiv _ (hd x hx u hu)).symm
    have t1 : ∀ i j, BoundedWithLinearDistBoundWhere U (fun _ (u : RealFourSpace) => u ∈ Q)
        (fun x u => piLpProj (InfinitesimalGaugeAlgebra r s) j (fderiv ℝ (Af x) u (E (τ x, u) (EuclideanSpace.single i 1)))) :=
      fun i j => BoundedWithLinearDistBoundWhere.continuousLinearMap_comp _ (BoundedWithLinearDistBoundWhere.apply h1 (BoundedWithLinearDistBoundWhere.apply hEu (boundedWithLinearDistBoundWhere_const _)))
    exact (((t1 i j).sub (t1 j i)).add (BoundedWithLinearDistBoundWhere.bilinear InfinitesimalGaugeAlgebra.bracket (h0.continuousLinearMap_comp _) (h0.continuousLinearMap_comp _))).sub
      (BoundedWithLinearDistBoundWhere.sum _ fun k _ => (hc i j k).smul (h0.continuousLinearMap_comp _))
  have := (hf.continuousLinearMap_comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s))).norm
  exact (this.mul this).congr_of_forall_eq fun u x _ _ => by simp [antiSelfDualEnergyDensity, antiSelfDualFieldStrength, sq]

end MonopoleEquations.WeightDistControl
