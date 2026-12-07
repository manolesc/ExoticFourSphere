import MonopoleEquations.BubbleTreeModels.AntiSelfDualEnergyDensityDistBound
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A] {U : Set A} {G : A → Θ → Prop}
  {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure DensityAtomDecomposition (Λ : A → ChartPotentialData r s V k) (U : Set A) (G : A → Θ → Prop) (y : A → Θ → RealFourSpace) (lam : Θ → ℝ) where
  AtomIndex : Type
  instFintypeAtomIndex : Fintype AtomIndex
  density : A → RealFourSpace → ℝ
  atomMass : AtomIndex → A → Θ → ℝ
  atomPoint : AtomIndex → A → Θ → RealFourSpace
  densitySupport : Set RealFourSpace
  scaleLowerBound : ℝ
  scaleLowerBound_pos : 0 < scaleLowerBound
  scaleLowerBound_le : ∀ θ, ∀ x ∈ U, G x θ → scaleLowerBound ≤ lam θ
  energyFunctional_eq_integral_add_sum : ∀ θ, ∀ x ∈ U, G x θ → ∀ φ, (Λ x).energyFunctional φ = (∫ u, φ u * density x u) + ∑ c, atomMass c x θ * φ (atomPoint c x θ)
  isCompact_region : IsCompact densitySupport
  continuous_density : ∀ x ∈ U, Continuous (density x)
  density_boundedWithLinearDistBound : BoundedWithLinearDistBoundWhere U (fun _ u => u ∈ densitySupport) density
  density_eq_zero_of_not_mem_of_norm_lt : ∀ θ, ∀ x ∈ U, G x θ → ∀ u ∉ densitySupport, ‖(lam θ)⁻¹ • ((Λ x).frame (y x θ)).inverse (u - y x θ)‖ < 2 → density x u = 0
  weight_boundedWithLinearDistBound : ∀ c, BoundedWithLinearDistBoundWhere U G (atomMass c)
  point_boundedWithLinearDistBound : ∀ c, BoundedWithLinearDistBoundWhere U (fun x θ => G x θ ∧ atomMass c x θ ≠ 0) (atomPoint c)
  frameInverse_boundedWithLinearDistBound : BoundedWithLinearDistBoundWhere U G (fun x θ => ((Λ x).frame (y x θ)).inverse)
  center_boundedWithLinearDistBound : BoundedWithLinearDistBoundWhere U G y

theorem DensityAtomDecomposition.boundedWithLinearDistBoundWhere_energyFunctional {Λ : A → ChartPotentialData r s V k} {y : A → Θ → RealFourSpace} {lam : Θ → ℝ} (R : DensityAtomDecomposition Λ U G y lam)
    {h : RealFourSpace → ℝ} {Kh : ℝ≥0} {Bh : ℝ} (hh : LipschitzWith Kh h) (hhb : ∀ w, ‖h w‖ ≤ Bh)
    (h2 : ∀ w, 2 ≤ ‖w‖ → h w = 0) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (Λ x).energyFunctional fun u => h ((Λ x).rescaledCoord (y x θ) (lam θ) u)) := by
  letI := R.instFintypeAtomIndex
  have := boundedWithLinearDistBoundWhere_integral_add_sum_rescaled (ι := R.AtomIndex) hh hhb R.scaleLowerBound_pos R.scaleLowerBound_le R.frameInverse_boundedWithLinearDistBound R.center_boundedWithLinearDistBound R.isCompact_region R.continuous_density R.density_boundedWithLinearDistBound (fun θ x hx q u hu => by
      by_cases hw : 2 ≤ ‖(lam θ)⁻¹ • ((Λ x).frame (y x θ)).inverse (u - y x θ)‖
      · rw [h2 _ hw, zero_mul]
      · simp [R.density_eq_zero_of_not_mem_of_norm_lt θ x hx q u hu (not_le.1 hw)]) R.weight_boundedWithLinearDistBound R.point_boundedWithLinearDistBound
  exact this.congr_of_forall_eq fun θ x hx q => by rw [R.energyFunctional_eq_integral_add_sum θ x hx q]; rfl

theorem DensityAtomDecomposition.boundedWithLinearDistBoundWhere_localMass {Λ : A → ChartPotentialData r s V k} {y : A → Θ → RealFourSpace} {lam : Θ → ℝ} (R : DensityAtomDecomposition Λ U G y lam) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (Λ x).localMass (y x θ) (lam θ)) := by
  obtain ⟨K, M₁, hK, hM₁, h2⟩ := exists_linearDistBound_unitBallBump_mul (ψ := fun _ => 1) contDiff_const
  simp only [mul_one] at hK hM₁ h2
  exact R.boundedWithLinearDistBoundWhere_energyFunctional hK hM₁ h2

theorem DensityAtomDecomposition.boundedWithLinearDistBoundWhere_energySpread {Λ : A → ChartPotentialData r s V k} {y : A → Θ → RealFourSpace} {lam : Θ → ℝ} (R : DensityAtomDecomposition Λ U G y lam) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (Λ x).energySpread (y x θ) (lam θ)) := by
  obtain ⟨K, M₁, hK, hM₁, h2⟩ := exists_linearDistBound_unitBallBump_mul (ψ := fun w => ‖w‖ ^ 2) (contDiff_norm_sq ℝ)
  have a := R.boundedWithLinearDistBoundWhere_energyFunctional hK hM₁ h2
  have b : ∀ m : Fin 4, BoundedWithLinearDistBoundWhere U G (fun x θ => (Λ x).energyFunctional fun u =>
      unitBallBump ((Λ x).rescaledCoord (y x θ) (lam θ) u) * (Λ x).rescaledCoord (y x θ) (lam θ) u m) := fun m => by
    obtain ⟨K, M₁, hK, hM₁, h2⟩ := exists_linearDistBound_unitBallBump_mul (ψ := fun w : RealFourSpace => w m)
      ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).contDiff)
    exact R.boundedWithLinearDistBoundWhere_energyFunctional hK hM₁ h2
  exact (R.boundedWithLinearDistBoundWhere_localMass.mul a).sub (BoundedWithLinearDistBoundWhere.sum Finset.univ fun m _ => (b m).mul (b m)) |>.congr_of_forall_eq fun θ x hx q => by
    simp only [ChartPotentialData.energySpread, sq]

end MonopoleEquations.WeightDistControl
