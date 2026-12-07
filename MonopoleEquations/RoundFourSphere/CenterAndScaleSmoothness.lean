import MonopoleEquations.RoundFourSphere.WeightedSquareIntegrability
import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedSquareIntegral

theorem exists_contDiff_weighted_inner_integral [Fact WeightedIntegralExtendsContinuously] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle T.toFiniteAtlas W)
    (σ : InnerProductScale κ.smoothSections) (hκ : κ.IsOrthogonalCocycle) (hσ : IsEquivalentToCoordinateNorm σ) (wt : RealFourSpace → ℝ) (hc : Continuous wt)
    (hi : Integrable wt) : ∃ Q : σ.CompletedLevel 7 → ℝ, ContDiff ℝ ∞ Q ∧
      ∀ f, Q (σ.toCompletedLevel 7 f) = ∫ y, wt y * ⟪f.1 T.originChartIndex y, f.1 T.originChartIndex y⟫ := by
  obtain ⟨b, -, hb, -⟩ := (Fact.out : WeightedIntegralExtendsContinuously) X T W κ σ 7 wt hκ hσ (by norm_num) hc hi
  exact ⟨fun x => b x x, b.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id),
    fun f => hb f f⟩

theorem inv_pow_four_mul_inner_smul_eq_norm_sq {r s : ℕ} (m : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) (y : RealFourSpace) :
    (roundConformalFactor y ^ 4)⁻¹ * ⟪roundConformalFactor y ^ 2 • m, roundConformalFactor y ^ 2 • m⟫ = ‖m‖ ^ 2 := by
  have h := roundConformalFactor_pos y
  rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos h 2)]
  field_simp

end WeightedSquareIntegral
open WeightedSquareIntegral

theorem centerAndScaleSmooth [Fact AntiSelfDualCurvatureMapSmooth] [Fact WeightedIntegralExtendsContinuously] [Fact EnergyDensityProperties] : CenterAndScaleSmooth := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  obtain ⟨hκ, σ, Fm, hσ, hFm, hf⟩ := (Fact.out : AntiSelfDualCurvatureMapSmooth) X T r s v hv Γ
  have hpc : Continuous fun y : RealFourSpace => (1 : ℝ) := continuous_const
  obtain ⟨Q0, hQ0, eQ0⟩ := exists_contDiff_weighted_inner_integral T _ σ hκ hσ _ (continuous_inv_pow_four_mul _ hpc)
    (integrable_inv_pow_four_mul_of_abs_le _ hpc fun y => by simp)
  have hjc : ∀ j : Fin 4, Continuous fun y : RealFourSpace => y j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j : RealFourSpace →L[ℝ] ℝ).continuous
  choose Qj hQj eQj using fun j : Fin 4 => exists_contDiff_weighted_inner_integral T _ σ hκ hσ _ (continuous_inv_pow_four_mul _ (hjc j))
    (integrable_inv_pow_four_mul_of_abs_le _ (hjc j) fun y => abs_apply_le_one_add_norm_sq y j)
  have h2c : Continuous fun y : RealFourSpace => ‖y‖ ^ 2 := continuous_norm.pow 2
  obtain ⟨Q2, hQ2, eQ2⟩ := exists_contDiff_weighted_inner_integral T _ σ hκ hσ _ (continuous_inv_pow_four_mul _ h2c)
    (integrable_inv_pow_four_mul_of_abs_le _ h2c fun y => by rw [abs_of_nonneg (by positivity)]; linarith)
  refine ⟨fun x => ((WithLp.toLp 2 (fun j => Qj j (Fm x)), Q2 (Fm x) - Q0 (Fm x)), Q0 (Fm x)), ?_, ?_⟩
  · have hE : ContDiff ℝ ∞ fun x => (WithLp.toLp 2 (fun j => Qj j (Fm x)) : RealFourSpace) :=
      (contDiff_piLp 2).2 fun j => by simpa [Function.comp_def] using (hQj j).comp hFm
    exact ((hE.prodMk ((hQ2.comp hFm).sub (hQ0.comp hFm))).prodMk (hQ0.comp hFm)).of_le (by simp)
  · intro u hu
    obtain ⟨f, hfe, hfy⟩ := hf u
    obtain ⟨-, -, -, -, -, -, -, hI1, -⟩ :=
      (Fact.out : EnergyDensityProperties) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) 0 (zeroRepresentation_isQuaternionicUnitary r s) (Γ.connectionOfSection u) hu
    have pw : ∀ y, (roundConformalFactor y ^ 4)⁻¹ * ⟪f.1 T.originChartIndex y, f.1 T.originChartIndex y⟫ = (Γ.connectionOfSection u).energyDensity y := fun y => by
      rw [hfy y, inv_pow_four_mul_inner_smul_eq_norm_sq]; rfl
    have e0 : Q0 (σ.toCompletedLevel 7 f) = (Γ.connectionOfSection u).energy := by
      rw [eQ0]; unfold TwoChartConnection.energy; congr 1; funext y; rw [← pw y]; ring
    have ej : ∀ j, Qj j (σ.toCompletedLevel 7 f) = ∫ y, (Γ.connectionOfSection u).energyDensity y * y j := fun j => by
      rw [eQj]; congr 1; funext y; rw [← pw y]; ring
    have e2 : Q2 (σ.toCompletedLevel 7 f) = ∫ y, (Γ.connectionOfSection u).energyDensity y * ‖y‖ ^ 2 := by
      rw [eQ2]; congr 1; funext y; rw [← pw y]; ring
    have ec : ∀ j, (∫ y, (Γ.connectionOfSection u).energyDensity y • y) j = ∫ y, (Γ.connectionOfSection u).energyDensity y * y j := fun j => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) j : RealFourSpace →L[ℝ] ℝ).integral_comp_comm hI1
      simpa using this.symm
    simp only [hfe, e0, e2, TwoChartConnection.centreAndScale]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    ext j
    simp [ej, ec]

instance instFactCenterAndScaleSmooth [Fact AntiSelfDualCurvatureMapSmooth] [Fact WeightedIntegralExtendsContinuously] [Fact EnergyDensityProperties] :
    Fact CenterAndScaleSmooth := ⟨centerAndScaleSmooth⟩

end MonopoleEquations
