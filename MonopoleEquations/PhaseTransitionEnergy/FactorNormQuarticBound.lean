import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace FactorNormQuarticBound

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

theorem isContinuous_sub {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x - g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).sub (hg.2 a)⟩

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

theorem isContinuous_pow {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (n : ℕ) : 𝒜.IsContinuous (fun a x => f a x ^ n) :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx], fun a => (hf.2 a).pow n⟩
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem factorNormSq_nonneg (φ : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq φ w := by
  unfold factorNormSq factorInner
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_refl _

theorem scaledMomentMap_apply (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (v : V) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s) :
    P.scaledMomentMap t v v a α = t α.factor * P.momentMap v a α := by
  simp [QuaternionicRepresentation.scaledMomentMap, InfinitesimalGaugeAlgebra.couplingScale, QuaternionicRepresentation.momentMap]

theorem two_mul_factorNormSq_le_weightedMomentMapNormSq (P : QuaternionicRepresentation r s V) (φ₀ : GaugeFactor r s) (t : GaugeFactor r s → ℝ) (ht : ∀ φ, 0 ≤ t φ)
    (h0 : t φ₀ = 1 / 2) (v : V) : 2 * factorNormSq φ₀ (P.scaledMomentMap t v v) ≤ P.weightedMomentMapNormSq t v := by
  unfold factorNormSq factorInner QuaternionicRepresentation.weightedMomentMapNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [scaledMomentMap_apply]
  split_ifs with h
  · rw [h, h0]; nlinarith
  · simpa using mul_nonneg (ht α.factor) (sq_nonneg (P.momentMap v a α))

def quarticBoundConstant (P : QuaternionicRepresentation r s V) : ℝ := ∑ a : Fin 3, ∑ _α : GaugeAlgebraBasisIndex r s, ‖P.polarizedMomentMap a‖ ^ 2 / 2

theorem quarticBoundConstant_nonneg (P : QuaternionicRepresentation r s V) : 0 ≤ quarticBoundConstant P := by
  unfold quarticBoundConstant; positivity

theorem two_mul_factorNormSq_le_quarticBoundConstant_mul (P : QuaternionicRepresentation r s V) (φ₀ : GaugeFactor r s) (t : GaugeFactor r s → ℝ)
    (h0 : t φ₀ = 1 / 2) {S : ℝ} (v : V) (hv : ‖v‖ ≤ S) :
    2 * factorNormSq φ₀ (P.scaledMomentMap t v v) ≤ quarticBoundConstant P * S ^ 4 := by
  unfold factorNormSq factorInner quarticBoundConstant
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [scaledMomentMap_apply]
  have hm : |P.momentMap v a α| ≤ ‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2 := by
    calc |P.momentMap v a α| = ‖(P.momentMap v a) α‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖P.momentMap v a‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖P.polarizedMomentMap a‖ * ‖v‖ * ‖v‖ := (P.polarizedMomentMap a).le_opNorm₂ v v
      _ = _ := by ring
  have h4 : ‖v‖ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hv 4
  have hm2 : P.momentMap v a α ^ 2 ≤ ‖P.polarizedMomentMap a‖ ^ 2 * S ^ 4 := by
    have h1 : P.momentMap v a α ^ 2 ≤ (‖P.polarizedMomentMap a‖ * ‖v‖ ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    calc _ ≤ _ := h1
      _ = ‖P.polarizedMomentMap a‖ ^ 2 * ‖v‖ ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have hS : 0 ≤ ‖P.polarizedMomentMap a‖ ^ 2 * S ^ 4 := by positivity
  split_ifs with h
  · rw [h, h0]; nlinarith
  · linarith
end

end FactorNormQuarticBound

section
open FactorNormQuarticBound

theorem topologicalChargeLeMomentMapIntegral_holds [Fact IntegratedEnergyIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] :
    TopologicalChargeLeMomentMapIntegral := by
  intro r s V _ _ _ P φ₀ S hP
  refine ⟨quarticBoundConstant P * S ^ 4 + 1, by have := quarticBoundConstant_nonneg P; positivity, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B M ζ f β t u hζ hζ01 hβ ht h0 hsol hS
  have hA0 : AtlasPropertiesHold := (‹Fact AtlasPropertiesHold›).out
  have hA := hA0 𝒜
  have hM0 : IntegralPropertiesHold := (‹Fact IntegralPropertiesHold›).out
  have hM := hM0 M.frameGeometry
  have hMA0 : HasSmoothOperations := (‹Fact HasSmoothOperations›).out
  have hMA := hMA0 M t hP
  have hE0 : IntegratedEnergyIdentities := (‹Fact IntegratedEnergyIdentities›).out
  have hE := hE0 M t hP
  have hpot : M.IsConnection u.potential := hsol.1.isConnection
  have hlev := hE.2.1 u.potential hpot φ₀
  have cP : 𝒜.IsContinuous fun a x => factorNormSq φ₀ (selfDualFieldStrength (M.frame a) (u.potential a) x) := hMA.isContinuous_factorNormSq_of_selfDual (hMA.isSmoothSection_selfDualFieldStrength hpot) φ₀
  have cMu : 𝒜.IsContinuous fun a x => P.weightedMomentMapNormSq t (u.matterField a x) := hMA.smooth_weightedMomentMapNormSq hsol.1.isSmoothSection
  have cζ : 𝒜.IsContinuous (𝒜.localize ζ) := hA.continuous_localize hζ
  have hMnn : 0 ≤ M.frameGeometry.integral fun a x => factorNormSq φ₀ (antiSelfDualFieldStrength (M.frame a) (u.potential a) x) :=
    hM.integral_nonneg fun a x _ => factorNormSq_nonneg _ _
  set K := quarticBoundConstant P * S ^ 4 with hK
  have hK0 : 0 ≤ K := mul_nonneg (quarticBoundConstant_nonneg P) (by positivity)
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 2 * factorNormSq φ₀ (selfDualFieldStrength (M.frame a) (u.potential a) x) ≤
      𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x) + K * (1 - 𝒜.localize ζ a x ^ 2) := by
    intro a x hx
    rw [(hsol.2 a).fieldStrength_eq x hx]
    have h1 := two_mul_factorNormSq_le_weightedMomentMapNormSq P φ₀ t ht h0 (u.matterField a x)
    have h2 := two_mul_factorNormSq_le_quarticBoundConstant_mul P φ₀ t h0 (u.matterField a x) (hS a x hx)
    have hz := hζ01 ((𝒜.chart a).symm x)
    have hz0 : 0 ≤ 𝒜.localize ζ a x ^ 2 := sq_nonneg _
    have hz1 : 𝒜.localize ζ a x ^ 2 ≤ 1 := by
      show ζ ((𝒜.chart a).symm x) ^ 2 ≤ 1
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hz0, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hz1)]
  have cA : 𝒜.IsContinuous fun a x => 𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x) := isContinuous_mul (isContinuous_pow cζ 2) cMu
  have cB : 𝒜.IsContinuous fun a x => K * (1 - 𝒜.localize ζ a x ^ 2) :=
    isContinuous_mul (isContinuous_const K) (isContinuous_sub (isContinuous_const 1) (isContinuous_pow cζ 2))
  have hmono := hM.integral_mono (isContinuous_mul (isContinuous_const 2) cP) (isContinuous_add cA cB) hpt
  have eadd := hM.integral_add cA cB
  have e1 : M.frameGeometry.integral (fun a x => K * (1 - 𝒜.localize ζ a x ^ 2)) =
      K * M.frameGeometry.integral (fun a x => 1 - 𝒜.localize ζ a x ^ 2) := hM.integral_const_mul K _
  have e2 : M.frameGeometry.integral (fun a x => 2 * factorNormSq φ₀ (selfDualFieldStrength (M.frame a) (u.potential a) x)) =
      2 * M.frameGeometry.integral (fun a x => factorNormSq φ₀ (selfDualFieldStrength (M.frame a) (u.potential a) x)) := hM.integral_const_mul 2 _
  have cont1 : Continuous fun p => 1 - ζ p ^ 2 := by fun_prop
  have e3 : M.frameGeometry.integral (fun a x => 1 - 𝒜.localize ζ a x ^ 2) = ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure := by
    show ∫ p, 𝒜.globalize (𝒜.localize fun p => 1 - ζ p ^ 2) p ∂M.frameGeometry.frameVolumeMeasure = _
    rw [hA.globalize_localize]
  have hint : Integrable (fun p => 1 - ζ p ^ 2) M.frameGeometry.frameVolumeMeasure := by
    have := hM.integrable_globalize (hA.continuous_localize cont1)
    rwa [hA.globalize_localize] at this
  have hmeas : MeasurableSet {p | ζ p ≠ 1} := (isOpen_ne_fun hζ continuous_const).measurableSet
  have e4 : ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure ≤ β := by
    have := hM.isFiniteMeasure_volume
    calc ∫ p, (1 - ζ p ^ 2) ∂M.frameGeometry.frameVolumeMeasure ≤ ∫ p, {p | ζ p ≠ 1}.indicator 1 p ∂M.frameGeometry.frameVolumeMeasure := by
          refine integral_mono hint ((integrable_const (1 : ℝ)).indicator hmeas) ?_
          intro p
          by_cases h : ζ p = 1
          · have hn : p ∉ {p | ζ p ≠ 1} := by simp [h]
            rw [Set.indicator_of_notMem hn]; simp [h]
          · have hm : p ∈ {p | ζ p ≠ 1} := h
            rw [Set.indicator_of_mem hm]
            show 1 - ζ p ^ 2 ≤ (1 : X → ℝ) p
            simp only [Pi.one_apply]; nlinarith [sq_nonneg (ζ p)]
      _ = (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal := by rw [integral_indicator_one hmeas, measureReal_def]
      _ ≤ β := hβ
  have hβ0 : 0 ≤ β := le_trans ENNReal.toReal_nonneg hβ
  have e5 : K * M.frameGeometry.integral (fun a x => 1 - 𝒜.localize ζ a x ^ 2) ≤ K * β := by
    rw [e3]; exact mul_le_mul_of_nonneg_left e4 hK0
  have e6 : 16 * Real.pi ^ 2 * M.topologicalCharge φ₀ u.potential = 2 * (8 * Real.pi ^ 2 * M.topologicalCharge φ₀ u.potential) := by ring
  rw [e6, hlev]
  nlinarith

instance instFactTopologicalChargeLeMomentMapIntegral
    [Fact IntegratedEnergyIdentities] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact AtlasPropertiesHold] : Fact TopologicalChargeLeMomentMapIntegral :=
  ⟨topologicalChargeLeMomentMapIntegral_holds⟩
end

end MonopoleEquations
