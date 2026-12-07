import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.BubblingCompactness.FieldStrengthIntegralBounds
import MonopoleEquations.BubblingCompactness.ParametrizedDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ParametrizedEnergyBounds
open FieldStrengthEnergyBounds

theorem sum_norm_fieldStrength_sq_eq_factorNormSq {r s : ℕ} (e : Frame) (A : GaugePotential r s) (y : RealFourSpace) :
    ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2 = ∑ f, factorNormSq f (selfDualFieldStrength e A y) + ∑ f, factorNormSq f (antiSelfDualFieldStrength e A y) := by
  rw [sum_factorNormSq_eq_norm_sq, sum_factorNormSq_eq_norm_sq]
  exact sum_norm_sq_eq_selfDual_add_antiSelfDual _ (fun i j => fieldStrength_antisymm e A y i j)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem integral_eq_of_frame_eq (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure
  rw [h]

theorem integral_equivalentOffFinite_metric {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (B' : B.EquivalentOffFinite) (t : ℝ) (f : 𝒜.LocalFamily ℝ) :
    (B'.metric M t).frameGeometry.integral f = (M t).frameGeometry.integral f :=
  integral_eq_of_frame_eq _ _ ((rfl : (B'.metric M t).frameGeometry.frame = (M t).frame).trans (rfl : (M t).frameGeometry.frame = (M t).frame).symm) f

theorem integral_factorNormSq_le [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities] (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) {κ Cv : ℝ} (L : GaugeFactor r s → ℝ)
    (hbd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength (M.frame a) (A a) x‖ ≤ κ) (hvol : M.frameGeometry.integral (fun _ _ => 1) ≤ Cv)
    (hlev : ∀ f, L f ≤ M.topologicalCharge f A) :
    M.frameGeometry.integral (fun a x => ∑ f, factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x) + ∑ f, factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) ≤
      2 * (κ ^ 2 * Cv) - 8 * Real.pi ^ 2 * ∑ f, L f := by
  have hMA : M.HasSmoothGaugeOperations (fun _ => 1) := (@Fact.out HasSmoothOperations _ : HasSmoothOperations) M (fun _ => 1) hP
  have hM : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _ : IntegralPropertiesHold) M.frameGeometry
  have hEI := ((@Fact.out IntegratedEnergyIdentities _ : IntegratedEnergyIdentities) M (fun _ => 1) hP).2.1 A hA
  have hp : ∀ f ∈ (Finset.univ : Finset (GaugeFactor r s)),
      𝒜.IsContinuous (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) := fun f _ => hMA.isContinuous_factorNormSq_of_selfDual (hMA.isSmoothSection_selfDualFieldStrength hA) f
  have hm : ∀ f ∈ (Finset.univ : Finset (GaugeFactor r s)),
      𝒜.IsContinuous (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) := fun f _ => hMA.isContinuous_factorNormSq_of_antiSelfDual (hMA.isSmoothSection_antiSelfDualFieldStrength hA) f
  rw [hM.integral_add (isContinuous_sum _ hp) (isContinuous_sum _ hm), hM.integral_finset_sum _ hp, hM.integral_finset_sum _ hm]
  have hPb : M.frameGeometry.integral (fun a x => ∑ f, factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) ≤ κ ^ 2 * Cv := by
    have h1 : M.frameGeometry.integral (fun a x => ∑ f, factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) ≤
        M.frameGeometry.integral (fun a x => κ ^ 2 * (fun _ _ => (1 : ℝ)) a x) := by
      refine hM.integral_mono (isContinuous_sum _ hp) (isContinuous_const_mul _ (isContinuous_const 1)) fun a x hx => ?_
      rw [sum_factorNormSq_eq_norm_sq, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd a x hx) 2
    rw [hM.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hvol (sq_nonneg κ))
  rw [hM.integral_finset_sum _ hp] at hPb
  have hMf : ∀ f, M.frameGeometry.integral (fun a x => factorNormSq f (antiSelfDualFieldStrength (M.frame a) (A a) x)) ≤
      M.frameGeometry.integral (fun a x => factorNormSq f (selfDualFieldStrength (M.frame a) (A a) x)) - 8 * Real.pi ^ 2 * L f := by
    intro f
    have h := hEI f
    have h2 : 8 * Real.pi ^ 2 * L f ≤ 8 * Real.pi ^ 2 * M.topologicalCharge f A :=
      mul_le_mul_of_nonneg_left (hlev f) (by positivity)
    linarith
  have hs := Finset.sum_le_sum fun f (_ : f ∈ (Finset.univ : Finset (GaugeFactor r s))) => hMf f
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  linarith

end

end ParametrizedEnergyBounds

open ParametrizedEnergyBounds FieldStrengthEnergyBounds in
theorem thickeningEnergyBounded [Fact CurvatureVolumeBounded] [Fact IntegratedEnergyIdentities] [Fact TopologicalChargeIndepMetric] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold]
    [Fact AtlasPropertiesHold] : LocalEnergyBoundsAlongPath := by
  unfold LocalEnergyBoundsAlongPath ForallDeformationPath
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B 𝒟 hP κ a x hx
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hUo : IsOpen (𝒜.chartTarget a) := hA.isOpen_chartTarget a
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo x hx
  have hR0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hcl : closedBall x (min (ε / 2) 1) ⊆ 𝒜.chartTarget a :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hεU
  have hball : ball x (min (ε / 2) 1) ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hcl
  have hKc : IsCompact (closedBall x (min (ε / 2) 1)) := isCompact_closedBall x _
  set F : ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun z => (𝒟.metric z.1).frame a z.2 with hF
  have hFs : ContDiffOn ℝ ∞ F (univ ×ˢ 𝒜.chartTarget a) := 𝒟.isSmoothFamily_metric a
  have hFi : ∀ t, ∀ y ∈ 𝒜.chartTarget a, (F (t, y)).IsInvertible := fun t y hy => ((𝒟.metric t).frame_isSmoothOn a).isInvertible y hy
  choose Be hBe0 hBe using fun j => exists_norm_iteratedFDeriv_snd_le hUo hFs hKc hcl j
  choose Bη hBη0 hBη using fun j => exists_norm_iteratedFDeriv_snd_le hUo (𝒟.contDiffOn_perturbation a) hKc hcl j
  obtain ⟨Cco, hCco0, hCco⟩ := exists_norm_inverse_le hUo hFs hFi hKc hcl
  obtain ⟨cv, hcv0, hcv⟩ := exists_le_inv_abs_det hUo hFs hFi hKc hcl
  obtain ⟨Cc, hCc0, hCc⟩ := exists_abs_le_of_continuous 𝒟.contDiff_coupling.continuous
  obtain ⟨Cv, -, hCv⟩ := (@Fact.out CurvatureVolumeBounded _ : CurvatureVolumeBounded) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric
  have hCW := (@Fact.out TopologicalChargeIndepMetric _ : TopologicalChargeIndepMetric) (B := B) hP
  set L : GaugeFactor r s → ℝ := fun f => (𝒟.metric 0).topologicalCharge f (𝒟.referencePotential 0) with hL
  have hLt : ∀ t f, (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) = L f := fun t f =>
    (hCW.1 (𝒟.metric 0) (𝒟.metric t) (𝒟.referencePotential 0) (𝒟.isConnection_referencePotential 0)).2 (fun a x hx => hCW.2 𝒟.metric 𝒟.isSmoothFamily_metric 0 t a x hx)
      (𝒟.referencePotential t) (𝒟.isConnection_referencePotential t) f
  have hsum0 : ∀ k, 0 ≤ ∑ j ∈ Finset.range (k + 1), (Be j + Bη j) := fun k =>
    Finset.sum_nonneg fun j _ => add_nonneg (hBe0 j) (hBη0 j)
  have hsum : ∀ k, ∀ j ≤ k, Be j + Bη j ≤ ∑ j ∈ Finset.range (k + 1), (Be j + Bη j) := fun k j hj =>
    Finset.single_le_sum (f := fun j => Be j + Bη j) (fun j _ => add_nonneg (hBe0 j) (hBη0 j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  refine ⟨min (ε / 2) 1, hR0, min_le_right _ _, hcl,
    fun k => Cco + Cc + ∑ j ∈ Finset.range (k + 1), (Be j + Bη j),
    (2 * (κ ^ 2 * Cv) - 8 * Real.pi ^ 2 * ∑ f, L f) / cv, ?_⟩
  intro t ht
  refine ⟨fun k => ⟨fun y hy => ⟨?_, fun j hj => ?_⟩, fun j hj y hy => ?_⟩, fun f => ?_, ?_⟩
  · have h1 : ‖(F (t, y)).inverse‖ ≤ Cco := hCco t ht y (ball_subset_closedBall hy)
    have h2 := hsum0 k
    exact h1.trans (by linarith)
  · have h1 : ‖iteratedFDeriv ℝ j (fun y => F (t, y)) y‖ ≤ Be j := hBe j t ht y (ball_subset_closedBall hy)
    have h2 := hsum k j hj
    have h3 := hBη0 j
    exact h1.trans (by linarith)
  · have h1 : ‖iteratedFDeriv ℝ j (fun y => (fun z : ℝ × RealFourSpace => 𝒟.perturbation z.1 a z.2) (t, y)) y‖ ≤ Bη j :=
      hBη j t ht y (ball_subset_closedBall hy)
    have h2 := hsum k j hj
    have h3 := hBe0 j
    exact h1.trans (by linarith)
  · have h2 := hsum0 0
    exact (hCc t ht f).trans (by linarith)
  · intro B' A hpot hbd hlev
    have hMA : (B'.metric 𝒟.metric t).HasSmoothGaugeOperations (fun _ => 1) := (@Fact.out HasSmoothOperations _ : HasSmoothOperations) (B'.metric 𝒟.metric t) (fun _ => 1) hP
    have hg : 𝒜.IsContinuous (fun a x => ∑ f, factorNormSq f (selfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) x) +
        ∑ f, factorNormSq f (antiSelfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) x)) :=
      isContinuous_add (isContinuous_sum _ fun f _ => hMA.isContinuous_factorNormSq_of_selfDual (hMA.isSmoothSection_selfDualFieldStrength hpot) f)
        (isContinuous_sum _ fun f _ => hMA.isContinuous_factorNormSq_of_antiSelfDual (hMA.isSmoothSection_antiSelfDualFieldStrength hpot) f)
    have hg0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ ∑ f, factorNormSq f (selfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) x) +
        ∑ f, factorNormSq f (antiSelfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) x) := fun a x _ =>
      add_nonneg (Finset.sum_nonneg fun f _ => factorNormSq_nonneg _ _)
        (Finset.sum_nonneg fun f _ => factorNormSq_nonneg _ _)
    have hfun : (fun y => ∑ i, ∑ j, ‖fieldStrength ((𝒟.metric t).frame a) (A a) y i j‖ ^ 2) =
        fun y => ∑ f, factorNormSq f (selfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) y) +
          ∑ f, factorNormSq f (antiSelfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) y) := funext fun y => sum_norm_fieldStrength_sq_eq_factorNormSq _ _ y
    have hint : IntegrableOn (fun y => ∑ f, factorNormSq f (selfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) y) +
        ∑ f, factorNormSq f (antiSelfDualFieldStrength ((B'.metric 𝒟.metric t).frame a) (A a) y)) (ball x (min (ε / 2) 1)) :=
      (((hg.2 a).mono hcl).integrableOn_compact hKc).mono_set ball_subset_closedBall
    have hvol : ∀ y ∈ ball x (min (ε / 2) 1), cv ≤ (((B'.metric 𝒟.metric t).frameGeometry).frame a).volumeDensity y :=
      fun y hy => hcv t ht y (ball_subset_closedBall hy)
    have hloc := setIntegral_ball_le_integral_div (B'.metric 𝒟.metric t).frameGeometry hg hg0 a hball hcv0 hvol hint
    have hglob := integral_factorNormSq_le hP (B'.metric 𝒟.metric t) hpot L (κ := κ) (Cv := Cv) hbd ((integral_equivalentOffFinite_metric 𝒟.metric B' t _).trans_le (hCv t ht).2.1)
      (fun f => (hLt t f) ▸ hlev f)
    rw [hfun]
    exact ⟨hint, hloc.trans (div_le_div_of_nonneg_right hglob hcv0.le)⟩

instance instFactThickenedEnergyIdentity
    [Fact CurvatureVolumeBounded] [Fact IntegratedEnergyIdentities] [Fact TopologicalChargeIndepMetric] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] :
    Fact LocalEnergyBoundsAlongPath := ⟨thickeningEnergyBounded⟩

end MonopoleEquations
