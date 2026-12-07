import MonopoleEquations.LinearizationLimits.MetricPathCurvatureSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace MetricPathCurvatureBounds

theorem exists_norm_le_on_Icc_of_isCompact {W : Type} [NormedAddCommGroup W] {U K : Set RealFourSpace} {g : ℝ × RealFourSpace → W}
    (hg : ContinuousOn g (univ ×ˢ U)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ K, ‖g (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hg.mono (prod_mono (subset_univ _) hKU))
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

theorem exists_forall_of_forall_exists_of_mono {n : ℕ} (Q : Fin n → ℝ → Prop) (hmono : ∀ b C C', C ≤ C' → Q b C → Q b C')
    (h : ∀ b, ∃ C, Q b C) : ∃ C, ∀ b, Q b C := by
  choose C hC using h
  refine ⟨∑ b, |C b|, fun b => hmono b _ _ ?_ (hC b)⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ b))

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜}

theorem volumeDensity_pos (e : Frame) {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) : 0 < e.volumeDensity x :=
  inv_pos.mpr (abs_pos.mpr (det_ne_zero_of_isInvertible (he.isInvertible x hx)))

def volumeDensityRatio (M : ℝ → CompatibleMetric B) (t t' : ℝ) : 𝒜.LocalFamily ℝ := fun a x => ((M t).frame a).volumeDensity x / ((M t').frame a).volumeDensity x

theorem volumeDensityRatio_isCompatible [Fact LocalIsometryNaturality] (M : ℝ → CompatibleMetric B) (t t' : ℝ) : 𝒜.IsCompatible (volumeDensityRatio M t t') := by
  intro a b x hx
  have hxa : x ∈ 𝒜.chartTarget a := hx.1
  have ht := (Fact.out : LocalIsometryNaturality).volumeDensity_eq ((M t).isTransition a b).isLocalIsometry x hx
  have h0 := (Fact.out : LocalIsometryNaturality).volumeDensity_eq ((M t').isTransition a b).isLocalIsometry x hx
  have hp := volumeDensity_pos _ ((M t').frame_isSmoothOn a) hxa
  simp only [volumeDensityRatio]
  rw [ht, h0]
  have hd : |(fderiv ℝ (𝒜.transition a b) x).det| ≠ 0 := by
    intro hz; rw [h0, hz, zero_mul] at hp; exact lt_irrefl _ hp
  exact mul_div_mul_left _ _ hd

theorem volumeDensityRatio_isContinuous [Fact LocalIsometryNaturality] {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (t t' : ℝ) :
    𝒜.IsContinuous (volumeDensityRatio M t t') := by
  refine ⟨volumeDensityRatio_isCompatible M t t', fun a => ?_⟩
  have hinv : ∀ t, ∀ x ∈ 𝒜.chartTarget a, ((M t).frame a x).IsInvertible := fun t x hx => ((M t).frame_isSmoothOn a).isInvertible x hx
  have h := continuousOn_prod_volumeDensity (e := fun t => (M t).frame a) (hM a) hinv
  have h1 : ContinuousOn (fun x => ((M t).frame a).volumeDensity x) (𝒜.chartTarget a) :=
    h.comp (Continuous.continuousOn (f := fun x : RealFourSpace => (t, x)) (by fun_prop)) (fun x hx => ⟨mem_univ _, hx⟩)
  have h2 : ContinuousOn (fun x => ((M t').frame a).volumeDensity x) (𝒜.chartTarget a) :=
    h.comp (Continuous.continuousOn (f := fun x : RealFourSpace => (t', x)) (by fun_prop)) (fun x hx => ⟨mem_univ _, hx⟩)
  exact h1.div h2 fun x hx => (volumeDensity_pos _ ((M t').frame_isSmoothOn a) hx).ne'

theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x * g a x) :=
  ⟨fun a b x hx => by simp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem integral_volumeDensityRatio_mul [Fact LocalIsometryNaturality] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [MeasurableSpace X] [BorelSpace X]
    {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) (t t' : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) :
    (M t').frameGeometry.integral (fun a x => volumeDensityRatio M t t' a x * f a x) = (M t).frameGeometry.integral f := by
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  have hMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  obtain ⟨χ, hχ⟩ := (hA 𝒜).exists_isPartitionOfUnity
  rw [(hMe (M t').frameGeometry).integral_eq_sum_partitionOfUnity hχ (isContinuous_mul (volumeDensityRatio_isContinuous hM t t') hf), (hMe (M t).frameGeometry).integral_eq_sum_partitionOfUnity hχ hf]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine setIntegral_congr_fun ((M t').frame_isSmoothOn a).isOpen.measurableSet fun x hx => ?_
  have hp := volumeDensity_pos _ ((M t').frame_isSmoothOn a) hx
  show χ a _ * (volumeDensityRatio M t t' a x * f a x) * ((M t').frame a).volumeDensity x = χ a _ * f a x * ((M t).frame a).volumeDensity x
  simp only [volumeDensityRatio]
  field_simp

theorem exists_isCompact_transition_mem [Fact AtlasPropertiesHold] : ∃ K : Fin 𝒜.numCharts → Set RealFourSpace, (∀ a, IsCompact (K a) ∧ K a ⊆ 𝒜.chartTarget a) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ b, x ∈ 𝒜.overlap a b ∧ 𝒜.transition a b x ∈ K b := by
  have hA : AtlasPropertiesHold := @Fact.out AtlasPropertiesHold _
  obtain ⟨K, hK, hcov⟩ := (hA 𝒜).exists_compact_shrinking
  refine ⟨K, hK, fun a x hx => ?_⟩
  obtain ⟨b, hb, hbK⟩ := hcov ((𝒜.chart a).symm x)
  exact ⟨b, ⟨hx, hb⟩, interior_subset hbK⟩

end MetricPathCurvatureBounds

namespace MetricPathCurvatureBounds
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_norm_curvatureAsTensor_le [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) :
    ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖((M t).frame a).curvatureAsTensor x‖ ≤ C := by
  obtain ⟨K, hK, hcore⟩ := exists_isCompact_transition_mem (𝒜 := 𝒜)
  obtain ⟨C, hC⟩ := exists_forall_of_forall_exists_of_mono (fun b C => ∀ t ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K b, ‖((M t).frame b).curvatureAsTensor y‖ ≤ C)
    (fun b C C' hle h t ht y hy => (h t ht y hy).trans hle)
    (fun b => exists_norm_le_on_Icc_of_isCompact (g := fun z : ℝ × RealFourSpace => ((M z.1).frame b).curvatureAsTensor z.2)
      (contDiffOn_prod_curvatureAsTensor (e := fun t => (M t).frame b) ((M 0).frame_isSmoothOn b).isOpen (hM b)
        (fun t x hx => ((M t).frame_isSmoothOn b).isInvertible x hx)).continuousOn (hK b).1 (hK b).2)
  refine ⟨C, fun t ht a x hx => ?_⟩
  obtain ⟨b, hxo, hψ⟩ := hcore a x hx
  have iso := ((M t).isTransition a b).isLocalIsometry
  have hO := iso.norm_frameChange_apply x hxo
  have hI : LocalIsometryNaturality := Fact.out
  have hC' : NaturalUnderLocalIsometry := Fact.out
  have h1 := hI.norm_cotangentTensorMap (W := ℝ) (W' := ℝ) (κ := (1 : ℝ →L[ℝ] ℝ)) hO (fun v => by simp)
  have h2 := hI.norm_cotangentTensorMap hO h1.1
  have h3 := hI.norm_cotangentTensorMap hO h2.1
  have h4 := hI.norm_cotangentTensorMap hO h3.1
  rw [(hC'.curvatureAsTensor_eq_and_scalarCurvature_eq iso x hxo).1, h4.1]
  exact hC b t ht _ hψ

theorem exists_volumeDensityRatio_le [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) :
    ∃ R, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ a, ∀ x ∈ 𝒜.chartTarget a, volumeDensityRatio M t t' a x ≤ R := by
  obtain ⟨K, hK, hcore⟩ := exists_isCompact_transition_mem (𝒜 := 𝒜)
  have hb : ∀ b, ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K b, volumeDensityRatio M t t' b y ≤ C := by
    intro b
    have hinv : ∀ t, ∀ x ∈ 𝒜.chartTarget b, ((M t).frame b x).IsInvertible := fun t x hx => ((M t).frame_isSmoothOn b).isInvertible x hx
    obtain ⟨Cv, hV⟩ := exists_norm_le_on_Icc_of_isCompact (continuousOn_prod_volumeDensity (e := fun t => (M t).frame b) (hM b) hinv) (hK b).1 (hK b).2
    obtain ⟨D, hD⟩ := exists_norm_le_on_Icc_of_isCompact (continuousOn_prod_abs_det (e := fun t => (M t).frame b) (hM b)) (hK b).1 (hK b).2
    refine ⟨Cv * D, fun t ht t' ht' y hy => ?_⟩
    have hyU := (hK b).2 hy
    have e1 : volumeDensityRatio M t t' b y = ((M t).frame b).volumeDensity y * |((M t').frame b y).det| := by
      simp only [volumeDensityRatio, Frame.volumeDensity, div_inv_eq_mul]
    have hv : ‖((M t).frame b).volumeDensity y‖ ≤ Cv := hV t ht y hy
    have hd : ‖|((M t').frame b y).det|‖ ≤ D := hD t' ht' y hy
    rw [Real.norm_eq_abs, abs_abs] at hd
    have hvp := (volumeDensity_pos _ ((M t).frame_isSmoothOn b) hyU).le
    rw [Real.norm_eq_abs, abs_of_nonneg hvp] at hv
    rw [e1]
    exact mul_le_mul hv hd (abs_nonneg _) (hvp.trans hv)
  obtain ⟨C, hC⟩ := exists_forall_of_forall_exists_of_mono
    (fun b C => ∀ t ∈ Icc (-1 : ℝ) 2, ∀ t' ∈ Icc (-1 : ℝ) 2, ∀ y ∈ K b, volumeDensityRatio M t t' b y ≤ C)
    (fun b C C' hle h t ht t' ht' y hy => (h t ht t' ht' y hy).trans hle) hb
  refine ⟨C, fun t ht t' ht' a x hx => ?_⟩
  obtain ⟨b, hxo, hψ⟩ := hcore a x hx
  rw [volumeDensityRatio_isCompatible M t t' a b x hxo]
  exact hC b t ht t' ht' _ hψ

theorem abs_curvatureTensor_le_of_norm_le {e : Frame} {x : RealFourSpace} {C : ℝ} (h : ‖e.curvatureAsTensor x‖ ≤ C) (i j k l : Fin 4) :
    |e.curvatureTensor x i j k l| ≤ C := by
  calc |e.curvatureTensor x i j k l| = ‖e.curvatureAsTensor x i j k l‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖e.curvatureAsTensor x i j k‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x i j‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x i‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖e.curvatureAsTensor x‖ := PiLp.norm_apply_le _ _
    _ ≤ C := h

theorem abs_contractedCurvature_le_of_norm_le {e : Frame} {x : RealFourSpace} {C : ℝ} (h : ‖e.curvatureAsTensor x‖ ≤ C) (j k : Fin 4) :
    |e.contractedCurvature x j k| ≤ 4 * C := by
  unfold Frame.contractedCurvature
  calc |∑ i, e.curvatureTensor x i j k i| ≤ ∑ i, |e.curvatureTensor x i j k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, C := Finset.sum_le_sum fun i _ => abs_curvatureTensor_le_of_norm_le h _ _ _ _
    _ = 4 * C := by simp

theorem abs_scalarCurvature_le_of_norm_le {e : Frame} {x : RealFourSpace} {C : ℝ} (h : ‖e.curvatureAsTensor x‖ ≤ C) : |e.scalarCurvature x| ≤ 16 * C := by
  unfold Frame.scalarCurvature
  calc |∑ j, e.contractedCurvature x j j| ≤ ∑ j, |e.contractedCurvature x j j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 4, 4 * C := Finset.sum_le_sum fun j _ => abs_contractedCurvature_le_of_norm_le h _ _
    _ = 16 * C := by simp; ring

end MetricPathCurvatureBounds

open MetricPathCurvatureBounds in
theorem curvatureVolumeBounded [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] : CurvatureVolumeBounded := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M _ hM
  obtain ⟨Cr, hCr⟩ := exists_norm_curvatureAsTensor_le hM
  obtain ⟨R, hR⟩ := exists_volumeDensityRatio_le hM
  have hMe : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  set I0 := (M 0).frameGeometry.integral (fun _ _ => 1)
  have hCr0 := le_abs_self Cr
  have hR0 := le_abs_self R
  have hRI : R * I0 ≤ |R| * |I0| := by rw [← abs_mul]; exact le_abs_self _
  have hp : 0 ≤ |R| * |I0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCa := abs_nonneg Cr
  have hRa := abs_nonneg R
  refine ⟨16 * |Cr| + |R| * |I0| + |R| + 1, by positivity, fun t ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a x hx
    exact (hCr t ht a x hx).trans (by linarith)
  · rw [← integral_volumeDensityRatio_mul hM t 0 (isContinuous_const 1)]
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    calc (M 0).frameGeometry.integral (fun a x => volumeDensityRatio M t 0 a x * 1)
        ≤ (M 0).frameGeometry.integral (fun a x => R * (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => (1 : ℝ)) a x) :=
          (hMe (M 0).frameGeometry).integral_mono (isContinuous_mul (volumeDensityRatio_isContinuous hM t 0) (isContinuous_const 1))
            (isContinuous_mul (isContinuous_const R) (isContinuous_const 1))
            (fun a x hx => by simpa using hR t ht 0 h0 a x hx)
      _ = R * I0 := (hMe (M 0).frameGeometry).integral_const_mul R _
      _ ≤ _ := by linarith
  · intro a x hx
    have h := hCr t ht a x hx
    refine ⟨(abs_scalarCurvature_le_of_norm_le h).trans (by linarith), fun j k => (abs_contractedCurvature_le_of_norm_le h j k).trans (by linarith)⟩
  · intro t' ht' f hf hf0
    rw [← integral_volumeDensityRatio_mul hM t t' hf]
    calc (M t').frameGeometry.integral (fun a x => volumeDensityRatio M t t' a x * f a x)
        ≤ (M t').frameGeometry.integral (fun a x => R * f a x) :=
          (hMe (M t').frameGeometry).integral_mono (isContinuous_mul (volumeDensityRatio_isContinuous hM t t') hf) (isContinuous_mul (isContinuous_const R) hf)
            (fun a x hx => mul_le_mul_of_nonneg_right (hR t ht t' ht' a x hx) (hf0 a x hx))
      _ = R * (M t').frameGeometry.integral f := (hMe (M t').frameGeometry).integral_const_mul R f
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ((hMe (M t').frameGeometry).integral_nonneg hf0)

instance instFactCurvatureVolumeBounded [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold]
    [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] : Fact CurvatureVolumeBounded := ⟨curvatureVolumeBounded⟩

end MonopoleEquations
