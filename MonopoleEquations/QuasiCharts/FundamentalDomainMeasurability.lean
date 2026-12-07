import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace FundamentalDomainVolume

theorem volume_setOf_forall_mem_Icc (a b : Fin 4 → ℝ) :
    volume {y : RealFourSpace | ∀ i, y i ∈ Icc (a i) (b i)} = ∏ i, ENNReal.ofReal (b i - a i) := by
  have : {y : RealFourSpace | ∀ i, y i ∈ Icc (a i) (b i)} = WithLp.ofLp ⁻¹' Icc a b := by
    ext y; simp [Pi.le_def, forall_and]
  rw [this, (PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

theorem volume_setOf_forall_mem_Icc_lt_top (a b : Fin 4 → ℝ) : volume {y : RealFourSpace | ∀ i, y i ∈ Icc (a i) (b i)} < ⊤ := by
  rw [volume_setOf_forall_mem_Icc]; exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)

theorem continuous_evenCoordsToComplex [Fact IsModelMetric] : Continuous evenCoordsToComplex := by
  obtain ⟨L, hL, -, -⟩ := (Fact.out : IsModelMetric).exists_clm_eq_projection
  have : evenCoordsToComplex = ⇑L := funext fun x => (hL x).symm
  rw [this]; exact L.continuous

theorem measurable_apply (j : Fin 4) : Measurable fun x : RealFourSpace => x j := (piLpProj ℝ j).continuous.measurable

theorem measurableSet_adaptedFundamentalDomain [Fact IsModelMetric] (R : ℝ) : MeasurableSet (adaptedFundamentalDomain R) := by
  have hp : Continuous evenCoordsToComplex := continuous_evenCoordsToComplex
  exact (hp.measurable (measurableSet_singleton 0).compl).inter
    ((measurableSet_le hp.norm.measurable measurable_const).inter
      ((measurable_apply 1 measurableSet_Ico).inter (measurable_apply 3 measurableSet_Ico)))

theorem measurableSet_fillingFundamentalDomain [Fact IsModelMetric] : MeasurableSet fillingFundamentalDomain := by
  have hp : Continuous evenCoordsToComplex := continuous_evenCoordsToComplex
  exact (measurableSet_lt hp.norm.measurable measurable_const).inter
      ((measurable_apply 1 measurableSet_Ico).inter (measurable_apply 3 measurableSet_Ico))

theorem adaptedFundamentalDomain_subset_box (R : ℝ) :
    adaptedFundamentalDomain R ⊆ {y : RealFourSpace | ∀ i, y i ∈ Icc (![-|R|, 0, -|R|, 0] i) (![|R|, 8, |R|, 8] i)} := by
  rintro x ⟨-, hR, h1, h3⟩ i
  have h0 : |x 0| ≤ |R| := (Complex.abs_re_le_norm (evenCoordsToComplex x)).trans (hR.trans (le_abs_self R))
  have h2 : |x 2| ≤ |R| := (Complex.abs_im_le_norm (evenCoordsToComplex x)).trans (hR.trans (le_abs_self R))
  have hpi := Real.pi_le_four
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h3a, h3b⟩ := h3
  fin_cases i <;> simp <;> constructor <;>
    linarith [(abs_le.1 h0).1, (abs_le.1 h0).2, (abs_le.1 h2).1, (abs_le.1 h2).2]

theorem fillingFundamentalDomain_subset_box :
    fillingFundamentalDomain ⊆ {y : RealFourSpace | ∀ i, y i ∈ Icc (![-1/100, 0, -1/100, 0] i) (![1/100, 8, 1/100, 8] i)} := by
  rintro x ⟨hR, h1, h3⟩ i
  have hr : invTubeRadius ^ 2 ≤ 1 / 100 := by unfold invTubeRadius; norm_num
  have h0 : |x 0| ≤ 1 / 100 := (Complex.abs_re_le_norm (evenCoordsToComplex x)).trans (hR.le.trans hr)
  have h2 : |x 2| ≤ 1 / 100 := (Complex.abs_im_le_norm (evenCoordsToComplex x)).trans (hR.le.trans hr)
  have hpi := Real.pi_le_four
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h3a, h3b⟩ := h3
  fin_cases i <;> simp <;> constructor <;>
    linarith [(abs_le.1 h0).1, (abs_le.1 h0).2, (abs_le.1 h2).1, (abs_le.1 h2).2]

theorem setLIntegral_ofReal_le_mul_volume {s : Set RealFourSpace} (hs : MeasurableSet s) {f : RealFourSpace → ℝ} {c : ℝ} (h : ∀ x ∈ s, f x ≤ c) :
    ∫⁻ x in s, ENNReal.ofReal (f x) ≤ ENNReal.ofReal c * volume s :=
  calc _ ≤ ∫⁻ _ in s, ENNReal.ofReal c :=
        setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
    _ = _ := setLIntegral_const _ _

end FundamentalDomainVolume
end TubeModelGeometry
end MonopoleEquations
