import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedCountIntegralFormula

abbrev ChartModelSpace (r : ℕ) := ℝ × StandardInnerSpace r

instance instTranslationInvariantVolumeChartModelSpace (r : ℕ) : (volume : Measure (ChartModelSpace r)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

def detWithFirstRow {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (L : ChartModelSpace r →L[ℝ] ℝ) : ℝ := (L.prod A).det

def chartModelBasis (r : ℕ) : Module.Basis (Unit ⊕ Fin r) ℝ (ChartModelSpace r) :=
  (Module.Basis.singleton Unit ℝ).prod (EuclideanSpace.basisFun (Fin r) ℝ).toBasis

theorem detWithFirstRow_eq_det_updateRow {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (L : ChartModelSpace r →L[ℝ] ℝ) :
    detWithFirstRow A L = ((LinearMap.toMatrix (chartModelBasis r) (chartModelBasis r)
      ((0 : ChartModelSpace r →L[ℝ] ℝ).prod A : ChartModelSpace r →ₗ[ℝ] ChartModelSpace r)).updateRow (Sum.inl ())
      fun j => L (chartModelBasis r j)).det := by
  unfold detWithFirstRow ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (chartModelBasis r)]
  congr 1
  ext i j
  rcases i with ⟨⟨⟩⟩ | i
  · simp [LinearMap.toMatrix_apply, chartModelBasis]
  · simp [LinearMap.toMatrix_apply, chartModelBasis]

theorem detWithFirstRow_add {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (L L' : ChartModelSpace r →L[ℝ] ℝ) :
    detWithFirstRow A (L + L') = detWithFirstRow A L + detWithFirstRow A L' := by
  simp only [detWithFirstRow_eq_det_updateRow, ← Matrix.det_updateRow_add]
  rfl

theorem detWithFirstRow_smul {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (c : ℝ) (L : ChartModelSpace r →L[ℝ] ℝ) :
    detWithFirstRow A (c • L) = c * detWithFirstRow A L := by
  simp only [detWithFirstRow_eq_det_updateRow, ← Matrix.det_updateRow_smul]
  rfl

theorem detWithFirstRow_zero {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) : detWithFirstRow A 0 = 0 := by
  simpa using detWithFirstRow_smul A 0 0

theorem detWithFirstRow_sum {r : ℕ} {ι : Type} (s : Finset ι) (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (L : ι → ChartModelSpace r →L[ℝ] ℝ) :
    detWithFirstRow A (∑ i ∈ s, L i) = ∑ i ∈ s, detWithFirstRow A (L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [detWithFirstRow_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, detWithFirstRow_add, ih]

theorem det_comp {r : ℕ} (A B : ChartModelSpace r →L[ℝ] ChartModelSpace r) : (A.comp B).det = A.det * B.det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_comp]; rfl

theorem detWithFirstRow_comp {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (L : ChartModelSpace r →L[ℝ] ℝ) (T : ChartModelSpace r →L[ℝ] ChartModelSpace r) :
    detWithFirstRow (A.comp T) (L.comp T) = detWithFirstRow A L * T.det := by
  unfold detWithFirstRow
  rw [← det_comp]; rfl

theorem detWithFirstRow_comp_eq_zero {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) (μ : StandardInnerSpace r →L[ℝ] ℝ) : detWithFirstRow A (μ.comp A) = 0 := by
  have h : (μ.comp A).prod A = ((μ.comp (ContinuousLinearMap.snd ℝ ℝ (StandardInnerSpace r))).prod
      (ContinuousLinearMap.snd ℝ ℝ (StandardInnerSpace r))).comp ((0 : ChartModelSpace r →L[ℝ] ℝ).prod A) := by
    ext x <;> simp
  have h0 := detWithFirstRow_zero A
  unfold detWithFirstRow at *
  rw [h, det_comp, h0, mul_zero]

theorem detWithFirstRow_fst {r : ℕ} (A : ChartModelSpace r →L[ℝ] StandardInnerSpace r) :
    detWithFirstRow A (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) =
      (A.comp (ContinuousLinearMap.inr ℝ ℝ (StandardInnerSpace r))).det := by
  unfold detWithFirstRow ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (chartModelBasis r),
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin r) ℝ).toBasis]
  set M := LinearMap.toMatrix (chartModelBasis r) (chartModelBasis r)
    ((ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)).prod A : ChartModelSpace r →ₗ[ℝ] ChartModelSpace r) with hM
  rw [← Matrix.fromBlocks_toBlocks M]
  have h12 : M.toBlocks₁₂ = 0 := by
    ext i j; simp [hM, Matrix.toBlocks₁₂, LinearMap.toMatrix_apply, chartModelBasis]
  have h11 : M.toBlocks₁₁ = 1 := by
    ext i j; simp [hM, Matrix.toBlocks₁₁, LinearMap.toMatrix_apply, chartModelBasis]
  rw [h12, h11, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  congr 1
  ext i j; simp [hM, Matrix.toBlocks₂₂, LinearMap.toMatrix_apply, chartModelBasis]

theorem continuous_detWithFirstRow {r : ℕ} :
    Continuous fun p : (ChartModelSpace r →L[ℝ] StandardInnerSpace r) × (ChartModelSpace r →L[ℝ] ℝ) => detWithFirstRow p.1 p.2 := by
  unfold detWithFirstRow
  refine ContinuousLinearMap.continuous_det.comp ?_
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_snd.prodMk continuous_fst)

def equivStandardInnerSpaceSucc (r : ℕ) : ChartModelSpace r ≃L[ℝ] StandardInnerSpace (r + 1) :=
  ((((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin r → ℝ))).trans
    (Fin.consLinearEquiv ℝ fun _ : Fin (r + 1) => ℝ)).trans
    (WithLp.linearEquiv 2 ℝ (Fin (r + 1) → ℝ)).symm).toContinuousLinearEquiv

theorem equivStandardInnerSpaceSucc_zero_add_smul_single {r : ℕ} (c : ℝ) (v : StandardInnerSpace r) :
    equivStandardInnerSpaceSucc r (0, v) + (c - equivStandardInnerSpaceSucc r (0, v) 0) • EuclideanSpace.single 0 (1 : ℝ) = equivStandardInnerSpaceSucc r (c, v) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [equivStandardInnerSpaceSucc]

theorem det_conj_equivStandardInnerSpaceSucc {r : ℕ} (A : ChartModelSpace r →L[ℝ] ChartModelSpace r) :
    ((equivStandardInnerSpaceSucc r : ChartModelSpace r →L[ℝ] StandardInnerSpace (r + 1)).comp (A.comp ((equivStandardInnerSpaceSucc r).symm : StandardInnerSpace (r + 1) →L[ℝ] ChartModelSpace r))).det
      = A.det := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_conj (A : ChartModelSpace r →ₗ[ℝ] ChartModelSpace r) (equivStandardInnerSpaceSucc r).toLinearEquiv]
  rfl

theorem contDiff_indicator_of_contDiffOn {r : ℕ} {U C : Set (ChartModelSpace r)} {p : ChartModelSpace r → ℝ} {k : WithTop ℕ∞}
    (hU : IsOpen U) (hp : ContDiffOn ℝ k p U) (hC : IsClosed C) (hCU : C ⊆ U)
    (h0 : ∀ x ∈ U, x ∉ C → p x = 0) : ContDiff ℝ k (U.indicator p) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · refine (hp.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy using indicator_of_mem hy _
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun h => hx (hCU h)] with y hy
    by_cases hy' : y ∈ U
    · rw [indicator_of_mem hy', h0 y hy' hy]
    · rw [indicator_of_notMem hy']

theorem integral_detWithFirstRow_fderiv_eq_zero [Fact DeterminantIsNullLagrangian] {r : ℕ} {U C : Set (ChartModelSpace r)} {p : ChartModelSpace r → ℝ} {G : ChartModelSpace r → StandardInnerSpace r}
    (hU : IsOpen U) (hp : ContDiffOn ℝ ∞ p U) (hG : ContDiffOn ℝ ∞ G U) (hC : IsCompact C)
    (hCU : C ⊆ U) (h0 : ∀ x ∈ U, x ∉ C → p x = 0) :
    ∫ x in U, detWithFirstRow (fderiv ℝ G x) (fderiv ℝ p x) = 0 := by
  have hq := contDiff_indicator_of_contDiffOn hU hp hC.isClosed hCU h0
  set q := U.indicator p with hqd
  have hsq : tsupport q ⊆ C := by
    refine closure_minimal (fun x hx => ?_) hC.isClosed
    by_contra hxC
    by_cases hy' : x ∈ U
    · exact hx (by rw [hqd, indicator_of_mem hy', h0 x hy' hxC])
    · exact hx (by rw [hqd, indicator_of_notMem hy'])
  have h1 : ∫ x in U, detWithFirstRow (fderiv ℝ G x) (fderiv ℝ p x) =
      ∫ x in tsupport q, detWithFirstRow (fderiv ℝ G x) (fderiv ℝ q x) := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet (hsq.trans hCU)]
    · refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      have : q =ᶠ[𝓝 x] p := by
        filter_upwards [hU.mem_nhds hx] with y hy using indicator_of_mem hy _
      simp only [this.fderiv_eq]
    · intro x hx
      rw [fderiv_of_notMem_tsupport ℝ hx.2, detWithFirstRow_zero]
  rw [h1]
  set e := equivStandardInnerSpaceSucc r with he
  have hts : tsupport (q ∘ e.symm) = e.symm ⁻¹' tsupport q :=
    tsupport_comp_eq_preimage q e.symm.toHomeomorph
  have hN := (Fact.out : DeterminantIsNullLagrangian) (r + 1) (e.symm ⁻¹' U) (fun y => e (0, G (e.symm y)))
    (q ∘ e.symm) 0 (hU.preimage e.symm.continuous)
    (e.contDiff.comp_contDiffOn (contDiffOn_const.prodMk
      (hG.comp e.symm.contDiff.contDiffOn fun _ h => h)))
    (hq.comp e.symm.contDiff)
    ((HasCompactSupport.intro hC fun x hx => image_eq_zero_of_notMem_tsupport
      fun h => hx (hsq h)).comp_homeomorph e.symm.toHomeomorph)
    (by rw [hts]; exact preimage_mono (hsq.trans hCU))
  simp only [he, equivStandardInnerSpaceSucc_zero_add_smul_single] at hN
  rw [← he, hts] at hN
  have h2 : ∫ y in e.symm ⁻¹' tsupport q,
      detWithFirstRow (fderiv ℝ G (e.symm y)) (fderiv ℝ q (e.symm y)) = 0 := by
    rw [← hN]
    refine setIntegral_congr_fun ((isClosed_tsupport q).preimage e.symm.continuous).measurableSet
      fun y hy => ?_
    have hGd : HasFDerivAt G (fderiv ℝ G (e.symm y)) (e.symm y) :=
      ((hG.contDiffAt (hU.mem_nhds (hCU (hsq hy)))).differentiableAt (by simp)).hasFDerivAt
    have hqd' : HasFDerivAt q (fderiv ℝ q (e.symm y)) (e.symm y) :=
      (hq.differentiable (by simp) _).hasFDerivAt
    have := e.hasFDerivAt.comp y ((hqd'.prodMk hGd).comp y e.symm.hasFDerivAt)
    have h3 := this.fderiv
    change _ = (fderiv ℝ (e ∘ (fun x => (q x, G x)) ∘ e.symm) y).det
    rw [h3, det_conj_equivStandardInnerSpaceSucc]; rfl
  have h4 := e.symm.toHomeomorph.measurableEmbedding.setIntegral_map (μ := volume)
    (fun x => detWithFirstRow (fderiv ℝ G x) (fderiv ℝ q x)) (tsupport q)
  have : (Measure.map e.symm (volume : Measure (StandardInnerSpace (r + 1)))).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map _
  have h5 := Measure.isAddLeftInvariant_eq_smul (volume : Measure (ChartModelSpace r))
    (Measure.map e.symm (volume : Measure (StandardInnerSpace (r + 1))))
  rw [h5, Measure.restrict_smul, integral_smul_nnreal_measure]
  erw [h4, h2]
  simp

theorem deriv_smoothTransition_eq_zero_of_not_mem_Icc {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition s = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
    rw [this.deriv_eq, deriv_const]
  · have : Real.smoothTransition =ᶠ[𝓝 s] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le hy.le
    rw [this.deriv_eq, deriv_const]

theorem eq_of_forall_integral_deriv_mul_eq_zero {D : ℝ → ℝ} (hD : Continuous D)
    (H : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t ∉ Icc (0 : ℝ) 1, f t = 0) → ∫ t, deriv f t * D t = 0) :
    D 0 = D 1 := by
  set S := Real.smoothTransition with hS
  have hSs : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hS' : Continuous (deriv S) := hSs.continuous_deriv (by simp)
  have hcs : ∀ a ε : ℝ, ∫ s, deriv S s * D (a + ε * s) =
      ∫ s in (0 : ℝ)..1, deriv S s * D (a + ε * s) := by
    intro a ε
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [deriv_smoothTransition_eq_zero_of_not_mem_Icc hx, zero_mul]
  have hsub : ∀ a ε : ℝ, 0 < ε → Integrable (fun t => deriv S ((t - a) / ε) / ε * D t) ∧
      ∫ t, deriv S ((t - a) / ε) / ε * D t = ∫ s in (0 : ℝ)..1, deriv S s * D (a + ε * s) := by
    intro a ε hε
    constructor
    · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := a + ε)) fun x hx => ?_
      rw [deriv_smoothTransition_eq_zero_of_not_mem_Icc, zero_div, zero_mul]
      intro h
      refine hx ⟨?_, ?_⟩
      · have := (le_div_iff₀ hε).1 h.1; linarith
      · have := (div_le_iff₀ hε).1 h.2; linarith
    · rw [← hcs]
      have h1 := Measure.integral_comp_div (fun s => deriv S s * D (a + ε * s)) ε
      have h2 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
        (fun x => deriv S (x / ε) * D (a + ε * (x / ε))) a
      rw [abs_of_pos hε, smul_eq_mul, ← h2] at h1
      have h3 : ∀ t, deriv S ((t - a) / ε) / ε * D t =
          ε⁻¹ * (deriv S ((t - a) / ε) * D (a + ε * ((t - a) / ε))) := by
        intro t
        rw [show a + ε * ((t - a) / ε) = t by field_simp; ring]; ring
      simp only [h3]
      rw [integral_const_mul, h1]; field_simp
  have hder : ∀ a ε t : ℝ, HasDerivAt (fun t => S ((t - a) / ε)) (deriv S ((t - a) / ε) / ε) t := by
    intro a ε t
    have := ((hSs.differentiable (by simp) ((t - a) / ε)).hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).div_const ε)
    exact HasDerivAt.congr_deriv this (by ring)
  let h : ℝ → ℝ := fun ε => (∫ s in (0 : ℝ)..1, deriv S s * D (0 + ε * s)) -
    ∫ s in (0 : ℝ)..1, deriv S s * D (1 - ε + ε * s)
  have hc : Continuous h := by
    refine Continuous.sub ?_ ?_ <;>
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1 <;>
    fun_prop
  have hz : ∀ ε ∈ Ioo (0 : ℝ) 1, h ε = 0 := by
    intro ε hε
    have := H (fun t => S ((t - 0) / ε) - S ((t - (1 - ε)) / ε)) (by fun_prop) (by
      intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [hS, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos, sub_zero]
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hε.2]) hε.1.le
        · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hε.2]) hε.1.le
      · rw [hS, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, sub_self]
        · exact (le_div_iff₀ hε.1).2 (by linarith [hε.2])
        · exact (le_div_iff₀ hε.1).2 (by linarith [hε.2]))
    have hd : ∀ t, deriv (fun t => S ((t - 0) / ε) - S ((t - (1 - ε)) / ε)) t * D t =
        deriv S ((t - 0) / ε) / ε * D t - deriv S ((t - (1 - ε)) / ε) / ε * D t := by
      intro t
      rw [((hder 0 ε t).fun_sub (hder (1 - ε) ε t)).deriv, sub_mul]
    simp only [hd] at this
    rw [integral_sub (hsub _ _ hε.1).1 (hsub _ _ hε.1).1, (hsub _ _ hε.1).2,
      (hsub _ _ hε.1).2] at this
    exact this
  have h0 : h 0 = 0 := by
    have : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    exact closure_minimal hz (isClosed_eq hc continuous_const) this
  have h1 : ∫ s in (0 : ℝ)..1, deriv S s = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hSs.differentiable (by simp) x)
      (hS'.intervalIntegrable _ _)]
    simp [hS]
  simp only [h, zero_mul, add_zero, sub_zero, intervalIntegral.integral_mul_const, h1] at h0
  linarith

theorem integral_fiber_zero_eq_fiber_one_of_integral_deriv_mul {r : ℕ} {g : ChartModelSpace r → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (H : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t ∉ Icc (0 : ℝ) 1, f t = 0) →
      ∫ x, deriv f x.1 * g x = 0) : ∫ u, g (0, u) = ∫ u, g (1, u) := by
  refine eq_of_forall_integral_deriv_mul_eq_zero (D := fun t => ∫ u, g (t, u)) ?_ fun f hf h0 => ?_
  · rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (k := Prod.snd '' tsupport g)
      (hc.isCompact.image continuous_snd) (by fun_prop) fun p x _ hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
  · have hf' : Continuous (deriv f) := hf.continuous_deriv (by simp)
    have := H f hf h0
    rw [Measure.volume_eq_prod, integral_prod] at this
    · simpa only [integral_const_mul] using this
    · rw [← Measure.volume_eq_prod]
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_left

end MonopoleEquations.SignedCountIntegralFormula
