import MonopoleEquations.WeightedAnalysis.CompletedLevelPointEvaluation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace CompletedGaugeAlgebraEvaluation

theorem eventually_mem_puncturedPlane_cocompact : ∀ᶠ z in cocompact ℂ, z ∈ originComplement := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  show z ∈ ({0} : Set ℂ)ᶜ
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  rintro rfl
  rw [norm_zero] at hz
  norm_num at hz

theorem eventually_ofReal_mem_puncturedPlane_nhdsGT_zero : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) ∈ originComplement := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : (0 : ℝ) < r)
  show (r : ℂ) ∈ ({0} : Set ℂ)ᶜ
  rw [Set.mem_compl_iff, Set.mem_singleton_iff]
  exact Complex.ofReal_ne_zero.2 hr.ne'

theorem tendsto_slowWeight_cocompact [Fact ScaleFunctionsProperties] : Tendsto slowWeight (cocompact ℂ) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_norm_cocompact_atTop
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with z hz
  exact (((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.2.2.2.2 hz).2.1

theorem tendsto_slowWeight_ofReal_nhdsGT_zero [Fact ScaleFunctionsProperties] : Tendsto (fun r : ℝ => slowWeight (r : ℂ)) (𝓝[>] 0) atTop := by
  have hl : Tendsto (fun r : ℝ => 1 + -Real.log r) (𝓝[>] 0) atTop :=
    Filter.tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with r hr
  have hz : (r : ℂ) ∈ originComplement := by
    show (r : ℂ) ∈ ({0} : Set ℂ)ᶜ
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact Complex.ofReal_ne_zero.2 (ne_of_gt hr.1)
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have := (((Fact.out : ScaleFunctionsProperties).2.2.2.1 (r : ℂ) hz).2.2 (by rw [hn]; exact hr.2.le)).2.1
  rw [hn] at this
  linarith

theorem tendsto_connectionWeight_smul_evalAt_zero [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact StandardScaleEvaluation] (s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)) (hs : IsStandardScale s)
    (m : ℕ) (hm : 4 ≤ m) {α : Type} (l : Filter α) (f : α → ℂ) (hf : ∀ᶠ a in l, f a ∈ originComplement)
    (hr : Tendsto (fun a => slowWeight (f a)) l atTop) (y : s.CompletedLevel m) :
    Tendsto (fun a => connectionWeight (f a) • evalAt s m (f a) y) l (𝓝 0) := by
  obtain ⟨Cw, hCw0, hCw⟩ := exists_abs_connectionWeight_le
  obtain ⟨Ce, hCe0, hCe⟩ := exists_norm_evalAt_section_le_mul_inv_slowWeight s hs m hm
  have h0 := (tendsto_inv_atTop_zero.comp hr).const_mul (Cw * Ce * ‖y‖)
  rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hf] with a ha
  have h1 := (evalAt s m (f a)).le_opNorm y
  have h2 := hCe (f a) ha
  have h3 := hCw (f a) ha
  show _ ≤ Cw * Ce * ‖y‖ * (slowWeight (f a))⁻¹
  calc ‖connectionWeight (f a) • evalAt s m (f a) y‖ = |connectionWeight (f a)| * ‖evalAt s m (f a) y‖ := by
        rw [norm_smul, Real.norm_eq_abs (connectionWeight (f a))]
    _ ≤ Cw * (Ce * (slowWeight (f a))⁻¹ * ‖y‖) :=
        mul_le_mul h3 (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _) hCw0
    _ = _ := by ring

theorem fibreOne_ne_zero [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : fibreOne ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hmk, -, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  intro h
  have h1 : (fibreOne).gaugePart = 1 := (hmk 1 1 1 1).1
  have h2 : (fibreOne).gaugePart = 0 := by rw [h, ← hLg, map_zero]
  rw [h1] at h2
  exact one_ne_zero h2

theorem fibreAlgebraFunction_mk_zero {D : CouplingPath} (a : OrthogonalSum ℝ D.fibreAlgebraLimitSubspace) (z : ℂ) : fibreAlgebraFunction ((a, 0) : D.FibreAlgebraSectionSpace) z = limitPartCLM D z a :=
  (fibreAlgebraFunction_eq_add _ z).trans ((congrArg (limitPartCLM D z a + ·) (smul_zero (connectionWeight z))).trans (add_zero _))

theorem exists_bilinearCLM_eq_mul [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ∃ L : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra, ∀ w w', L w w' = w.mul w' := by
  obtain ⟨h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  exact h

theorem exists_clm_eq_gaugePart [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ∃ L : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2, ∀ w, L w = w.gaugePart := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -, -, -, -, -, -, -, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  exact h

theorem exists_clm_eq_infinitesimalToFibreAlgebra [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ∃ L : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] ModelFibreAlgebra, ∀ ξ, L ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -, -, -, -, -, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  exact h

def mulBilinear [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra := Classical.choose exists_bilinearCLM_eq_mul
theorem mulCLM_apply [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (w w' : ModelFibreAlgebra) : mulBilinear w w' = w.mul w' :=
  Classical.choose_spec exists_bilinearCLM_eq_mul w w'
def gaugePartCLM [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2 := Classical.choose exists_clm_eq_gaugePart
theorem gaugePartCLM_apply [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (w : ModelFibreAlgebra) : gaugePartCLM w = w.gaugePart := Classical.choose_spec exists_clm_eq_gaugePart w
def infinitesimalToFibreAlgebraCLM [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] ModelFibreAlgebra := Classical.choose exists_clm_eq_infinitesimalToFibreAlgebra
theorem infinitesimalToFibreAlgebraCLM_apply [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] (ξ : InfinitesimalGaugeAlgebra 2 2) : infinitesimalToFibreAlgebraCLM ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ := Classical.choose_spec exists_clm_eq_infinitesimalToFibreAlgebra ξ

section
variable {D : CouplingPath} (𝒮 : D.GaugeSliceSystem) {s : InnerProductScale (rapidEquivariantSubmodule fibreNegationSymmetry)} (m : ℕ) [Fact ContinuousExtensionProperties]
  (hσ : 𝒮.algebraScale = (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd s)
include hσ

theorem eq_zero_of_forall_evalAt_eq_zero [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact TipParallelSectionProperties] [Fact StandardScaleEvaluation] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary]
    (hD : D.IsAdmissible) (hs : IsStandardScale s) (hm : 4 ≤ m) (x : 𝒮.algebraScale.CompletedLevel m) (hx : ∀ z ∈ originComplement, evalCompletedAt 𝒮 s m z x = 0) : x = 0 := by
  let g0 : D.FibreAlgebraSectionSpace := (limitProjection 𝒮 m x, 0)
  have hfn : ∀ z ∈ originComplement, fibreAlgebraFunction g0 z = -(connectionWeight z • evalAt s m z (sectionProjection 𝒮 s m x)) := by
    intro z hz
    have h := hx z hz
    rw [evalAt_apply] at h
    exact (fibreAlgebraFunction_mk_zero _ z).trans (eq_neg_of_add_eq_zero_left h)
  obtain ⟨-, -, -, h0, hinf⟩ := ((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g0
  have hc : scalarPart g0 • fibreOne = -0 := by
    refine tendsto_nhds_unique hinf ?_
    have := (tendsto_connectionWeight_smul_evalAt_zero s hs m hm (cocompact ℂ) id eventually_mem_puncturedPlane_cocompact tendsto_slowWeight_cocompact (sectionProjection 𝒮 s m x)).neg
    refine this.congr' ?_
    filter_upwards [eventually_mem_puncturedPlane_cocompact] with z hz
    exact (hfn z hz).symm
  have hw : scalarPart g0 • fibreOne + limitValue g0 = -0 := by
    refine tendsto_nhds_unique h0 ?_
    have := (tendsto_connectionWeight_smul_evalAt_zero s hs m hm (𝓝[>] (0 : ℝ)) (fun r : ℝ => (r : ℂ)) eventually_ofReal_mem_puncturedPlane_nhdsGT_zero tendsto_slowWeight_ofReal_nhdsGT_zero (sectionProjection 𝒮 s m x)).neg
    refine this.congr' ?_
    filter_upwards [eventually_ofReal_mem_puncturedPlane_nhdsGT_zero] with r hr
    exact (hfn _ hr).symm
  rw [neg_zero] at hc hw
  rw [hc, zero_add] at hw
  have hc' : scalarPart g0 = 0 := (smul_eq_zero.1 hc).resolve_right fibreOne_ne_zero
  have ha : limitProjection 𝒮 m x = 0 := orthogonalSum_eq_zero_of_fst_of_snd _ hc' hw
  have hy : sectionProjection 𝒮 s m x = 0 := by
    apply ((Fact.out : StandardScaleEvaluation) ModelFibreAlgebra fibreNegationSymmetry s hs m hm).2.2.1
    intro z hz
    have h := hfn z hz
    have e : fibreAlgebraFunction g0 z = 0 := (fibreAlgebraFunction_mk_zero _ z).trans (by rw [ha, map_zero])
    have hpos := ((Fact.out : WeightProperties).2.2.1).pos z hz
    have h' : connectionWeight z • evalAt s m z (sectionProjection 𝒮 s m x) = 0 := neg_eq_zero.1 (e.symm.trans h).symm
    exact (smul_eq_zero.1 h').resolve_left hpos.ne'
  have hn := norm_sq_eq_norm_sq_limitProjection_add_sectionProjection 𝒮 m hσ x
  have h1 : ‖limitProjection 𝒮 m x‖ = 0 := by rw [ha]; exact norm_zero
  have h2 : ‖sectionProjection 𝒮 s m x‖ = 0 := by rw [hy]; exact norm_zero
  rw [h1, h2] at hn
  have h3 : ‖x‖ ^ 2 = 0 := by rw [hn]; norm_num
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3)
end

end CompletedGaugeAlgebraEvaluation
end MonopoleEquations
