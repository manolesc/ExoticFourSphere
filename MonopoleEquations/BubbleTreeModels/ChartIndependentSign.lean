import MonopoleEquations.BubbleTreeModels.FibredBundleSection
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalSectionSign

theorem det_eq_det_snd_comp_inr_of_fst_comp_eq {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (L : ℝ × V →ₗ[ℝ] ℝ × V) (h : (LinearMap.fst ℝ ℝ V).comp L = LinearMap.fst ℝ ℝ V) :
    LinearMap.det L = LinearMap.det ((LinearMap.snd ℝ ℝ V).comp (L.comp (LinearMap.inr ℝ ℝ V))) := by
  classical
  let b := Module.finBasis ℝ V
  let b1 := Module.Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix (b1.prod b), ← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix (b1.prod b) (b1.prod b) L = Matrix.fromBlocks 1 0
      (Matrix.of fun i _ => b.repr (L (1, 0)).2 i)
      (LinearMap.toMatrix b b ((LinearMap.snd ℝ ℝ V).comp (L.comp (LinearMap.inr ℝ ℝ V)))) := by
    have h1 : ∀ x, (L x).1 = x.1 := fun x => LinearMap.congr_fun h x
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, h1]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, h1]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply, b1]
    · simp [LinearMap.toMatrix_apply, Module.Basis.prod_repr_inr, Module.Basis.prod_apply]
  rw [hM, Matrix.det_fromBlocks_zero₁₂]
  simp

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y)

theorem continuousLinearMap_det_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : V →L[ℝ] V) :
    (A.comp B).det = A.det * B.det := LinearMap.det_comp (A : V →ₗ[ℝ] V) B

theorem norm_apply_of_mem_unitary {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (v : StandardInnerSpace r) : ‖g v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary hg v

theorem eq_zero_of_mem_unitary_of_apply_eq_zero {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) {v : StandardInnerSpace r} (h : g v = 0) : v = 0 := by
  rw [← norm_eq_zero, ← norm_apply_of_mem_unitary hg, h, norm_zero]

theorem continuousOn_localSection (i : K.chartIndexType) : ContinuousOn (K.localSection i) (K.chart i).source := by
  have h := ((K.contDiffOn_localSection i).continuousOn).comp (K.chart i).continuousOn (K.chart i).mapsTo
  refine h.congr fun y hy => ?_
  simp [Function.comp, (K.chart i).left_inv hy]

theorem continuous_time : Continuous K.time := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hy := (K.exists_mem_chart_source y).choose_spec
  set i := (K.exists_mem_chart_source y).choose
  have hc : ContinuousAt (fun z => (K.chart i z).1) y :=
    continuous_fst.continuousAt.comp ((K.chart i).continuousAt hy)
  refine hc.congr ?_
  filter_upwards [(K.chart i).open_source.mem_nhds hy] with z hz
  exact K.chart_fst_eq_time i z hz

theorem transition_self_apply (i : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart i).source) : K.transition i i y = 1 := by
  have hu := K.transition_mem_unitary i i y ⟨hy, hy⟩
  have hc := K.transition_mul_transition i i i y ⟨⟨hy, hy⟩, hy⟩
  have h1 : star (K.transition i i y) * K.transition i i y = 1 := Unitary.star_mul_self_of_mem hu
  calc K.transition i i y = star (K.transition i i y) * K.transition i i y * K.transition i i y := by rw [h1, one_mul]
    _ = star (K.transition i i y) * (K.transition i i y * K.transition i i y) := by rw [mul_assoc]
    _ = 1 := by rw [hc, h1]

theorem norm_localSection_eq (i j : K.chartIndexType) (y : Y) (hi : y ∈ (K.chart i).source) (hj : y ∈ (K.chart j).source) :
    ‖K.localSection i y‖ = ‖K.localSection j y‖ := by
  rw [K.localSection_eq_transition_apply i j y ⟨hi, hj⟩, norm_apply_of_mem_unitary (K.transition_mem_unitary i j y ⟨hi, hj⟩)]

theorem continuous_norm_localSection_chartIndex : Continuous (fun y => ‖K.localSection (K.chartIndexAt y) y‖) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hy : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec
  have hc : ContinuousAt (fun z => ‖K.localSection (K.chartIndexAt y) z‖) y :=
    ((continuousOn_localSection K _).continuousAt ((K.chart _).open_source.mem_nhds hy)).norm
  refine hc.congr ?_
  filter_upwards [(K.chart (K.chartIndexAt y)).open_source.mem_nhds hy] with z hz
  exact norm_localSection_eq K _ _ z hz (K.exists_mem_chart_source z).choose_spec

theorem sign_sliceDetFDeriv_eq_of_localSection_eq_zero (i j : K.chartIndexType) (y : Y) (hi : y ∈ (K.chart i).source) (hj : y ∈ (K.chart j).source)
    (h0 : K.localSection i y = 0) : SignType.sign (K.sliceDetFDeriv i y) = SignType.sign (K.sliceDetFDeriv j y) := by
  have hsj : K.localSection j y = 0 := eq_zero_of_mem_unitary_of_apply_eq_zero (K.transition_mem_unitary i j y ⟨hi, hj⟩) (by rw [← K.localSection_eq_transition_apply i j y ⟨hi, hj⟩, h0])
  set Ω := (K.chart j).target ∩ (K.chart j).symm ⁻¹' (K.chart i).source with hΩdef
  have hΩ : IsOpen Ω := (K.chart j).isOpen_inter_preimage_symm (K.chart i).open_source
  have hφj : K.chart j y = (K.time y, (K.chart j y).2) := Prod.ext (K.chart_fst_eq_time j y hj) rfl
  have hφi : K.chart i y = (K.time y, (K.chart i y).2) := Prod.ext (K.chart_fst_eq_time i y hi) rfl
  have hx0 : (K.time y, (K.chart j y).2) ∈ Ω := by
    rw [← hφj]; exact ⟨(K.chart j).map_source hj, by simpa [(K.chart j).left_inv hj] using hi⟩
  have hfst : ∀ x ∈ Ω, ((K.chart i ∘ (K.chart j).symm) x).1 = x.1 := by
    intro x hx
    have hz : (K.chart j).symm x ∈ (K.chart j).source := (K.chart j).map_target hx.1
    simp only [Function.comp]
    rw [K.chart_fst_eq_time i _ hx.2, ← K.chart_fst_eq_time j _ hz, (K.chart j).right_inv hx.1]
  set L := fderiv ℝ (K.chart i ∘ (K.chart j).symm) (K.time y, (K.chart j y).2) with hL
  have hΨd : DifferentiableAt ℝ (K.chart i ∘ (K.chart j).symm) (K.time y, (K.chart j y).2) :=
    ((K.contDiffOn_chart_trans i j).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx0)
  have hLfst : (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)).comp L = ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := StandardInnerSpace r)).comp _ hΨd.hasFDerivAt
    have h2 : HasFDerivAt (fun x => ((K.chart i ∘ (K.chart j).symm) x).1)
        (ContinuousLinearMap.fst ℝ ℝ (StandardInnerSpace r)) (K.time y, (K.chart j y).2) := by
      refine (hasFDerivAt_fst).congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hx0] with x hx
      exact hfst x hx
    exact h1.unique h2
  have hdetL : L.det = ((ContinuousLinearMap.snd ℝ ℝ (StandardInnerSpace r)).comp
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (StandardInnerSpace r)))).det := by
    have := det_eq_det_snd_comp_inr_of_fst_comp_eq (L : ℝ × StandardInnerSpace r →ₗ[ℝ] ℝ × StandardInnerSpace r) (congrArg ContinuousLinearMap.toLinearMap hLfst)
    simpa [ContinuousLinearMap.det] using this
  have he : HasFDerivAt (fun u : StandardInnerSpace r => (K.time y, u)) (ContinuousLinearMap.inr ℝ ℝ (StandardInnerSpace r))
      (K.chart j y).2 := hasFDerivAt_prodMk_right _ _
  have hev : ∀ᶠ u in 𝓝 (K.chart j y).2, (K.time y, u) ∈ Ω :=
    he.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hx0)
  have hψ : HasFDerivAt (fun u => ((K.chart i ∘ (K.chart j).symm) (K.time y, u)).2)
      ((ContinuousLinearMap.snd ℝ ℝ (StandardInnerSpace r)).comp (L.comp (ContinuousLinearMap.inr ℝ ℝ (StandardInnerSpace r))))
      (K.chart j y).2 := hasFDerivAt_snd.comp _ (hΨd.hasFDerivAt.comp _ he)
  have hψ0 : ((K.chart i ∘ (K.chart j).symm) (K.time y, (K.chart j y).2)).2 = (K.chart i y).2 := by
    simp only [Function.comp]; rw [← hφj, (K.chart j).left_inv hj]
  have hGi : DifferentiableAt ℝ (fun u => K.localSection i ((K.chart i).symm (K.time y, u))) (K.chart i y).2 := by
    have hx : (K.time y, (K.chart i y).2) ∈ (K.chart i).target := by rw [← hφi]; exact (K.chart i).map_source hi
    have h1 := ((K.contDiffOn_localSection i).differentiableOn (by simp)).differentiableAt
      ((K.chart i).open_target.mem_nhds hx)
    exact h1.comp _ (hasFDerivAt_prodMk_right (K.time y) (K.chart i y).2).differentiableAt
  have hGj : DifferentiableAt ℝ (fun u => K.localSection j ((K.chart j).symm (K.time y, u))) (K.chart j y).2 := by
    have h1 := ((K.contDiffOn_localSection j).differentiableOn (by simp)).differentiableAt
      ((K.chart j).open_target.mem_nhds hx0.1)
    exact h1.comp _ he.differentiableAt
  have hKf : DifferentiableAt ℝ (fun u => K.transition i j ((K.chart j).symm (K.time y, u))) (K.chart j y).2 := by
    have h1 := ((K.contDiffOn_transition i j).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx0)
    exact h1.comp _ he.differentiableAt
  have hGj0 : K.localSection j ((K.chart j).symm (K.time y, (K.chart j y).2)) = 0 := by
    rw [← hφj, (K.chart j).left_inv hj, hsj]
  have hKf0 : K.transition i j ((K.chart j).symm (K.time y, (K.chart j y).2)) = K.transition i j y := by
    rw [← hφj, (K.chart j).left_inv hj]
  have hfun : (fun u => K.transition i j ((K.chart j).symm (K.time y, u)) (K.localSection j ((K.chart j).symm (K.time y, u))))
      =ᶠ[𝓝 (K.chart j y).2] (fun u => K.localSection i ((K.chart i).symm (K.time y, u))) ∘
        (fun u => ((K.chart i ∘ (K.chart j).symm) (K.time y, u)).2) := by
    filter_upwards [hev] with u hu
    have hz : (K.chart j).symm (K.time y, u) ∈ (K.chart j).source := (K.chart j).map_target hu.1
    have hfst' := hfst _ hu
    have hpt : (K.time y, ((K.chart i ∘ (K.chart j).symm) (K.time y, u)).2) = (K.chart i ∘ (K.chart j).symm) (K.time y, u) :=
      Prod.ext hfst'.symm rfl
    simp only [Function.comp_apply] at hpt ⊢
    rw [hpt, (K.chart i).left_inv hu.2, K.localSection_eq_transition_apply i j _ ⟨hu.2, hz⟩]
  have hA := (hψ0 ▸ hGi).hasFDerivAt.comp (K.chart j y).2 hψ
  have hB := hKf.hasFDerivAt.clm_apply hGj.hasFDerivAt
  rw [hGj0, hKf0, ContinuousLinearMap.map_zero, add_zero] at hB
  have hAB := (hB.congr_of_eventuallyEq hfun.symm).unique hA
  have hdet := congrArg ContinuousLinearMap.det hAB
  rw [continuousLinearMap_det_comp, continuousLinearMap_det_comp, ← hdetL, hψ0] at hdet
  have hor := K.orientation_compatible i j y ⟨hi, hj⟩
  rw [hφj] at hor
  rw [← hL] at hor
  have hji : K.sliceDetFDeriv j y * (K.transition i j y).det * (K.transition i j y).det = K.sliceDetFDeriv i y * (L.det * (K.transition i j y).det) := by
    unfold FibredBundleSection.sliceDetFDeriv; linear_combination (K.transition i j y).det * hdet
  have hκ : (K.transition i j y).det ≠ 0 := by
    intro h; rw [h, mul_zero] at hor; exact lt_irrefl _ hor
  have hsq : 0 < (K.transition i j y).det * (K.transition i j y).det := mul_self_pos.2 hκ
  have := congrArg SignType.sign hji
  rw [mul_assoc, sign_mul (K.sliceDetFDeriv j y), sign_mul (K.sliceDetFDeriv i y), sign_pos hsq, sign_pos hor] at this
  simpa using this.symm

theorem exists_mem_values_add_eq_zero_of_chart (M : K.Multisection) (i l : K.chartIndexType) (y : Y) (hi : y ∈ (K.chart i).source) (hl : y ∈ (K.chart l).source)
    (h : ∃ v ∈ M.values l y, K.localSection l y + v = 0) : ∃ v ∈ M.values i y, K.localSection i y + v = 0 := by
  obtain ⟨v, hv, h⟩ := h
  rw [M.values_eq_map_transition l i y ⟨hl, hi⟩, Multiset.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w, hw, eq_zero_of_mem_unitary_of_apply_eq_zero (K.transition_mem_unitary l i y ⟨hl, hi⟩) ?_⟩
  rw [map_add, ← K.localSection_eq_transition_apply l i y ⟨hl, hi⟩, h]

theorem isClosed_perturbedZeros (M : K.Multisection) : IsClosed M.perturbedZeros := by
  refine isClosed_of_closure_subset fun y₀ hy₀ => ?_
  have hy0i : y₀ ∈ (K.chart (K.chartIndexAt y₀)).source := (K.exists_mem_chart_source y₀).choose_spec
  set i := K.chartIndexAt y₀ with hidef
  obtain ⟨U, b, hU, hx0, hUt, hb, hσ⟩ := M.exists_smooth_branches i (K.chart i y₀) ((K.chart i).map_source hy0i)
  set W := (K.chart i).source ∩ (K.chart i) ⁻¹' U with hWdef
  have hW : IsOpen W := (K.chart i).isOpen_inter_preimage hU
  have hy0W : y₀ ∈ W := ⟨hy0i, hx0⟩
  have hσW : ∀ y ∈ W, M.values i y = Finset.univ.val.map fun a => b a (K.chart i y) := by
    intro y hy
    have := hσ (K.chart i y) hy.2
    rwa [(K.chart i).left_inv hy.1] at this
  let S : Fin M.branchCount → Set Y := fun a =>
    {y | y ∈ W ∧ K.time y ∈ Icc (0 : ℝ) 1 ∧ K.localSection i y + b a (K.chart i y) = 0}
  have hsub : W ∩ M.perturbedZeros ⊆ ⋃ a, S a := by
    rintro y ⟨hyW, hyt, hyz⟩
    obtain ⟨v, hv, hv0⟩ := exists_mem_values_add_eq_zero_of_chart K M i (K.chartIndexAt y) y hyW.1 (K.exists_mem_chart_source y).choose_spec hyz
    rw [hσW y hyW, Multiset.mem_map] at hv
    obtain ⟨a, -, rfl⟩ := hv
    exact mem_iUnion.2 ⟨a, hyW, hyt, hv0⟩
  have h1 : y₀ ∈ closure (W ∩ M.perturbedZeros) := hW.inter_closure ⟨hy0W, hy₀⟩
  have h2 := closure_mono hsub h1
  rw [closure_iUnion_of_finite] at h2
  obtain ⟨a, ha⟩ := mem_iUnion.1 h2
  let g : Y → ℝ × StandardInnerSpace r := fun y => (K.time y, K.localSection i y + b a (K.chart i y))
  have hg : ContinuousAt g y₀ := by
    refine (continuous_time K).continuousAt.prodMk ?_
    refine ((continuousOn_localSection K i).continuousAt ((K.chart i).open_source.mem_nhds hy0i)).add ?_
    exact ((hb a).continuousOn.continuousAt (hU.mem_nhds hx0)).comp ((K.chart i).continuousAt hy0i)
  have hcl : IsClosed (Icc (0 : ℝ) 1 ×ˢ ({0} : Set (StandardInnerSpace r))) := isClosed_Icc.prod isClosed_singleton
  have h3 : g y₀ ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set (StandardInnerSpace r)) := by
    refine closure_minimal ?_ hcl (mem_closure_image hg ha)
    rintro _ ⟨y, ⟨-, hyt, hy0⟩, rfl⟩
    exact ⟨hyt, hy0⟩
  refine ⟨h3.1, b a (K.chart i y₀), ?_, h3.2⟩
  rw [hσW y₀ hy0W, Multiset.mem_map]
  exact ⟨a, Finset.mem_univ_val _, rfl⟩

end LocalSectionSign

theorem chartIndependentSignAndContinuity_holds : ChartIndependentSignAndContinuity := by
  intro r Y _ K
  refine ⟨LocalSectionSign.continuous_time K, LocalSectionSign.continuous_norm_localSection_chartIndex K, fun i y hy => ?_, fun i j y hy h0 =>
    LocalSectionSign.sign_sliceDetFDeriv_eq_of_localSection_eq_zero K i j y hy.1 hy.2 h0, LocalSectionSign.isClosed_perturbedZeros K⟩
  exact ⟨LocalSectionSign.transition_self_apply K i y hy, LocalSectionSign.norm_localSection_eq K i _ y hy (K.exists_mem_chart_source y).choose_spec⟩

instance instFactChartIndependentSignAndContinuity : Fact ChartIndependentSignAndContinuity := ⟨chartIndependentSignAndContinuity_holds⟩

end MonopoleEquations
