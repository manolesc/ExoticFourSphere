import MonopoleEquations.BubbleTreeModels.ComplementBundleCharts
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.ChartDeterminantStabilization

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : ℕ}

def timeProdEquiv (e : (StandardInnerSpace r × G) ≃L[ℝ] StandardInnerSpace L) : ((ℝ × StandardInnerSpace r) × G) ≃L[ℝ] (ℝ × StandardInnerSpace L) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ (StandardInnerSpace r) G).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e)

theorem timeProdEquiv_apply (e : (StandardInnerSpace r × G) ≃L[ℝ] StandardInnerSpace L) (z : (ℝ × StandardInnerSpace r) × G) :
    timeProdEquiv e z = (z.1.1, e (z.1.2, z.2)) := rfl

theorem timeProdEquiv_symm_apply (e : (StandardInnerSpace r × G) ≃L[ℝ] StandardInnerSpace L) (t : ℝ) (u : StandardInnerSpace L) :
    (timeProdEquiv e).symm (t, u) = ((t, (e.symm u).1), (e.symm u).2) := rfl

theorem mem_chart_chartIndex_source (K : FibredBundleSection r Y) (y : Y) : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec

theorem det_transition_mul_det_transition_swap_eq_one (hB : ChartIndependentSignAndContinuity) (i j : K.chartIndexType) {y : Y} (hy : y ∈ (K.chart i).source ∩ (K.chart j).source) :
    (K.transition i j y).det * (K.transition j i y).det = 1 := by
  rw [← det_comp]
  have : K.transition i j y ∘L K.transition j i y = 1 := by
    rw [← ((hB r Y K).2.2.1 i y hy.1).1, ← K.transition_mul_transition i j i y ⟨hy, hy.1⟩]; rfl
  rw [this]; simp [ContinuousLinearMap.det]

namespace EmbeddingIntoTrivial
variable (S : EmbeddingIntoTrivial K G)

def stabilizedSection (p : S.ComplementTotalSpace) : StandardInnerSpace r × G :=
  (p.1.2.1, p.1.2.2 + S.embedding (K.chartIndexAt p.1.1) p.1.1 (K.localSection (K.chartIndexAt p.1.1) p.1.1))

def stabilizedSectionInChart (i : K.chartIndexType) (z : (ℝ × StandardInnerSpace r) × G) : StandardInnerSpace r × G :=
  (-S.leftInverse i ((K.chart i).symm z.1) z.2,
    z.2 - S.embedding i ((K.chart i).symm z.1) (S.leftInverse i ((K.chart i).symm z.1) z.2) +
      S.embedding i ((K.chart i).symm z.1) (K.localSection i ((K.chart i).symm z.1)))

theorem stabilizedSection_complementChart_symm_eq (p0 : S.ComplementTotalSpace) (i : K.chartIndexType) {z : (ℝ × StandardInnerSpace r) × G} (hz : z ∈ S.chartRegion i ×ˢ (univ : Set G)) :
    S.stabilizedSection ((S.complementChart p0 i).symm z) = S.stabilizedSectionInChart i z := by
  have hi := (K.chart i).map_target hz.1.1
  unfold stabilizedSection
  rw [S.complementChart_symm_fst_eq_chartInvFun p0 i hz]
  simp only [chartInvFun, stabilizedSectionInChart]
  rw [K.localSection_eq_transition_apply _ i _ ⟨mem_chart_chartIndex_source K _, hi⟩, ← S.embedding_transition i _ _ ⟨hi, mem_chart_chartIndex_source K _⟩]

theorem contDiffOn_stabilizedSectionInChart (i : K.chartIndexType) : ContDiffOn ℝ ∞ (S.stabilizedSectionInChart i) (S.chartRegion i ×ˢ univ) :=
  (S.contDiffOn_leftInverse_chart_symm i).neg.prodMk ((contDiff_snd.contDiffOn.sub ((S.contDiffOn_embedding_chart_symm i).clm_apply (S.contDiffOn_leftInverse_chart_symm i))).add
    ((S.contDiffOn_embedding_chart_symm i).clm_apply ((K.contDiffOn_localSection i).comp contDiff_fst.contDiffOn fun _ h => h.1.1)))

variable [FiniteDimensional ℝ G] (hB : ChartIndependentSignAndContinuity) (e : (StandardInnerSpace r × G) ≃L[ℝ] StandardInnerSpace L) (p0 : S.ComplementTotalSpace)

def stabilizedChart (i : K.chartIndexType) : OpenPartialHomeomorph S.ComplementTotalSpace (ℝ × StandardInnerSpace L) :=
  (S.complementChart p0 i).transHomeomorph (timeProdEquiv e).toHomeomorph

omit [FiniteDimensional ℝ G] in
theorem stabilizedChart_target_inter_preimage_source_eq (i j : K.chartIndexType) : (S.stabilizedChart e p0 j).target ∩ (S.stabilizedChart e p0 j).symm ⁻¹' (S.stabilizedChart e p0 i).source =
    (timeProdEquiv e).symm ⁻¹' (S.transitionDomain i j ×ˢ univ) := by
  rw [← S.complementChart_target_inter_preimage_source_eq p0 i j]; rfl

omit [FiniteDimensional ℝ G] in
theorem stabilizedChart_comp_symm_eq (i j : K.chartIndexType) {x : ℝ × StandardInnerSpace L} (hx : x ∈ (timeProdEquiv e).symm ⁻¹' (S.transitionDomain i j ×ˢ univ)) :
    (S.stabilizedChart e p0 i ∘ (S.stabilizedChart e p0 j).symm) x = (timeProdEquiv e ∘ S.chartTransition i j ∘ (timeProdEquiv e).symm) x := by
  simp only [Function.comp]
  rw [← S.complementChart_comp_symm_eq_chartTransition p0 i j hx]; rfl

def stabilizedBundleSection : FibredBundleSection L S.ComplementTotalSpace where
  chartIndexType := K.chartIndexType
  chart := S.stabilizedChart e p0
  exists_mem_chart_source p := K.exists_mem_chart_source p.1.1
  time p := K.time p.1.1
  chart_fst_eq_time i p hp := K.chart_fst_eq_time i p.1.1 hp
  contDiffOn_chart_trans i j := by
    rw [stabilizedChart_target_inter_preimage_source_eq]
    exact ((timeProdEquiv e).contDiff.comp_contDiffOn ((S.contDiffOn_chartTransition i j).comp (timeProdEquiv e).symm.contDiff.contDiffOn
      fun _ h => h)).congr fun x hx => S.stabilizedChart_comp_symm_eq e p0 i j hx
  transition _ _ _ := 1
  transition_mem_unitary _ _ _ _ := one_mem _
  contDiffOn_transition _ _ := contDiffOn_const
  transition_mul_transition _ _ _ _ _ := mul_one _
  orientation_compatible i j p hp := by
    have hp1 : p.1.1 ∈ (K.chart i).source := hp.1
    have hp2 : p.1.1 ∈ (K.chart j).source := hp.2
    have hx : S.stabilizedChart e p0 j p ∈ (timeProdEquiv e).symm ⁻¹' (S.transitionDomain i j ×ˢ univ) := by
      rw [← S.stabilizedChart_target_inter_preimage_source_eq e p0]
      refine ⟨(S.stabilizedChart e p0 j).map_source hp.2, ?_⟩
      rw [mem_preimage, (S.stabilizedChart e p0 j).left_inv hp.2]; exact hp.1
    have ho : IsOpen ((timeProdEquiv e).symm ⁻¹' (S.transitionDomain i j ×ˢ (univ : Set G))) :=
      ((S.isOpen_transitionDomain i j).prod isOpen_univ).preimage (timeProdEquiv e).symm.continuous
    have h1 : (S.stabilizedChart e p0 i ∘ (S.stabilizedChart e p0 j).symm) =ᶠ[𝓝 (S.stabilizedChart e p0 j p)]
        (timeProdEquiv e ∘ S.chartTransition i j ∘ (timeProdEquiv e).symm) :=
      eventually_of_mem (ho.mem_nhds hx) fun x hx => S.stabilizedChart_comp_symm_eq e p0 i j hx
    rw [h1.fderiv_eq, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
      det_conj, S.det_fderiv_chartTransition i j hx]
    have h2 : ((timeProdEquiv e).symm (S.stabilizedChart e p0 j p)).1 = K.chart j p.1.1 := by
      change ((timeProdEquiv e).symm (timeProdEquiv e (S.complementChart p0 j p))).1 = _
      rw [ContinuousLinearEquiv.symm_apply_apply]; rfl
    rw [h2, (K.chart j).left_inv hp2]
    have h3 := K.orientation_compatible i j _ ⟨hp1, hp2⟩
    have h4 := det_transition_mul_det_transition_swap_eq_one hB i j ⟨hp1, hp2⟩
    have h5 : (1 : StandardInnerSpaceEnd L).det = 1 := by simp [ContinuousLinearMap.det]
    rw [h5, mul_one]
    generalize (fderiv ℝ (K.chart i ∘ (K.chart j).symm) (K.chart j p.1.1)).det = a at *
    generalize (K.transition i j p.1.1).det = b at *
    generalize (K.transition j i p.1.1).det = c at *
    have hc : c ≠ 0 := by rintro rfl; simp at h4
    have : a * c = a * b * c ^ 2 := by linear_combination (-a * c) * h4
    rw [this]; positivity
  localSection _ p := e (S.stabilizedSection p)
  contDiffOn_localSection i :=
    (e.contDiff.comp_contDiffOn ((S.contDiffOn_stabilizedSectionInChart i).comp (timeProdEquiv e).symm.contDiff.contDiffOn
      fun _ h => h)).congr fun x hx => by
        simp only [Function.comp]
        rw [← S.stabilizedSection_complementChart_symm_eq p0 i hx]; rfl
  localSection_eq_transition_apply _ _ _ _ := rfl

omit [FiniteDimensional ℝ G] in
theorem stabilizedSection_add_embedding_eq_zero_iff (p : S.ComplementTotalSpace) (v : StandardInnerSpace r) :
    e (S.stabilizedSection p) + e (0, S.embedding (K.chartIndexAt p.1.1) p.1.1 v) = 0 ↔
      K.localSection (K.chartIndexAt p.1.1) p.1.1 + v = 0 ∧ p.1.2 = 0 := by
  rw [← map_add, map_eq_zero_iff _ e.injective]
  simp only [stabilizedSection, Prod.mk_add_mk, add_zero, add_assoc, ← map_add, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := congrArg (S.leftInverse (K.chartIndexAt p.1.1) p.1.1) h2
    rw [map_add, p.2.2 _ (mem_chart_chartIndex_source K _), S.leftInverse_embedding _ _ (mem_chart_chartIndex_source K _) p.2.1, zero_add, map_zero] at h3
    rw [h3, map_zero, add_zero] at h2
    exact ⟨h3, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

theorem sliceDetFDeriv_stabilizedBundleSection_eq (i : K.chartIndexType) (p : S.ComplementTotalSpace) (hp : p.1.1 ∈ (K.chart i).source) (hs : K.localSection i p.1.1 = 0)
    (h0 : p.1.2 = 0) : (S.stabilizedBundleSection hB e p0).sliceDetFDeriv i p = K.sliceDetFDeriv i p.1.1 := by
  set y := p.1.1 with hy
  set a := K.time y
  set u := (K.chart i y).2
  have hau : (a, u) = K.chart i y := Prod.ext (K.chart_fst_eq_time i y hp).symm rfl
  have hU : (a, u) ∈ S.chartRegion i := by
    rw [hau]; exact ((S.complementChart p0 i).map_source hp).1
  have hyy : (K.chart i).symm (a, u) = y := by rw [hau, (K.chart i).left_inv hp]
  have hpt : (S.stabilizedChart e p0 i p).2 = e (u, 0) := by
    change e (u, p.1.2.2 - S.embedding i y p.1.2.1) = _
    simp [h0]
  let F : StandardInnerSpace r × G → StandardInnerSpace r × G := fun w => S.stabilizedSectionInChart i ((a, w.1), w.2)
  have hn := (S.isOpen_chartRegion i).mem_nhds hU
  have h1 : (fun u' => e (S.stabilizedSection ((S.stabilizedChart e p0 i).symm (a, u')))) =ᶠ[𝓝 (e (u, 0))] e ∘ F ∘ e.symm := by
    have hc : ContinuousAt (fun u' : StandardInnerSpace L => (a, (e.symm u').1)) (e (u, 0)) := by fun_prop
    have : S.chartRegion i ∈ 𝓝 ((fun u' : StandardInnerSpace L => (a, (e.symm u').1)) (e (u, 0))) := by simpa using hn
    filter_upwards [hc this] with u' hu'
    simp only [Function.comp, F]
    rw [← S.stabilizedSection_complementChart_symm_eq p0 i (z := ((a, (e.symm u').1), (e.symm u').2)) ⟨hu', trivial⟩]; rfl
  change (fderiv ℝ (fun u' => e (S.stabilizedSection ((S.stabilizedChart e p0 i).symm (a, u')))) (S.stabilizedChart e p0 i p).2).det = _
  rw [hpt, h1.fderiv_eq, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    det_conj, ContinuousLinearEquiv.symm_apply_apply]
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ × StandardInnerSpace r → E),
      ContDiffOn ℝ ∞ f (S.chartRegion i) → HasFDerivAt (fun w : StandardInnerSpace r × G => f (a, w.1))
        (fderiv ℝ (fun v => f (a, v)) u ∘L ContinuousLinearMap.fst ℝ _ _) (u, 0) := by
    intro E _ _ f hf
    have : DifferentiableAt ℝ (fun v => f (a, v)) u :=
      ((hf.contDiffAt hn).differentiableAt (by simp)).comp u (by fun_prop)
    exact HasFDerivAt.comp (f := Prod.fst) (g := fun v => f (a, v)) ((u, 0) : StandardInnerSpace r × G)
      this.hasFDerivAt hasFDerivAt_fst
  have hJ := key _ ((S.contDiffOn_embedding i).mono fun _ h => h.1)
  have hQ := (key _ (S.contDiffOn_leftInverse_chart i)).clm_apply hasFDerivAt_snd
  have hS := key _ ((K.contDiffOn_localSection i).mono fun _ h => h.1)
  have hF : HasFDerivAt F _ (u, 0) :=
    hQ.neg.prodMk ((hasFDerivAt_snd.sub (hJ.clm_apply hQ)).add (hJ.clm_apply hS))
  rw [hF.fderiv]
  refine det_block_embedding_eq (S.embedding i y) (S.leftInverse i y) (S.leftInverse_embedding i y hp p.2.1) _ _ fun b c => ?_
  simp [hyy, hs]
  rfl

def stabilizedMultisection (M : K.Multisection) : (S.stabilizedBundleSection hB e p0).Multisection where
  branchCount := M.branchCount
  branchCount_pos := M.branchCount_pos
  values _ p := (M.values (K.chartIndexAt p.1.1) p.1.1).map fun v => e (0, S.embedding (K.chartIndexAt p.1.1) p.1.1 v)
  values_eq_map_transition _ _ p _ := (Multiset.map_id _).symm
  exists_smooth_branches i x₀ hx₀ := by
    have hx : (timeProdEquiv e).symm x₀ ∈ S.chartRegion i ×ˢ (univ : Set G) := hx₀
    obtain ⟨U, b, h1, h2, h3, h4, h5⟩ := M.exists_smooth_branches i _ hx.1.1
    refine ⟨(timeProdEquiv e).symm ⁻¹' ((U ∩ S.chartRegion i) ×ˢ univ),
      fun j x => e (0, S.embedding i ((K.chart i).symm ((timeProdEquiv e).symm x).1) (b j ((timeProdEquiv e).symm x).1)),
      ((h1.inter (S.isOpen_chartRegion i)).prod isOpen_univ).preimage (timeProdEquiv e).symm.continuous,
      ⟨⟨h2, hx.1⟩, trivial⟩, fun x hx => ⟨hx.1.2, trivial⟩, fun j => ?_, fun x hx => ?_⟩
    · have hf : ContDiff ℝ ∞ fun x => ((timeProdEquiv e).symm x).1 := contDiff_fst.comp (timeProdEquiv e).symm.contDiff
      exact e.contDiff.comp_contDiffOn (contDiffOn_const.prodMk
        (((S.contDiffOn_embedding i).comp hf.contDiffOn fun _ h => h.1.2.1).clm_apply
          ((h4 j).comp hf.contDiffOn fun _ h => h.1.1)))
    · have h6 : (((S.stabilizedBundleSection hB e p0).chart i).symm x).1.1 = (K.chart i).symm ((timeProdEquiv e).symm x).1 :=
        congrArg Prod.fst (S.complementChart_symm_fst_eq_chartInvFun p0 i (z := (timeProdEquiv e).symm x) ⟨hx.1.2, trivial⟩)
      have hi := (K.chart i).map_target hx.1.2.1
      rw [h6, M.values_eq_map_transition _ i _ ⟨mem_chart_chartIndex_source K _, hi⟩, h5 _ hx.1.1, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ => ?_
      simp only [Function.comp]
      rw [← S.embedding_transition i _ _ ⟨hi, mem_chart_chartIndex_source K _⟩]

end EmbeddingIntoTrivial
end MonopoleEquations.ChartDeterminantStabilization
