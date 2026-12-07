import MonopoleEquations.BubbleTreeModels.SliceProductCharts
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection r Y) (a : ℝ)

theorem det_fderiv_sliceProdChart_trans_eq (q0 : TimeSlice K a) (i j : K.chartIndexType) (p : TimeSlice K a × ℝ)
    (hp : p ∈ (sliceProdChart K a q0 i).source ∩ (sliceProdChart K a q0 j).source) :
    (fderiv ℝ (sliceProdChart K a q0 i ∘ (sliceProdChart K a q0 j).symm) (sliceProdChart K a q0 j p)).det =
    (fderiv ℝ (K.chart i ∘ (K.chart j).symm) (K.chart j p.1.1)).det := by
  have hp1 : p.1.1 ∈ (K.chart i).source := hp.1
  have hp2 : p.1.1 ∈ (K.chart j).source := hp.2
  set T := K.chart i ∘ (K.chart j).symm with hT
  set u0 := (K.chart j p.1.1).2
  have hy : K.chart j p.1.1 = (a, u0) := chart_eq_mk_of_time_eq K a j hp2 (time_val_timeSlice K a p.1)
  set Ω := (K.chart j).target ∩ (K.chart j).symm ⁻¹' (K.chart i).source with hΩdef
  have hΩ : IsOpen Ω := (K.chart j).isOpen_inter_preimage_symm (K.chart i).open_source
  have hx0 : (a, u0) ∈ Ω := by
    rw [← hy]
    exact ⟨(K.chart j).map_source hp2, by simp only [mem_preimage]; rw [(K.chart j).left_inv hp2]; exact hp1⟩
  have hTd : DifferentiableAt ℝ T (a, u0) :=
    ((K.contDiffOn_chart_trans i j).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hx0)
  have hfst : ∀ x ∈ Ω, (T x).1 = x.1 := by
    intro x hx
    have hz : (K.chart j).symm x ∈ (K.chart j).source := (K.chart j).map_target hx.1
    simp only [hT, Function.comp]
    rw [K.chart_fst_eq_time i _ hx.2, ← K.chart_fst_eq_time j _ hz, (K.chart j).right_inv hx.1]
  let g2 : ℝ × StandardInnerSpace r → ℝ × StandardInnerSpace r := fun x => (x.1, (T (a, x.2)).2)
  have hx0' : sliceProdChart K a q0 j p = (p.2, u0) := rfl
  have heq : sliceProdChart K a q0 i ∘ (sliceProdChart K a q0 j).symm =ᶠ[𝓝 (p.2, u0)] g2 := by
    have ho : IsOpen ((sliceProdChart K a q0 j).target ∩ (sliceProdChart K a q0 j).symm ⁻¹' (sliceProdChart K a q0 i).source) :=
      (sliceProdChart K a q0 j).isOpen_inter_preimage_symm (sliceProdChart K a q0 i).open_source
    have hm := (mem_sliceProdChart_transition_domain_iff K a q0 i j (p.2, u0)).2 hx0
    exact eventually_of_mem (ho.mem_nhds hm) fun x hx => sliceProdChart_trans_apply K a q0 i j hx
  have hg2d : DifferentiableAt ℝ g2 (p.2, u0) := by
    have h1 : DifferentiableAt ℝ (fun x : ℝ × StandardInnerSpace r => (a, x.2)) (p.2, u0) := by fun_prop
    have h2 : DifferentiableAt ℝ (T ∘ fun x : ℝ × StandardInnerSpace r => (a, x.2)) (p.2, u0) :=
      DifferentiableAt.comp (g := T) (p.2, u0) hTd h1
    exact differentiableAt_fst.prodMk (differentiableAt_snd.comp _ h2)
  rw [hx0', heq.fderiv_eq, det_fderiv_eq_det_fderiv_slice_of_fst_eq g2 _ _ hg2d (Eventually.of_forall fun x => rfl), hy,
    det_fderiv_eq_det_fderiv_slice_of_fst_eq T _ _ hTd (eventually_of_mem (hΩ.mem_nhds hx0) hfst)]

variable {K} (σ σ' : K.chartIndexType → Y → StandardInnerSpace r)

def interpolatedSection (τ : ℝ) (i : K.chartIndexType) (y : Y) : StandardInnerSpace r := (1 - τ) • σ i y + τ • σ' i y

theorem isCompactSupportSection_interpolatedSection (hσ : K.IsCompactSupportSection σ) (hσ' : K.IsCompactSupportSection σ') (τ : ℝ) : K.IsCompactSupportSection (interpolatedSection σ σ' τ) where
  isSmoothFamily i := (((contDiffOn_const (c := 1 - τ)).smul (hσ.isSmoothFamily i)).add
    ((contDiffOn_const (c := τ)).smul (hσ'.isSmoothFamily i))).congr fun x _ => rfl
  eq_transition_apply i j y hy := by simp [interpolatedSection, hσ.eq_transition_apply i j y hy, hσ'.eq_transition_apply i j y hy]
  exists_isCompact_forall_eq_zero := by
    obtain ⟨C, hC, h⟩ := hσ.exists_isCompact_forall_eq_zero
    obtain ⟨C', hC', h'⟩ := hσ'.exists_isCompact_forall_eq_zero
    exact ⟨C ∪ C', hC.union hC', fun i y hy hn => by
      simp [interpolatedSection, h i y hy (fun h => hn (Or.inl h)), h' i y hy (fun h => hn (Or.inr h))]⟩

theorem perturb_congr {σ₁ σ₂ : K.chartIndexType → Y → StandardInnerSpace r} (h₁ : K.IsCompactSupportSection σ₁) (h₂ : K.IsCompactSupportSection σ₂) (e : σ₁ = σ₂) :
    K.perturb σ₁ h₁ = K.perturb σ₂ h₂ := by subst e; rfl

variable (K)

def sliceHomotopy (q0 : TimeSlice K a) (hσ : K.IsCompactSupportSection σ) (hσ' : K.IsCompactSupportSection σ') : FibredBundleSection r (TimeSlice K a × ℝ) where
  chartIndexType := K.chartIndexType
  chart := sliceProdChart K a q0
  exists_mem_chart_source p := K.exists_mem_chart_source p.1.1
  time p := p.2
  chart_fst_eq_time _ _ _ := rfl
  contDiffOn_chart_trans i j := by
    refine ContDiffOn.congr ?_ fun x hx => sliceProdChart_trans_apply K a q0 i j hx
    refine contDiffOn_fst.prodMk (contDiff_snd.comp_contDiffOn ((K.contDiffOn_chart_trans i j).comp
      (contDiff_const_prodMk_snd a).contDiffOn fun x hx => (mem_sliceProdChart_transition_domain_iff K a q0 i j x).1 hx))
  transition i j p := K.transition i j p.1.1
  transition_mem_unitary i j p hp := K.transition_mem_unitary i j p.1.1 hp
  contDiffOn_transition i j := by
    refine ((K.contDiffOn_transition i j).comp (contDiff_const_prodMk_snd a).contDiffOn fun x hx => ?_).congr fun x hx => ?_
    · exact (mem_sliceProdChart_transition_domain_iff K a q0 i j x).1 hx
    · show K.transition i j (sliceChartInv K a q0 j x).1 = K.transition i j ((K.chart j).symm (a, x.2))
      rw [sliceChartInv_coe_of_mem_target K a q0 j hx.1]
  transition_mul_transition i j l p hp := K.transition_mul_transition i j l p.1.1 hp
  orientation_compatible i j p hp := by
    rw [det_fderiv_sliceProdChart_trans_eq K a q0 i j p hp]; exact K.orientation_compatible i j p.1.1 hp
  localSection i p := K.localSection i p.1.1 + interpolatedSection σ σ' p.2 i p.1.1
  contDiffOn_localSection i := by
    have h1 : ∀ f : Y → StandardInnerSpace r, ContDiffOn ℝ ∞ (f ∘ (K.chart i).symm) (K.chart i).target →
        ContDiffOn ℝ ∞ (fun x : ℝ × StandardInnerSpace r => f ((K.chart i).symm (a, x.2))) (sliceChartTarget K a i) :=
      fun f hf => hf.comp (contDiff_const_prodMk_snd a).contDiffOn fun x hx => hx
    refine (((h1 _ (K.contDiffOn_localSection i)).add ((((contDiffOn_const (c := (1 : ℝ))).sub contDiffOn_fst).smul
      (h1 _ (hσ.isSmoothFamily i))).add (contDiffOn_fst.smul (h1 _ (hσ'.isSmoothFamily i)))))).congr fun x hx => ?_
    show K.localSection i (sliceChartInv K a q0 i x).1 + interpolatedSection σ σ' x.1 i (sliceChartInv K a q0 i x).1 = _
    rw [sliceChartInv_coe_of_mem_target K a q0 i hx]; rfl
  localSection_eq_transition_apply i j p hp := by
    simp [interpolatedSection, K.localSection_eq_transition_apply i j p.1.1 hp, hσ.eq_transition_apply i j p.1.1 hp, hσ'.eq_transition_apply i j p.1.1 hp]

end MonopoleEquations.SignedZeroCountHomotopy
