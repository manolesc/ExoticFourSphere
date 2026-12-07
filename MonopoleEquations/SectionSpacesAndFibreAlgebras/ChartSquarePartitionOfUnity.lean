import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartTransitionSmoothness
open scoped Topology ContDiff Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace ChartSquarePartitionOfUnity

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X) (f : SmoothPartitionOfUnity (Fin 𝒜.numCharts) (𝓡 4) X univ)

def sumSq (p : X) : ℝ := ∑ a, (f a p) ^ 2

theorem sumSq_pos (p : X) : 0 < sumSq 𝒜 f p := by
  obtain ⟨i, hi⟩ := f.exists_pos_of_mem (mem_univ p)
  calc (0 : ℝ) < (f i p) ^ 2 := by positivity
    _ ≤ _ := Finset.single_le_sum (f := fun a => (f a p) ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ i)

theorem contMDiff_sumSq : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (sumSq 𝒜 f) :=
  ContMDiff.sum (fun a _ => (f a).contMDiff.pow 2)

def normalized (a : Fin 𝒜.numCharts) (p : X) : ℝ := f a p * (√(sumSq 𝒜 f p))⁻¹

theorem contMDiff_normalized (a : Fin 𝒜.numCharts) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (normalized 𝒜 f a) := by
  intro p
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (√t)⁻¹) (sumSq 𝒜 f p) :=
    (Real.contDiffAt_sqrt (sumSq_pos 𝒜 f p).ne').inv (Real.sqrt_pos.2 (sumSq_pos 𝒜 f p)).ne'
  have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (fun q => (√(sumSq 𝒜 f q))⁻¹) p :=
    (contMDiffAt_iff_contDiffAt.2 h1).comp p (contMDiff_sumSq 𝒜 f p)
  exact ((f a).contMDiff p).mul h2

theorem sum_normalized_sq (p : X) : ∑ a, (normalized 𝒜 f a p) ^ 2 = 1 := by
  have hS := sumSq_pos 𝒜 f p
  simp only [normalized, mul_pow, inv_pow, Real.sq_sqrt hS.le]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hS.ne'

theorem normalized_eq_zero_of_eq_zero (a : Fin 𝒜.numCharts) (p : X) (h : f a p = 0) : normalized 𝒜 f a p = 0 := by
  simp [normalized, h]

def chartCutoff (a : Fin 𝒜.numCharts) : RealFourSpace → ℝ := (𝒜.chartTarget a).indicator (normalized 𝒜 f a ∘ (𝒜.chart a).symm)

def chartSupportImage (a : Fin 𝒜.numCharts) : Set RealFourSpace := 𝒜.chart a '' tsupport (f a)

variable {𝒜 f} (hf : f.IsSubordinate (fun a => (𝒜.chart a).source))
include hf

theorem isCompact_chartSupportImage (a : Fin 𝒜.numCharts) : IsCompact (chartSupportImage 𝒜 f a) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn ((𝒜.chart a).continuousOn.mono (hf a))

theorem chartSupportImage_subset_chartTarget (a : Fin 𝒜.numCharts) : chartSupportImage 𝒜 f a ⊆ 𝒜.chartTarget a := by
  rintro _ ⟨p, hp, rfl⟩
  exact (𝒜.chart a).map_source (hf a hp)

theorem support_chartCutoff_subset (a : Fin 𝒜.numCharts) : Function.support (chartCutoff 𝒜 f a) ⊆ chartSupportImage 𝒜 f a := by
  intro x hx
  have hxU : x ∈ 𝒜.chartTarget a := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  rw [Function.mem_support, chartCutoff, indicator_of_mem hxU] at hx
  refine ⟨(𝒜.chart a).symm x, subset_tsupport _ ?_, (𝒜.chart a).right_inv hxU⟩
  intro h0
  exact hx (normalized_eq_zero_of_eq_zero 𝒜 f a _ h0)

theorem tsupport_chartCutoff_subset (a : Fin 𝒜.numCharts) : tsupport (chartCutoff 𝒜 f a) ⊆ chartSupportImage 𝒜 f a :=
  closure_minimal (support_chartCutoff_subset hf a) (isCompact_chartSupportImage hf a).isClosed

theorem contDiff_chartCutoff (a : Fin 𝒜.numCharts) : ContDiff ℝ ∞ (chartCutoff 𝒜 f a) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have hev : chartCutoff 𝒜 f a =ᶠ[𝓝 x] (normalized 𝒜 f a ∘ (𝒜.chart a).symm) := by
      filter_upwards [(𝒜.chart a).open_target.mem_nhds hx] with y hy
      exact indicator_of_mem hy _
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (𝒜.chart a).symm x :=
      (contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)).contMDiffAt
        ((𝒜.chart a).open_target.mem_nhds hx)
    have h2 := ((contMDiff_normalized 𝒜 f a) _).comp x h1
    exact (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq hev
  · have hx' : x ∉ tsupport (chartCutoff 𝒜 f a) := fun h => hx (chartSupportImage_subset_chartTarget hf a (tsupport_chartCutoff_subset hf a h))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hx')

theorem extendByZero_chartCutoff_eq (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget b) :
    (TransitionCocycle.trivial 𝒜 ℝ).extendByZero a (chartCutoff 𝒜 f a) b x = normalized 𝒜 f a ((𝒜.chart b).symm x) := by
  unfold TransitionCocycle.extendByZero
  split_ifs with h
  · have hm : 𝒜.transition b a x ∈ 𝒜.chartTarget a := (mapsTo_transition 𝒜 b a h).1
    simp only [TransitionCocycle.trivial, one_apply_eq_self]
    rw [chartCutoff, indicator_of_mem hm, Function.comp_apply, FiniteAtlas.transition, Function.comp_apply,
      (𝒜.chart a).left_inv h.2]
  · have h1 : (𝒜.chart b).symm x ∉ (𝒜.chart a).source := fun h' => h ⟨hx, h'⟩
    have h2 : f a ((𝒜.chart b).symm x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h'' => h1 (hf a h''))
    rw [normalized_eq_zero_of_eq_zero 𝒜 f a _ h2]

theorem isSquarePartitionOfUnity_chartCutoff : IsSquarePartitionOfUnity 𝒜 (chartCutoff 𝒜 f) where
  contDiff := contDiff_chartCutoff hf
  hasCompactSupport a := (isCompact_chartSupportImage hf a).of_isClosed_subset (isClosed_tsupport _) (tsupport_chartCutoff_subset hf a)
  tsupport_subset a := (tsupport_chartCutoff_subset hf a).trans (chartSupportImage_subset_chartTarget hf a)
  sum_sq_eq_one b x hx := by
    simp_rw [extendByZero_chartCutoff_eq hf _ b x hx]
    exact sum_normalized_sq 𝒜 f _

end ChartSquarePartitionOfUnity
end MonopoleEquations
