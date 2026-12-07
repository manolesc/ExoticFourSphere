import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.SectionSpacesAndFibreAlgebras.MixedPartialDerivatives
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionAndBilinearPaths

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

def jointFun (F : ℝ → 𝒜.LocalFamily L) (a : Fin 𝒜.numCharts) : ℝ × RealFourSpace → L := fun z => F z.1 a z.2
def IsJointlySmooth (F : ℝ → 𝒜.LocalFamily L) : Prop := ∀ a, ContDiffOn ℝ ∞ (jointFun F a) (univ ×ˢ 𝒜.chartTarget a)
def timeDeriv (F : ℝ → 𝒜.LocalFamily L) : ℝ → 𝒜.LocalFamily L := fun t a y => derivFst (jointFun F a) (t, y)
noncomputable def iteratedTimeDeriv (F : ℝ → 𝒜.LocalFamily L) : ℕ → ℝ → 𝒜.LocalFamily L
  | 0 => F
  | n + 1 => timeDeriv (iteratedTimeDeriv F n)

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem IsJointlySmooth.isJointlySmooth_timeDeriv {F : ℝ → 𝒜.LocalFamily L} (h : IsJointlySmooth F) : IsJointlySmooth (timeDeriv F) := fun a => contDiffOn_derivFst (h a) (isOpen_chartTarget a)

theorem IsJointlySmooth.iterate_timeDeriv {F : ℝ → 𝒜.LocalFamily L} (h : IsJointlySmooth F) (n : ℕ) : IsJointlySmooth (iteratedTimeDeriv F n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.isJointlySmooth_timeDeriv

theorem IsJointlySmooth.hasDerivAt {F : ℝ → 𝒜.LocalFamily L} (h : IsJointlySmooth F) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a)
    (t : ℝ) : HasDerivAt (fun s => F s a y) (timeDeriv F t a y) t :=
  hasDerivAt_derivFst (differentiableAt_of_contDiffOn_prod (h a) (isOpen_chartTarget a) (p := (t, y)) hy)

theorem IsJointlySmooth.contDiffOn_timeSlice {F : ℝ → 𝒜.LocalFamily L} (h : IsJointlySmooth F) (t : ℝ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (F t a) (𝒜.chartTarget a) :=
  (h a).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => mem_univ_prod (p := (t, y)) hy

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b := by
  show 𝒜.chart b ((𝒜.chart a).symm x) ∈ (𝒜.chart b).target
  exact (𝒜.chart b).map_source hx.2

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {W'' : Type} [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem contDiffOn_of_mem_smoothSections (u : κ.smoothSections) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) := u.2.1.1 a
theorem apply_eq_zero_of_notMem_chartTarget (u : κ.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∉ 𝒜.chartTarget a) : u.1 a x = 0 := u.2.2 a x hx

def chartIndicator (F : ℝ → 𝒜.LocalFamily W) (t : ℝ) : 𝒜.LocalFamily W := fun a => (𝒜.chartTarget a).indicator (F t a)
def IsSectionAtEachTime (κ : TransitionCocycle 𝒜 W) (F : ℝ → 𝒜.LocalFamily W) : Prop := ∀ t, κ.IsSection (chartIndicator F t)

theorem chartIndicator_mem_smoothSections {F : ℝ → 𝒜.LocalFamily W} (hJ : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) (t : ℝ) : chartIndicator F t ∈ κ.smoothSections := by
  refine ⟨⟨fun a => (hJ.contDiffOn_timeSlice t a).congr fun x hx => ?_, hg t⟩, fun a x hx => ?_⟩
  · simp [chartIndicator, Set.indicator_apply, hx]
  · simp [chartIndicator, Set.indicator_apply, hx]

def sectionPath {F : ℝ → 𝒜.LocalFamily W} (hJ : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) (t : ℝ) : κ.smoothSections := ⟨chartIndicator F t, chartIndicator_mem_smoothSections hJ hg t⟩

theorem sectionPath_apply_of_mem {F : ℝ → 𝒜.LocalFamily W} (hJ : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) (t : ℝ) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : (sectionPath hJ hg t).1 a x = F t a x := by
  simp [sectionPath, chartIndicator, Set.indicator_apply, hx]

theorem chartIndicator_coe_eq (f : ℝ → κ.smoothSections) (t : ℝ) : chartIndicator (fun s => (f s).1) t = (f t).1 := by
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · simp [chartIndicator, Set.indicator_apply, hx]
  · simp [chartIndicator, Set.indicator_apply, hx, apply_eq_zero_of_notMem_chartTarget (f t) a x hx]

theorem isSectionAtEachTime_coe (f : ℝ → κ.smoothSections) : IsSectionAtEachTime κ (fun s => (f s).1) := fun t => by
  rw [chartIndicator_coe_eq]; exact (f t).2.1.2

theorem isSectionAtEachTime_timeDeriv {F : ℝ → 𝒜.LocalFamily W} (hJ : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) : IsSectionAtEachTime κ (timeDeriv F) := by
  intro t a b x hx
  have hxa := mem_chartTarget_of_mem_overlap hx
  have hyb := transition_mem_chartTarget hx
  simp only [chartIndicator]
  rw [Set.indicator_of_mem hxa, Set.indicator_of_mem hyb]
  have e : ∀ s, F s a x = κ a b x (F s b (𝒜.transition a b x)) := fun s => by
    have := hg s a b x hx
    simpa [chartIndicator, Set.indicator_apply, hxa, hyb] using this
  have d1 := hJ.hasDerivAt hxa t
  have d2 := (κ a b x).hasFDerivAt.comp_hasDerivAt t (hJ.hasDerivAt hyb t)
  rw [show (fun s => F s a x) = fun s => κ a b x (F s b (𝒜.transition a b x)) from funext e] at d1
  exact d1.unique d2

theorem isSectionAtEachTime_iteratedTimeDeriv {F : ℝ → 𝒜.LocalFamily W} (hJ : IsJointlySmooth F) (hg : IsSectionAtEachTime κ F) (n : ℕ) : IsSectionAtEachTime κ (iteratedTimeDeriv F n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact isSectionAtEachTime_timeDeriv (IsJointlySmooth.iterate_timeDeriv hJ n) ih

def bilinearChartIndicator (Bc : ℝ → 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) (t : ℝ) (u : 𝒜.LocalFamily W) (v : 𝒜.LocalFamily W') :
    𝒜.LocalFamily W'' := fun a => (𝒜.chartTarget a).indicator fun y => Bc t a y (u a y) (v a y)
def BilinearPreservesSections (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (κ'' : TransitionCocycle 𝒜 W'') (Bc : ℝ → 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')) :
    Prop := ∀ t (u : κ.smoothSections) (v : κ'.smoothSections), κ''.IsSection (bilinearChartIndicator Bc t u.1 v.1)

variable {Bc : ℝ → 𝒜.LocalFamily (W →L[ℝ] W' →L[ℝ] W'')}

theorem bilinearChartIndicator_mem_smoothSections (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) (t : ℝ) (u : κ.smoothSections) (v : κ'.smoothSections) :
    bilinearChartIndicator Bc t u.1 v.1 ∈ κ''.smoothSections := by
  refine ⟨⟨fun a => (((hJ.contDiffOn_timeSlice t a).clm_apply (contDiffOn_of_mem_smoothSections u a)).clm_apply (contDiffOn_of_mem_smoothSections v a)).congr
    fun x hx => ?_, hg t u v⟩, fun a x hx => ?_⟩
  · simp [bilinearChartIndicator, Set.indicator_apply, hx]
  · simp [bilinearChartIndicator, Set.indicator_apply, hx]

def bilinearSectionMap (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) (t : ℝ) : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections :=
  LinearMap.mk₂ ℝ (fun u v => ⟨bilinearChartIndicator Bc t u.1 v.1, bilinearChartIndicator_mem_smoothSections hJ hg t u v⟩)
    (fun u u' v => Subtype.ext <| funext fun a => funext fun y => by
      by_cases h : y ∈ 𝒜.chartTarget a <;> simp [bilinearChartIndicator, h])
    (fun c u v => Subtype.ext <| funext fun a => funext fun y => by
      by_cases h : y ∈ 𝒜.chartTarget a <;> simp [bilinearChartIndicator, h])
    (fun u v v' => Subtype.ext <| funext fun a => funext fun y => by
      by_cases h : y ∈ 𝒜.chartTarget a <;> simp [bilinearChartIndicator, h])
    (fun c u v => Subtype.ext <| funext fun a => funext fun y => by
      by_cases h : y ∈ 𝒜.chartTarget a <;> simp [bilinearChartIndicator, h])

theorem bilinearSectionMap_apply_of_mem (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) (t : ℝ) (u : κ.smoothSections) (v : κ'.smoothSections)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : (bilinearSectionMap hJ hg t u v).1 a x = Bc t a x (u.1 a x) (v.1 a x) := by
  simp [bilinearSectionMap, bilinearChartIndicator, Set.indicator_apply, hx]

theorem isPointwiseBilinearRepresentedBy_bilinearSectionMap (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) (t : ℝ) : IsPointwiseBilinearRepresentedBy (bilinearSectionMap hJ hg t) (Bc t) :=
  fun u v a x hx => bilinearSectionMap_apply_of_mem hJ hg t u v hx

theorem bilinearChartIndicator_eq_of_isPointwiseBilinearRepresentedBy (Q : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (hQ : ∀ t, IsPointwiseBilinearRepresentedBy (Q t) (Bc t)) (t : ℝ)
    (u : κ.smoothSections) (v : κ'.smoothSections) : bilinearChartIndicator Bc t u.1 v.1 = (Q t u v).1 := by
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · simp [bilinearChartIndicator, Set.indicator_apply, hx, hQ t u v a x hx]
  · simp [bilinearChartIndicator, Set.indicator_apply, hx, apply_eq_zero_of_notMem_chartTarget (Q t u v) a x hx]

theorem bilinearPreservesSections_of_isPointwiseBilinearRepresentedBy (Q : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (hQ : ∀ t, IsPointwiseBilinearRepresentedBy (Q t) (Bc t)) :
    BilinearPreservesSections κ κ' κ'' Bc := fun t u v => by rw [bilinearChartIndicator_eq_of_isPointwiseBilinearRepresentedBy Q hQ]; exact (Q t u v).2.1.2

theorem bilinearSectionMap_eq_of_isPointwiseBilinearRepresentedBy (hJ : IsJointlySmooth Bc) (Q : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections) (hQ : ∀ t, IsPointwiseBilinearRepresentedBy (Q t) (Bc t))
    (t : ℝ) : bilinearSectionMap hJ (bilinearPreservesSections_of_isPointwiseBilinearRepresentedBy Q hQ) t = Q t :=
  LinearMap.ext₂ fun u v => Subtype.ext (bilinearChartIndicator_eq_of_isPointwiseBilinearRepresentedBy Q hQ t u v)

theorem bilinearPreservesSections_timeDeriv (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) : BilinearPreservesSections κ κ' κ'' (timeDeriv Bc) := by
  intro t u v a b x hx
  have hxa := mem_chartTarget_of_mem_overlap hx
  have hyb := transition_mem_chartTarget hx
  simp only [bilinearChartIndicator]
  rw [Set.indicator_of_mem hxa, Set.indicator_of_mem hyb]
  have e : ∀ s, Bc s a x (u.1 a x) (v.1 a x) =
      κ'' a b x (Bc s b (𝒜.transition a b x) (u.1 b (𝒜.transition a b x)) (v.1 b (𝒜.transition a b x))) := fun s => by
    have := hg s u v a b x hx
    simpa [bilinearChartIndicator, Set.indicator_apply, hxa, hyb] using this
  have d1 := ((hJ.hasDerivAt hxa t).clm_apply (hasDerivAt_const t (u.1 a x))).clm_apply
    (hasDerivAt_const t (v.1 a x))
  have d2 := ((hJ.hasDerivAt hyb t).clm_apply (hasDerivAt_const t (u.1 b (𝒜.transition a b x)))).clm_apply
    (hasDerivAt_const t (v.1 b (𝒜.transition a b x)))
  have d3 := (κ'' a b x).hasFDerivAt.comp_hasDerivAt t d2
  simp only [map_zero, add_zero] at d1 d3
  rw [show (fun s => Bc s a x (u.1 a x) (v.1 a x)) = fun s =>
    κ'' a b x (Bc s b (𝒜.transition a b x) (u.1 b (𝒜.transition a b x)) (v.1 b (𝒜.transition a b x))) from funext e] at d1
  exact d1.unique d3

theorem bilinearPreservesSections_iteratedTimeDeriv (hJ : IsJointlySmooth Bc) (hg : BilinearPreservesSections κ κ' κ'' Bc) (n : ℕ) : BilinearPreservesSections κ κ' κ'' (iteratedTimeDeriv Bc n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact bilinearPreservesSections_timeDeriv (IsJointlySmooth.iterate_timeDeriv hJ n) ih

end
end SectionAndBilinearPaths
end MonopoleEquations
