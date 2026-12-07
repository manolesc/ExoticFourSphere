import MonopoleEquations.ConnectionsAndCurvature.ExteriorDerivativePullback
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def unionAtlas (𝒜 𝒜' : FiniteAtlas X) : FiniteAtlas X where
  numCharts := 𝒜.numCharts + 𝒜'.numCharts
  chart := Fin.append 𝒜.chart 𝒜'.chart
  chart_mem_maximalAtlas := by
    intro c
    refine Fin.addCases (fun a => ?_) (fun b => ?_) c
    · rw [Fin.append_left]; exact 𝒜.chart_mem_maximalAtlas a
    · rw [Fin.append_right]; exact 𝒜'.chart_mem_maximalAtlas b
  exists_mem_chart_source p := ⟨Fin.castAdd _ (𝒜.exists_mem_chart_source p).choose, by rw [Fin.append_left]; exact (𝒜.exists_mem_chart_source p).choose_spec⟩

section
variable (𝒜 𝒜' : FiniteAtlas X)
@[simp] theorem unionAtlas_chart_castAdd (a : Fin 𝒜.numCharts) : (unionAtlas 𝒜 𝒜').chart (Fin.castAdd 𝒜'.numCharts a) = 𝒜.chart a := Fin.append_left _ _ _
@[simp] theorem unionAtlas_chart_natAdd (b : Fin 𝒜'.numCharts) : (unionAtlas 𝒜 𝒜').chart (Fin.natAdd 𝒜.numCharts b) = 𝒜'.chart b := Fin.append_right _ _ _
end

section
variable (𝒞 : FiniteAtlas X) {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure IsPullbackAction (pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M) : Prop where
  map_comp : ∀ L K m, pb (L ∘L K) m = pb K (pb L m)
  contDiffOn : ∀ {U : Set RealFourSpace} {L : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {m : RealFourSpace → M}, ContDiffOn ℝ ∞ L U →
    ContDiffOn ℝ ∞ m U → ContDiffOn ℝ ∞ (fun y => pb (L y) (m y)) U

theorem isPullbackAction_pullbackOneForm : IsPullbackAction pullbackOneForm := ⟨pullbackOneForm_comp, fun hL hm => contDiffOn_pullbackOneForm hL hm⟩
theorem isPullbackAction_pullbackTwoForm : IsPullbackAction pullbackTwoForm := ⟨pullbackTwoForm_comp, fun hL hm => contDiffOn_pullbackTwoForm hL hm⟩

def IsCompatibleOn (pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M) (S : Set (Fin 𝒞.numCharts)) (F : 𝒞.LocalFamily M) : Prop :=
  ∀ a ∈ S, ∀ c ∈ S, ∀ x ∈ 𝒞.overlap a c, F a x = pb (fderiv ℝ (𝒞.transition a c) x) (F c (𝒞.transition a c x))

def pullbackExtension (pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M) (sel : X → Fin 𝒞.numCharts) (F : 𝒞.LocalFamily M) : 𝒞.LocalFamily M :=
  fun c y => pb (fderiv ℝ (𝒞.transition c (sel ((𝒞.chart c).symm y))) y)
    (F (sel ((𝒞.chart c).symm y)) (𝒞.transition c (sel ((𝒞.chart c).symm y)) y))

variable {𝒞} (hC : 𝒞.IsAdmissible)
include hC

theorem contDiffAt_transition {a b : Fin 𝒞.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒞.overlap a b) : ContDiffAt ℝ ∞ (𝒞.transition a b) x :=
  (hC.contDiffOn_transition a b).contDiffAt ((hC.isOpen_overlap a b).mem_nhds hx)

theorem differentiableAt_transition {a b : Fin 𝒞.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒞.overlap a b) : DifferentiableAt ℝ (𝒞.transition a b) x :=
  (contDiffAt_transition hC hx).differentiableAt (by simp)

theorem fderiv_transition_eq_comp {a b c : Fin 𝒞.numCharts} {x : RealFourSpace} (hab : x ∈ 𝒞.overlap a b) (hac : x ∈ 𝒞.overlap a c) :
    fderiv ℝ (𝒞.transition a c) x = fderiv ℝ (𝒞.transition b c) (𝒞.transition a b x) ∘L fderiv ℝ (𝒞.transition a b) x := by
  have hev : 𝒞.transition a c =ᶠ[𝓝 x] 𝒞.transition b c ∘ 𝒞.transition a b :=
    Filter.eventuallyEq_of_mem ((hC.isOpen_overlap a b).mem_nhds hab) fun y hy => (hC.transition_transition a b c y hy).symm
  rw [hev.fderiv_eq]
  exact fderiv_comp x (differentiableAt_transition hC (hC.transition_mem_overlap_of_mem_inter a b c x ⟨hab, hac⟩)) (differentiableAt_transition hC hab)

variable {pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M} {S : Set (Fin 𝒞.numCharts)} {sel : X → Fin 𝒞.numCharts} {F : 𝒞.LocalFamily M}

theorem mem_overlap_of_mem_chartTarget (hsel : ∀ p, sel p ∈ S ∧ p ∈ (𝒞.chart (sel p)).source) {c : Fin 𝒞.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒞.chartTarget c) : y ∈ 𝒞.overlap c (sel ((𝒞.chart c).symm y)) := ⟨hy, (hsel _).2⟩

theorem pullbackExtension_eq_pullback_of_mem_overlap (hpb : IsPullbackAction pb) (hsel : ∀ p, sel p ∈ S ∧ p ∈ (𝒞.chart (sel p)).source)
    (hF : IsCompatibleOn 𝒞 pb S F) {c a : Fin 𝒞.numCharts} (ha : a ∈ S) {y : RealFourSpace} (hy : y ∈ 𝒞.overlap c a) :
    pullbackExtension 𝒞 pb sel F c y = pb (fderiv ℝ (𝒞.transition c a) y) (F a (𝒞.transition c a y)) := by
  have hs := mem_overlap_of_mem_chartTarget hC hsel (hC.overlap_subset c a hy)
  set s := sel ((𝒞.chart c).symm y)
  have h1 := hF s (hsel _).1 a ha (𝒞.transition c s y) (hC.transition_mem_overlap_of_mem_inter c s a y ⟨hs, hy⟩)
  rw [hC.transition_transition c s a y hs] at h1
  show pb (fderiv ℝ (𝒞.transition c s) y) (F s (𝒞.transition c s y)) = _
  rw [h1, ← hpb.map_comp, ← fderiv_transition_eq_comp hC hs hy]

theorem pullbackExtension_eq_pullback_pullbackExtension (hpb : IsPullbackAction pb) (hsel : ∀ p, sel p ∈ S ∧ p ∈ (𝒞.chart (sel p)).source)
    (hF : IsCompatibleOn 𝒞 pb S F) {c d : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.overlap c d) :
    pullbackExtension 𝒞 pb sel F c y = pb (fderiv ℝ (𝒞.transition c d) y) (pullbackExtension 𝒞 pb sel F d (𝒞.transition c d y)) := by
  have hs := mem_overlap_of_mem_chartTarget hC hsel (hC.overlap_subset c d hy)
  set a := sel ((𝒞.chart c).symm y)
  have ha : a ∈ S := (hsel _).1
  have hd : 𝒞.transition c d y ∈ 𝒞.overlap d a := hC.transition_mem_overlap_of_mem_inter c d a y ⟨hy, hs⟩
  rw [pullbackExtension_eq_pullback_of_mem_overlap hC hpb hsel hF ha hd, hC.transition_transition c d a y hy, ← hpb.map_comp, ← fderiv_transition_eq_comp hC hy hs,
    pullbackExtension_eq_pullback_of_mem_overlap hC hpb hsel hF ha hs]

theorem pullbackExtension_eq_of_mem (hsel : ∀ p, sel p ∈ S ∧ p ∈ (𝒞.chart (sel p)).source) (hF : IsCompatibleOn 𝒞 pb S F)
    {c : Fin 𝒞.numCharts} (hc : c ∈ S) {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) : pullbackExtension 𝒞 pb sel F c y = F c y :=
  (hF c hc _ (hsel _).1 y (mem_overlap_of_mem_chartTarget hC hsel hy)).symm

theorem contDiffOn_pullbackExtension (hpb : IsPullbackAction pb) (hsel : ∀ p, sel p ∈ S ∧ p ∈ (𝒞.chart (sel p)).source)
    (hF : IsCompatibleOn 𝒞 pb S F) (hFs : ∀ a ∈ S, ContDiffOn ℝ ∞ (F a) (𝒞.chartTarget a)) (c : Fin 𝒞.numCharts) :
    ContDiffOn ℝ ∞ (pullbackExtension 𝒞 pb sel F c) (𝒞.chartTarget c) := by
  intro y hy
  have hs := mem_overlap_of_mem_chartTarget hC hsel hy
  set a := sel ((𝒞.chart c).symm y)
  have ha : a ∈ S := (hsel _).1
  have hR : ContDiffOn ℝ ∞ (fun z => pb (fderiv ℝ (𝒞.transition c a) z) (F a (𝒞.transition c a z))) (𝒞.overlap c a) :=
    hpb.contDiffOn ((hC.contDiffOn_transition c a).fderiv_of_isOpen (hC.isOpen_overlap c a) FrameVectorFieldBracket.infty_add_one_le)
      ((hFs a ha).comp (hC.contDiffOn_transition c a) fun z hz => hC.overlap_subset a c (hC.transition_mem_overlap c a z hz))
  have hE : ContDiffOn ℝ ∞ (pullbackExtension 𝒞 pb sel F c) (𝒞.overlap c a) :=
    hR.congr fun z hz => pullbackExtension_eq_pullback_of_mem_overlap hC hpb hsel hF ha hz
  exact (hE.contDiffAt ((hC.isOpen_overlap c a).mem_nhds hs)).contDiffWithinAt

end

end CoordinateFormTransfer
end MonopoleEquations
