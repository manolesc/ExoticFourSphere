import MonopoleEquations.ConnectionsAndCurvature.ChartIndexReindexing
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒞 𝒟 : FiniteAtlas X}
  {ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts} (hφ : ∀ a, 𝒞.chart (ι a) = 𝒟.chart a) (hC : 𝒞.IsAdmissible) (hD : 𝒟.IsAdmissible)
  (hinj : Function.Injective ι) (G : OrthonormalFrameMetric 𝒟)

def transferOneForm (𝒞 : FiniteAtlas X) (ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts) (G : OrthonormalFrameMetric 𝒟) (α : 𝒟.LocalFamily (CotangentTensor ℝ)) : 𝒞.LocalFamily OneFormSpace :=
  transferFamily 𝒞 ι pullbackOneForm fun a => oneFormInCoords (G.frame a) (α a)
def transferTwoForm (𝒞 : FiniteAtlas X) (ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts) (G : OrthonormalFrameMetric 𝒟) (f : 𝒟.LocalFamily (CotangentTensor (CotangentTensor ℝ))) :
    𝒞.LocalFamily BilinearFormSpace := transferFamily 𝒞 ι pullbackTwoForm fun a => twoFormInCoords (G.frame a) (f a)

include hφ hC hD hinj

theorem transferOneForm_isCompatibleSmoothFamily {α : 𝒟.LocalFamily (CotangentTensor ℝ)} (hα : ((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).IsSmoothSection α) :
    IsCompatibleSmoothFamily 𝒞 pullbackOneForm (transferOneForm 𝒞 ι G α) ∧ ∀ a, ∀ y ∈ 𝒟.chartTarget a, transferOneForm 𝒞 ι G α (ι a) y = oneFormInCoords (G.frame a) (α a) y :=
  transfer_isCompatibleSmoothFamily hφ hC hD hinj isPullbackAction_pullbackOneForm (fun _ _ _ hx => oneFormInCoords_eq_pullbackOneForm_of_isSection G hα.2 hx)
    fun a => contDiffOn_oneFormInCoords (G.frame_isSmoothOn a) (hα.1 a)

theorem transferTwoForm_isCompatibleSmoothFamily {f : 𝒟.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hf : G.IsClosedTwoForm f) :
    IsCompatibleSmoothFamily 𝒞 pullbackTwoForm (transferTwoForm 𝒞 ι G f) ∧ ∀ a, ∀ y ∈ 𝒟.chartTarget a, transferTwoForm 𝒞 ι G f (ι a) y = twoFormInCoords (G.frame a) (f a) y :=
  transfer_isCompatibleSmoothFamily hφ hC hD hinj isPullbackAction_pullbackTwoForm (fun _ _ _ hx => twoFormInCoords_eq_pullbackTwoForm_of_isSection G hf.isSmoothSection.2 hx)
    fun a => contDiffOn_twoFormInCoords (G.frame_isSmoothOn a) (hf.isSmoothSection.1 a)

theorem transferOneForm_eventuallyEq {α : 𝒟.LocalFamily (CotangentTensor ℝ)} (hα : ((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).IsSmoothSection α) {a : Fin 𝒟.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒟.chartTarget a) : transferOneForm 𝒞 ι G α (ι a) =ᶠ[𝓝 x] oneFormInCoords (G.frame a) (α a) :=
  Filter.eventuallyEq_of_mem ((hD.isOpen_chartTarget a).mem_nhds hx) fun y hy =>
    (transferOneForm_isCompatibleSmoothFamily hφ hC hD hinj G hα).2 a y hy

theorem transferTwoForm_eventuallyEq {f : 𝒟.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hf : G.IsClosedTwoForm f) {a : Fin 𝒟.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒟.chartTarget a) : transferTwoForm 𝒞 ι G f (ι a) =ᶠ[𝓝 x] twoFormInCoords (G.frame a) (f a) :=
  Filter.eventuallyEq_of_mem ((hD.isOpen_chartTarget a).mem_nhds hx) fun y hy =>
    (transferTwoForm_isCompatibleSmoothFamily hφ hC hD hinj G hf).2 a y hy

theorem extDerivOneForm_transferOneForm_eq_zero {α : 𝒟.LocalFamily (CotangentTensor ℝ)} (hα : ((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).IsSmoothSection α)
    (hcl : ∀ a, ∀ x ∈ 𝒟.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = 0)
    {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) : extDerivOneForm (transferOneForm 𝒞 ι G α c) y = 0 := by
  ext v w
  obtain ⟨a, -, hx, h⟩ := exists_extDerivOneForm_eq_transition hφ hC hD (transferOneForm_isCompatibleSmoothFamily hφ hC hD hinj G hα).1 hy v w
  rw [h, extDerivOneForm_congr_of_eventuallyEq (transferOneForm_eventuallyEq hφ hC hD hinj G hα hx)]
  have h0 : extDerivOneForm (oneFormInCoords (G.frame a) (α a)) (𝒞.transition c (ι a) y) = 0 :=
    bilinearForm_ext_of_basisVector (G.frame_isSmoothOn a) hx fun i j => by
      rw [extDerivOneForm_oneFormInCoords_basisVector (G.frame_isSmoothOn a) (hα.1 a) hx, hcl a _ hx]; simp
  rw [h0]; simp

theorem transferTwoForm_apply_swap {f : 𝒟.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hf : G.IsClosedTwoForm f) {c : Fin 𝒞.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒞.chartTarget c) (v w : RealFourSpace) : transferTwoForm 𝒞 ι G f c y v w = -transferTwoForm 𝒞 ι G f c y w v :=
  apply_swap_eq_neg_of_reindex hφ hC hD (transferTwoForm_isCompatibleSmoothFamily hφ hC hD hinj G hf).1 (fun a x hx v w => by
    rw [(transferTwoForm_isCompatibleSmoothFamily hφ hC hD hinj G hf).2 a x hx]
    exact twoFormInCoords_antisymm (G.frame_isSmoothOn a) hx (hf.antisymm a x hx) v w) hy v w

theorem extDerivTwoForm_transferTwoForm_eq_zero {f : 𝒟.LocalFamily (CotangentTensor (CotangentTensor ℝ))} (hf : G.IsClosedTwoForm f) {c : Fin 𝒞.numCharts} {y : RealFourSpace}
    (hy : y ∈ 𝒞.chartTarget c) : extDerivTwoForm (transferTwoForm 𝒞 ι G f c) y = 0 := by
  ext u v w
  have hsk : ∀ a, ∀ x ∈ 𝒟.chartTarget a, ∀ v w, transferTwoForm 𝒞 ι G f (ι a) x v w = -transferTwoForm 𝒞 ι G f (ι a) x w v :=
    fun a x hx v w => by rw [← chartTarget_reindex hφ] at hx; exact transferTwoForm_apply_swap hφ hC hD hinj G hf hx v w
  obtain ⟨a, x, hx, L, h⟩ := exists_extDerivTwoForm_eq_linearMap hφ hC hD (transferTwoForm_isCompatibleSmoothFamily hφ hC hD hinj G hf).1 hy hsk u v w
  rw [h, extDerivTwoForm_congr_of_eventuallyEq (transferTwoForm_eventuallyEq hφ hC hD hinj G hf hx)]
  have h0 : extDerivTwoForm (twoFormInCoords (G.frame a) (f a)) x = 0 :=
    trilinearForm_ext_of_basisVector (G.frame_isSmoothOn a) hx fun i j k => by
      rw [extDerivTwoForm_twoFormInCoords_basisVector (G.frame_isSmoothOn a) (hf.isSmoothSection.1 a) hx (hf.antisymm a x hx), hf.cyclic_sum_covariantDeriv_eq_zero a x hx]; simp
  rw [h0]; simp

theorem extDerivOneForm_transferOneForm_eq {α : 𝒟.LocalFamily (CotangentTensor ℝ)} (hα : ((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).IsSmoothSection α) {T : 𝒞.LocalFamily BilinearFormSpace}
    (hT : IsCompatibleSmoothFamily 𝒞 pullbackTwoForm T)
    (hd : ∀ a, ∀ x ∈ 𝒟.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = twoFormFrameComponents (G.frame a) (T (ι a)) x)
    {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) : extDerivOneForm (transferOneForm 𝒞 ι G α c) y = T c y := by
  ext v w
  obtain ⟨a, hya, hx, h⟩ := exists_extDerivOneForm_eq_transition hφ hC hD (transferOneForm_isCompatibleSmoothFamily hφ hC hD hinj G hα).1 hy v w
  rw [h, extDerivOneForm_congr_of_eventuallyEq (transferOneForm_eventuallyEq hφ hC hD hinj G hα hx)]
  have h0 : extDerivOneForm (oneFormInCoords (G.frame a) (α a)) (𝒞.transition c (ι a) y) = T (ι a) (𝒞.transition c (ι a) y) :=
    bilinearForm_ext_of_basisVector (G.frame_isSmoothOn a) hx fun i j => by
      rw [extDerivOneForm_oneFormInCoords_basisVector (G.frame_isSmoothOn a) (hα.1 a) hx, hd a _ hx]; rfl
  rw [h0, hT.eq_pullback_on_overlap c (ι a) y hya, pullbackTwoForm_apply]

theorem isSmoothSection_frameComponents {T : 𝒞.LocalFamily OneFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackOneForm T) :
    ((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).IsSmoothSection fun a => frameComponents (G.frame a) (T (ι a)) :=
  ⟨fun a => contDiffOn_frameComponents (G.frame_isSmoothOn a) (by rw [← chartTarget_reindex hφ]; exact hT.contDiffOn _),
    isSection_frameComponents_of_eq_pullbackOneForm G (hT.compat_reindex hφ)⟩

theorem isSmoothSection_twoFormFrameComponents {T : 𝒞.LocalFamily BilinearFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackTwoForm T) :
    (((TransitionCocycle.trivial 𝒟 ℝ).cotangentTensor G).cotangentTensor G).IsSmoothSection fun a => twoFormFrameComponents (G.frame a) (T (ι a)) :=
  ⟨fun a => contDiffOn_twoFormFrameComponents (G.frame_isSmoothOn a) (by rw [← chartTarget_reindex hφ]; exact hT.contDiffOn _),
    isSection_twoFormFrameComponents_of_eq_pullbackTwoForm G (hT.compat_reindex hφ)⟩

theorem fderiv_localize_eq {T : 𝒞.LocalFamily OneFormSpace} (hT : IsCompatibleSmoothFamily 𝒞 pullbackOneForm T) {u : X → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (hcov : ∀ a, ∀ x ∈ 𝒟.chartTarget a, covariantDeriv (G.frame a) 0 (𝒟.localize u a) x = frameComponents (G.frame a) (T (ι a)) x)
    {c : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.chartTarget c) : fderiv ℝ (𝒞.localize u c) y = T c y := by
  have hy' := mem_overlap_chartIndex hφ hC hD hy
  have hx := transition_mem_chartTarget_chartIndex hφ hC hD hy
  set a := 𝒟.chartIndex ((𝒞.chart c).symm y)
  have hxU : 𝒞.transition c (ι a) y ∈ 𝒞.chartTarget (ι a) := by rw [chartTarget_reindex hφ]; exact hx
  have hev : 𝒞.localize u c =ᶠ[𝓝 y] 𝒞.localize u (ι a) ∘ 𝒞.transition c (ι a) :=
    Filter.eventuallyEq_of_mem ((hC.isOpen_overlap _ _).mem_nhds hy') fun z hz =>
      hC.isCompatible_localize u c (ι a) z hz
  have hd : DifferentiableAt ℝ (𝒞.localize u (ι a)) (𝒞.transition c (ι a) y) :=
    ((hC.isSmooth_localize hu (ι a)).contDiffAt ((hC.isOpen_chartTarget _).mem_nhds hxU)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp y hd (differentiableAt_transition hC hy')]
  have hb : fderiv ℝ (𝒞.localize u (ι a)) (𝒞.transition c (ι a) y) = T (ι a) (𝒞.transition c (ι a) y) :=
    oneForm_ext_of_basisVector (G.frame_isSmoothOn a) hx fun i => by
      have h1 := hcov a _ hx
      rw [covariantDeriv_zero_eq_frameComponents, ← localize_reindex hφ] at h1
      have h2 := congrArg (fun w : CotangentTensor ℝ => w i) h1
      simpa [frameComponents] using h2
  rw [hb, hT.eq_pullback_on_overlap c (ι a) y hy']; rfl

end CoordinateFormTransfer
end MonopoleEquations
