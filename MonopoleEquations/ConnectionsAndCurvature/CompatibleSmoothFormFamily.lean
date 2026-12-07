import MonopoleEquations.ConnectionsAndCurvature.CoordinateFormPullbackOfSection
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer
open _root_.MonopoleEquations.Frame

section
variable {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem extDerivOneForm_congr_of_eventuallyEq {f g : RealFourSpace → OneFormSpace} (h : f =ᶠ[𝓝 x] g) : extDerivOneForm f x = extDerivOneForm g x := by
  unfold extDerivOneForm; rw [h.fderiv_eq]
theorem extDerivTwoForm_congr_of_eventuallyEq {f g : RealFourSpace → BilinearFormSpace} (h : f =ᶠ[𝓝 x] g) : extDerivTwoForm f x = extDerivTwoForm g x := by
  unfold extDerivTwoForm; rw [h.fderiv_eq]

theorem covariantDeriv_zero_eq_frameComponents (g : RealFourSpace → ℝ) : covariantDeriv e 0 g x = frameComponents e (fderiv ℝ g) x := by
  ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, frameComponents]

theorem extDerivOneForm_oneFormInCoords_basisVector (he : e.IsSmoothOn U) {α : RealFourSpace → CotangentTensor ℝ} (hα : ContDiffOn ℝ ∞ α U) (hx : x ∈ U)
    (i j : Fin 4) : extDerivOneForm (oneFormInCoords e α) x (e.basisVector i x) (e.basisVector j x) = antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) α x) i j := by
  rw [← antisymmetrize_covariantDeriv_frameComponents he (contDiffOn_oneFormInCoords he hα) hx]
  have hev : frameComponents e (oneFormInCoords e α) =ᶠ[𝓝 x] α :=
    Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => frameComponents_oneFormInCoords he hy α
  rw [(covariantDeriv_congr (e := e) (Γ := Connection.cotangentTensor 0 e) hev).eq_of_nhds]

theorem twoFormInCoords_antisymm (he : e.IsSmoothOn U) (hx : x ∈ U) {f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)}
    (hsk : ∀ i j, f x j i = -f x i j) (v w : RealFourSpace) : twoFormInCoords e f x v w = -twoFormInCoords e f x w v := by
  have h : twoFormInCoords e f x = -(twoFormInCoords e f x).flip := bilinearForm_ext_of_basisVector he hx fun i j => by
    rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.flip_apply, twoFormInCoords_basisVector he hx, twoFormInCoords_basisVector he hx, hsk j i]
  have h2 := congrArg (fun T : BilinearFormSpace => T v w) h
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.flip_apply] at h2
  exact h2

theorem extDerivTwoForm_twoFormInCoords_basisVector (he : e.IsSmoothOn U) {f : RealFourSpace → CotangentTensor (CotangentTensor ℝ)} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U)
    (hsk : ∀ i j, f x j i = -f x i j) (i j k : Fin 4) :
    extDerivTwoForm (twoFormInCoords e f) x (e.basisVector i x) (e.basisVector j x) (e.basisVector k x) =
      covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) f x i j k + covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) f x j k i +
        covariantDeriv e ((Connection.cotangentTensor 0 e).cotangentTensor e) f x k i j := by
  rw [← covariantDeriv_twoFormFrameComponents_cyclic_sum he (contDiffOn_twoFormInCoords he hf) hx (twoFormInCoords_antisymm he hx hsk)]
  have hev : twoFormFrameComponents e (twoFormInCoords e f) =ᶠ[𝓝 x] f :=
    Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => twoFormFrameComponents_twoFormInCoords he hy f
  rw [(covariantDeriv_congr (e := e) (Γ := (Connection.cotangentTensor 0 e).cotangentTensor e) hev).eq_of_nhds]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {M : Type} [NormedAddCommGroup M]
  [NormedSpace ℝ M]

structure IsCompatibleSmoothFamily (𝒞 : FiniteAtlas X) (pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M) (T : 𝒞.LocalFamily M) : Prop where
  eq_pullback_on_overlap : ∀ c d, ∀ y ∈ 𝒞.overlap c d, T c y = pb (fderiv ℝ (𝒞.transition c d) y) (T d (𝒞.transition c d y))
  contDiffOn : ∀ c, ContDiffOn ℝ ∞ (T c) (𝒞.chartTarget c)

theorem IsCompatibleSmoothFamily.eventuallyEq_pullback {𝒞 : FiniteAtlas X} (hC : 𝒞.IsAdmissible) {pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M} {T : 𝒞.LocalFamily M}
    (h : IsCompatibleSmoothFamily 𝒞 pb T) {c d : Fin 𝒞.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒞.overlap c d) :
    T c =ᶠ[𝓝 y] fun z => pb (fderiv ℝ (𝒞.transition c d) z) (T d (𝒞.transition c d z)) :=
  Filter.eventuallyEq_of_mem ((hC.isOpen_overlap c d).mem_nhds hy) fun _ hz => h.eq_pullback_on_overlap c d _ hz

variable {𝒞 𝒟 : FiniteAtlas X} {ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts}

def transferFamily (𝒞 : FiniteAtlas X) (ι : Fin 𝒟.numCharts → Fin 𝒞.numCharts) (pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M) (Fd : 𝒟.LocalFamily M) :
    𝒞.LocalFamily M := pullbackExtension 𝒞 pb (fun p => ι (𝒟.chartIndex p)) (Function.extend ι Fd 0)

variable (hφ : ∀ a, 𝒞.chart (ι a) = 𝒟.chart a)
include hφ

theorem chartTarget_reindex (a : Fin 𝒟.numCharts) : 𝒞.chartTarget (ι a) = 𝒟.chartTarget a := by simp only [FiniteAtlas.chartTarget, hφ]
theorem overlap_reindex (a c : Fin 𝒟.numCharts) : 𝒞.overlap (ι a) (ι c) = 𝒟.overlap a c := by simp only [FiniteAtlas.overlap, hφ]
theorem transition_reindex (a c : Fin 𝒟.numCharts) : 𝒞.transition (ι a) (ι c) = 𝒟.transition a c := by simp only [FiniteAtlas.transition, hφ]
theorem localize_reindex (u : X → ℝ) (a : Fin 𝒟.numCharts) : 𝒞.localize u (ι a) = 𝒟.localize u a := by simp only [FiniteAtlas.localize, hφ]

theorem IsCompatibleSmoothFamily.compat_reindex {pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M} {T : 𝒞.LocalFamily M} (h : IsCompatibleSmoothFamily 𝒞 pb T) :
    ∀ a c, ∀ x ∈ 𝒟.overlap a c, T (ι a) x = pb (fderiv ℝ (𝒟.transition a c) x) (T (ι c) (𝒟.transition a c x)) := by
  intro a c x hx
  rw [← transition_reindex hφ]; exact h.eq_pullback_on_overlap _ _ x (by rw [overlap_reindex hφ]; exact hx)

theorem transfer_isCompatibleSmoothFamily (hC : 𝒞.IsAdmissible) (hD : 𝒟.IsAdmissible) (hinj : Function.Injective ι)
    {pb : (RealFourSpace →L[ℝ] RealFourSpace) → M → M} (hpb : IsPullbackAction pb) {Fd : 𝒟.LocalFamily M}
    (hc : ∀ a c, ∀ x ∈ 𝒟.overlap a c, Fd a x = pb (fderiv ℝ (𝒟.transition a c) x) (Fd c (𝒟.transition a c x)))
    (hs : ∀ a, ContDiffOn ℝ ∞ (Fd a) (𝒟.chartTarget a)) :
    IsCompatibleSmoothFamily 𝒞 pb (transferFamily 𝒞 ι pb Fd) ∧ ∀ a, ∀ y ∈ 𝒟.chartTarget a, transferFamily 𝒞 ι pb Fd (ι a) y = Fd a y := by
  have hsel : ∀ p, ι (𝒟.chartIndex p) ∈ Set.range ι ∧ p ∈ (𝒞.chart (ι (𝒟.chartIndex p))).source :=
    fun p => ⟨⟨_, rfl⟩, by rw [hφ]; exact hD.mem_chart_chartIndex_source p⟩
  have hF : IsCompatibleOn 𝒞 pb (Set.range ι) (Function.extend ι Fd 0) := by
    rintro _ ⟨a, rfl⟩ _ ⟨c, rfl⟩ x hx
    rw [hinj.extend_apply, hinj.extend_apply, transition_reindex hφ]
    rw [overlap_reindex hφ] at hx; exact hc a c x hx
  have hFs : ∀ c ∈ Set.range ι, ContDiffOn ℝ ∞ (Function.extend ι Fd 0 c) (𝒞.chartTarget c) := by
    rintro _ ⟨a, rfl⟩; rw [hinj.extend_apply, chartTarget_reindex hφ]; exact hs a
  refine ⟨⟨fun c d y hy => pullbackExtension_eq_pullback_pullbackExtension hC hpb hsel hF hy, contDiffOn_pullbackExtension hC hpb hsel hF hFs⟩,
    fun a y hy => ?_⟩
  have h := pullbackExtension_eq_of_mem hC hsel hF ⟨a, rfl⟩ (by rw [chartTarget_reindex hφ]; exact hy)
  rw [transferFamily, h, hinj.extend_apply]
end

end CoordinateFormTransfer
end MonopoleEquations
