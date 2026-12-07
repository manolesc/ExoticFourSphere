import MonopoleEquations.ThinTubeGluing.CurrentCoercivityConstants
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalizedCurrentCoercivity
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def chartDomainOffSupport (𝒜 : FiniteAtlas X) (χ : X → ℝ) (a : Fin 𝒜.numCharts) : Set RealFourSpace := 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport χ)ᶜ

theorem isOpen_chartDomainOffSupport (χ : X → ℝ) (a : Fin 𝒜.numCharts) : IsOpen (chartDomainOffSupport 𝒜 χ a) :=
  (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target (isClosed_tsupport χ).isOpen_compl

theorem chartTarget_subset_union_chartDomainOffSupport (χ : X → ℝ) (O : Set X) (hχO : tsupport χ ⊆ O) (a : Fin 𝒜.numCharts) :
    𝒜.chartTarget a ⊆ 𝒜.chartTargetOver O a ∪ chartDomainOffSupport 𝒜 χ a := by
  intro x hx
  by_cases h : (𝒜.chart a).symm x ∈ tsupport χ
  · exact Or.inl ⟨hx, hχO h⟩
  · exact Or.inr ⟨hx, h⟩

theorem localize_eq_zero_of_mem_chartDomainOffSupport (χ : X → ℝ) (a : Fin 𝒜.numCharts) : ∀ x ∈ chartDomainOffSupport 𝒜 χ a, 𝒜.localize χ a x = 0 :=
  fun x hx => show χ ((𝒜.chart a).symm x) = 0 from image_eq_zero_of_notMem_tsupport hx.2

theorem mem_chartTargetOver_of_localize_ne_zero (χ : X → ℝ) (O : Set X) (hχO : tsupport χ ⊆ O) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a)
    (h : 𝒜.localize χ a x ≠ 0) : x ∈ 𝒜.chartTargetOver O a :=
  ⟨hx, hχO (subset_tsupport _ h)⟩

theorem covariantDeriv_localize_eq_zero_of_mem_offSupport (e : Frame) (χ : X → ℝ) (a : Fin 𝒜.numCharts) :
    ∀ x ∈ chartDomainOffSupport 𝒜 χ a, covariantDeriv e (0 : Connection ℝ) (𝒜.localize χ a) x = 0 := by
  intro x hx
  have h : 𝒜.localize χ a =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_chartDomainOffSupport χ a).mem_nhds hx) fun y hy => localize_eq_zero_of_mem_chartDomainOffSupport χ a y hy
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq]

theorem symm_apply_transition (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := by
  simp only [FiniteAtlas.transition, Function.comp]
  exact (𝒜.chart b).left_inv hx.2

theorem localize_transition (χ : X → ℝ) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize χ b (𝒜.transition a b x) = 𝒜.localize χ a x := by
  simp only [FiniteAtlas.localize, Function.comp, symm_apply_transition a b x hx]

end
end LocalizedCurrentCoercivity
end MonopoleEquations
