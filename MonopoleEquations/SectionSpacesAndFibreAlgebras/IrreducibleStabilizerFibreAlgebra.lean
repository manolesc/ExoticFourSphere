import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace IrreducibleStabilizer

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  apply Subtype.ext; funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem exists_smoothSection_apply_eq [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ W]
    (hC : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (v : W) : ∃ s : κ.smoothSections, s.1 a x = v := by
  have hA : TransitionCocycle.SmoothSectionCalculus G κ κ := hC G κ κ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartTarget a) x hx
  let f : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hKU : Metric.closedBall x (ε / 2) ⊆ 𝒜.chartTarget a := fun y hy =>
    hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  obtain ⟨s, hs, hsa, -⟩ := hA.exists_isSmoothSection_extend_zero hκ a (u := fun y => f y • v) (K := Metric.closedBall x (ε / 2))
    ((f.contDiff.smul contDiff_const).contDiffOn) (isCompact_closedBall x _) hKU (fun y _ hy => by
      have h0 : f y = 0 := f.zero_of_le_dist (by
        have := Metric.mem_closedBall.not.1 hy
        show ε / 2 ≤ dist y x
        linarith)
      simp [h0])
  refine ⟨⟨𝒜.indicatorTarget s, hA.isSmoothSection_indicatorTarget hs, fun b y hy => by simp [FiniteAtlas.indicatorTarget, hy]⟩, ?_⟩
  show 𝒜.indicatorTarget s a x = v
  have h1 : f x = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  simp [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx, hsa hx, h1]
end

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def MkProjectionsEq (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : Prop :=
  ∀ g a p m, (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m

theorem gaugeToFibreAlgebra_adjointPart (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := (H _ _ _ _).2.1
theorem gaugeToFibreAlgebra_negativePart (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := (H _ _ _ _).2.2.2
theorem gaugeToFibreAlgebra_positivePart (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g := (H _ _ _ _).2.2.1
theorem gaugeToFibreAlgebra_gaugePart (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).gaugePart = g := (H _ _ _ _).1

theorem selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (y : SelfDualTensor W) :
    selfDualTensorMap 1 κ y = WithLp.toLp 2 fun a => κ (y a) := by
  ext a
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

theorem actOnConfig_gaugeToFibreAlgebra_eq_self (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) {g : GaugeAmbientAlgebra r s} (hAd : InfinitesimalGaugeAlgebra.adjointAction g = 1) (hact : P.groupAction g = 1)
    (u : ConfigurationFibre r s V) : (P.gaugeToFibreAlgebra g).actOnConfig u = u := by
  show WithLp.toLp 2 (_, _) = _
  rw [gaugeToFibreAlgebra_adjointPart H, gaugeToFibreAlgebra_positivePart H, hAd, hact]
  refine withLp_prod_ext ?_ ?_
  · ext i; simp [cotangentTensorMap_one_apply]
  · simp

theorem actOnEquation_gaugeToFibreAlgebra_eq_self (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) {g : GaugeAmbientAlgebra r s} (hAd : InfinitesimalGaugeAlgebra.adjointAction g = 1) (hact : P.groupAction g = 1)
    (y : EquationFibre r s V) : (P.gaugeToFibreAlgebra g).actOnEquation y = y := by
  show WithLp.toLp 2 (_, _) = _
  rw [gaugeToFibreAlgebra_adjointPart H, gaugeToFibreAlgebra_negativePart H, hAd, hact, selfDualTensorMap_one_apply]
  refine withLp_prod_ext ?_ ?_
  · ext i; simp
  · simp

theorem actOnEquation_gaugeToFibreAlgebra_snd (H : MkProjectionsEq r s V) (P : QuaternionicRepresentation r s V) (g : GaugeAmbientAlgebra r s) (y : EquationFibre r s V) :
    ((P.gaugeToFibreAlgebra g).actOnEquation y).snd = P.groupAction g y.snd := by
  show (WithLp.toLp 2 (_, _) : EquationFibre r s V).snd = _
  rw [gaugeToFibreAlgebra_negativePart H]
  rfl

end IrreducibleStabilizer
end MonopoleEquations
