import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeTransformDeformationOperator
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace AtlasGaugeEquivariance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem smoothSections_contDiffOn {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) := u.2.1.1 a
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem gaugeToFibreAlgebra_components (hW : FibreAlgebraOperationsContinuousLinear) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g ∧ (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g ∧ (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  have h := (hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g (InfinitesimalGaugeAlgebra.adjointAction g) (P.groupAction g) (P.groupAction g)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem gaugeToFibreAlgebra_mul (hW : FibreAlgebraOperationsContinuousLinear) (hG : FibreAlgebraGaugeGroupProperties) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g h : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra g).mul (P.gaugeToFibreAlgebra h) = P.gaugeToFibreAlgebra (g * h) := by
  obtain ⟨L, hL⟩ := (hW r s V P hP).1
  exact ((hG r s V P hP L hL).2.1 g h).symm

theorem gaugeToFibreAlgebra_configAction (hW : FibreAlgebraOperationsContinuousLinear) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (u : ConfigurationFibre r s V) :
    (P.gaugeToFibreAlgebra g).actOnConfig u = WithLp.toLp 2 (pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) u.fst, P.groupAction g u.snd) := by
  obtain ⟨h1, h2, -⟩ := gaugeToFibreAlgebra_components hW hP g
  show WithLp.toLp 2 (pullbackTensorMap 1 (P.gaugeToFibreAlgebra g).adjointPart u.fst, (P.gaugeToFibreAlgebra g).positivePart u.snd) = _
  rw [h1, h2]

theorem gaugeToFibreAlgebra_equationAction (hW : FibreAlgebraOperationsContinuousLinear) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (y : EquationFibre r s V) :
    (P.gaugeToFibreAlgebra g).actOnEquation y = WithLp.toLp 2 (selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) y.fst, P.groupAction g y.snd) := by
  obtain ⟨h1, -, h3⟩ := gaugeToFibreAlgebra_components hW hP g
  show WithLp.toLp 2 (selfDualTensorMap 1 (P.gaugeToFibreAlgebra g).adjointPart y.fst, (P.gaugeToFibreAlgebra g).negativePart y.snd) = _
  rw [h1, h3]

theorem gaugeTransform_congr {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  unfold gaugeTransform; rw [h]

end AtlasGaugeEquivariance
end MonopoleEquations
