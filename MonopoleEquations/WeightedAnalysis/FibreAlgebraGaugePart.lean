import MonopoleEquations.WeightedAnalysis.LinearizedEquationsAdditivity
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ScaledConfigurationCalculus
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem fibreCommutator_eq_mul_sub_mul (hF : FieldComponentProperties) (k w : ModelFibreAlgebra) : fibreCommutator k w = k.mul w - w.mul k :=
  (hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k w).2

theorem actOnConfig_eq_mkField (hF : FieldComponentProperties) (w : ModelFibreAlgebra) (u : FieldSpace) :
    w.actOnConfig u = mkField (fun i => w.adjointPart (u.fst i)) (w.positivePart u.snd) :=
  hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 w u

theorem gaugeToFibreAlgebra_actOnConfig_eq_fieldSymmetryAction (hF : FieldComponentProperties) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (u : FieldSpace) :
    (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnConfig u = fieldSymmetryAction (1, 1, g) u :=
  (hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg).1 u

theorem fibreAlgebra_mk_projections (g : GaugeAmbientAlgebra 2 2) (a : GaugeAlgebra →L[ℝ] GaugeAlgebra) (p m : MatterSpace →L[ℝ] MatterSpace) :
    (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).adjointPart = a ∧ (FibreAlgebra.mk g a p m : ModelFibreAlgebra).positivePart = p ∧
      (FibreAlgebra.mk g a p m : ModelFibreAlgebra).negativePart = m :=
  (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m

theorem exists_continuousLinear_gaugePart : ∃ L : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2, ∀ w, L w = w.gaugePart :=
  (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.1

theorem exists_continuousLinear_infinitesimalToFibreAlgebra : ∃ L : GaugeAlgebra →L[ℝ] ModelFibreAlgebra, ∀ ξ, L ξ = bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ :=
  (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.1

theorem gaugePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).gaugePart = g := (fibreAlgebra_mk_projections _ _ _ _).1
theorem adjointPart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := (fibreAlgebra_mk_projections _ _ _ _).2.1
theorem positivePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra 2 2) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).positivePart = bifundamentalDoubletFirstRep.groupAction g := (fibreAlgebra_mk_projections _ _ _ _).2.2.1
theorem gaugePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := (fibreAlgebra_mk_projections _ _ _ _).1
theorem adjointPart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).adjointPart = InfinitesimalGaugeAlgebra.bracket ξ := (fibreAlgebra_mk_projections _ _ _ _).2.1
theorem positivePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).positivePart = infinitesimalRepresentation ξ := (fibreAlgebra_mk_projections _ _ _ _).2.2.1
theorem gaugePart_mul (w w' : ModelFibreAlgebra) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := (fibreAlgebra_mk_projections _ _ _ _).1
theorem gaugePart_one : fibreOne.gaugePart = 1 := (fibreAlgebra_mk_projections _ _ _ _).1

theorem gaugePart_add (w w' : ModelFibreAlgebra) : (w + w').gaugePart = w.gaugePart + w'.gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, ← hL, ← hL, map_add]

theorem gaugePart_sub (w w' : ModelFibreAlgebra) : (w - w').gaugePart = w.gaugePart - w'.gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, ← hL, ← hL, map_sub]

theorem gaugePart_smul (c : ℝ) (w : ModelFibreAlgebra) : (c • w).gaugePart = c • w.gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, ← hL, map_smul]

theorem gaugePart_zero : (0 : ModelFibreAlgebra).gaugePart = 0 := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart; rw [← hL, map_zero]

theorem derivAlongReal_gaugePart {G : ℂ → ModelFibreAlgebra} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    derivAlongReal (fun x => (G x).gaugePart) z = (derivAlongReal G z).gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart
  have : (fun x => (G x).gaugePart) = fun x => L (G x) := funext fun x => (hL _).symm
  rw [this, derivAlongReal, fderiv_comp' z L.differentiableAt hG, ← hL]; simp [derivAlongReal]

theorem derivAlongImag_gaugePart {G : ℂ → ModelFibreAlgebra} {z : ℂ} (hG : DifferentiableAt ℝ G z) :
    derivAlongImag (fun x => (G x).gaugePart) z = (derivAlongImag G z).gaugePart := by
  obtain ⟨L, hL⟩ := exists_continuousLinear_gaugePart
  have : (fun x => (G x).gaugePart) = fun x => L (G x) := funext fun x => (hL _).symm
  rw [this, derivAlongImag, fderiv_comp' z L.differentiableAt hG, ← hL]; simp [derivAlongImag]

end MonopoleEquations.ScaledConfigurationCalculus
