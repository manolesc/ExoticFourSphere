import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace ConfigurationCorrespondence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
variable (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary)
include hW hP

theorem gaugePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g := ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).1
theorem adjointPart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a := ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.1
theorem positivePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p := ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.2.1
theorem negativePart_mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m := ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).2.2.2
theorem fibreAlgebra_ext {w w' : FibreAlgebra r s V} (h1 : w.gaugePart = w'.gaugePart) (h2 : w.adjointPart = w'.adjointPart) (h3 : w.positivePart = w'.positivePart)
    (h4 : w.negativePart = w'.negativePart) : w = w' := by
  have e := (hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← e w, ← e w', h1, h2, h3, h4]
theorem gaugePart_star (w : FibreAlgebra r s V) : w.star.gaugePart = star w.gaugePart :=
  ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).1
theorem inner_adjointPart_star (w : FibreAlgebra r s V) (ξ ζ : InfinitesimalGaugeAlgebra r s) : ⟪w.star.adjointPart ξ, ζ⟫ = ⟪ξ, w.adjointPart ζ⟫ :=
  ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.1 ξ ζ
theorem inner_positivePart_star (w : FibreAlgebra r s V) (v v' : V) : ⟪w.star.positivePart v, v'⟫ = ⟪v, w.positivePart v'⟫ :=
  ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.2.1 v v'
theorem inner_negativePart_star (w : FibreAlgebra r s V) (v v' : V) : ⟪w.star.negativePart v, v'⟫ = ⟪v, w.negativePart v'⟫ :=
  ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w).2.2.2 v v'
theorem gaugePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := gaugePart_mk hW hP _ _ _ _
theorem adjointPart_mul (w w' : FibreAlgebra r s V) : (w.mul w').adjointPart = w.adjointPart * w'.adjointPart := adjointPart_mk hW hP _ _ _ _
theorem positivePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').positivePart = w.positivePart * w'.positivePart := positivePart_mk hW hP _ _ _ _
theorem negativePart_mul (w w' : FibreAlgebra r s V) : (w.mul w').negativePart = w.negativePart * w'.negativePart := negativePart_mk hW hP _ _ _ _
theorem gaugePart_add (w w' : FibreAlgebra r s V) : (w + w').gaugePart = w.gaugePart + w'.gaugePart := by
  obtain ⟨L, hL⟩ := (hW r s V P hP).2.2.2.2.2.2.2.1
  rw [← hL, ← hL, ← hL, map_add]
theorem gaugePart_sub (w w' : FibreAlgebra r s V) : (w - w').gaugePart = w.gaugePart - w'.gaugePart := by
  obtain ⟨L, hL⟩ := (hW r s V P hP).2.2.2.2.2.2.2.1
  rw [← hL, ← hL, ← hL, map_sub]
theorem gaugePart_directionalDeriv (e : Frame) (F : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) (hF : DifferentiableAt ℝ F x) (i : Fin 4) :
    (e.directionalDeriv i F x).gaugePart = e.directionalDeriv i (fun y => (F y).gaugePart) x := by
  obtain ⟨L, hL⟩ := (hW r s V P hP).2.2.2.2.2.2.2.1
  rw [← hL, ← Frame.directionalDeriv_continuousLinearMap L hF i]
  simp only [hL]
theorem gaugePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).gaugePart = g := gaugePart_mk hW hP _ _ _ _
theorem adjointPart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g := adjointPart_mk hW hP _ _ _ _
theorem positivePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g := positivePart_mk hW hP _ _ _ _
theorem negativePart_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := negativePart_mk hW hP _ _ _ _
theorem gaugePart_infinitesimalToFibreAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : (P.infinitesimalToFibreAlgebra ξ).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := gaugePart_mk hW hP _ _ _ _
theorem adjointPart_infinitesimalToFibreAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : (P.infinitesimalToFibreAlgebra ξ).adjointPart = InfinitesimalGaugeAlgebra.bracket ξ := adjointPart_mk hW hP _ _ _ _
theorem positivePart_infinitesimalToFibreAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : (P.infinitesimalToFibreAlgebra ξ).positivePart = P.infinitesimalAction ξ := positivePart_mk hW hP _ _ _ _
theorem gaugePart_mk_one : (FibreAlgebra.mk 1 1 1 1 : FibreAlgebra r s V).gaugePart = 1 := gaugePart_mk hW hP _ _ _ _

theorem gaugePart_fibreAlgebraCovariantDeriv (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) (i : Fin 4) :
    (P.fibreAlgebraCovariantDeriv e A w x i).gaugePart = (e.directionalDeriv i w x).gaugePart + InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * (w x).gaugePart - (w x).gaugePart * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
  simp only [QuaternionicRepresentation.fibreAlgebraCovariantDeriv, PiLp.toLp_apply]
  rw [gaugePart_add hW hP, gaugePart_sub hW hP, gaugePart_mul hW hP, gaugePart_mul hW hP, gaugePart_mk hW hP, add_sub_assoc]

theorem gaugePart_fibreAlgebraCovariantDeriv_of_eventuallyEq (e : Frame) (A : GaugePotential r s) (w F : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) (hwF : w =ᶠ[𝓝 x] F)
    (hF : DifferentiableAt ℝ F x) (i : Fin 4) :
    (P.fibreAlgebraCovariantDeriv e A w x i).gaugePart = e.directionalDeriv i (fun y => (F y).gaugePart) x + InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * (w x).gaugePart -
      (w x).gaugePart * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
  rw [gaugePart_fibreAlgebraCovariantDeriv hW hP, gaugePart_directionalDeriv hW hP e w x (hF.congr_of_eventuallyEq hwF) i]
  congr 2
  exact Frame.directionalDeriv_congr (hwF.mono fun y hy => by rw [hy]) i

theorem differentiableAt_gaugeToFibreAlgebra {g : RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => P.gaugeToFibreAlgebra (g y)) x :=
  ((hW r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.1.differentiable (by simp)).differentiableAt.comp x hg

theorem differentiableAt_infinitesimalToFibreAlgebra {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {x : RealFourSpace} (hξ : DifferentiableAt ℝ ξ x) :
    DifferentiableAt ℝ (fun y => P.infinitesimalToFibreAlgebra (ξ y)) x := by
  obtain ⟨L, hL⟩ := (hW r s V P hP).2.2.2.2.2.2.2.2.2.2.1
  simp only [← hL]
  exact L.differentiableAt.comp x hξ

end
end ConfigurationCorrespondence
end MonopoleEquations
