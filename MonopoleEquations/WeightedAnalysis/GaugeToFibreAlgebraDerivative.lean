import MonopoleEquations.WeightedAnalysis.RayLimitConjugation
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

def fderivGaugeToFibre : GaugeAmbientAlgebra 2 2 → (GaugeAmbientAlgebra 2 2 →L[ℝ] ModelFibreAlgebra) := fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra

section
variable [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties]

theorem contDiff_gaugeToFibreAlgebra : ContDiff ℝ ∞ (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  exact h

theorem contDiff_fderivGaugeToFibre : ContDiff ℝ ∞ fderivGaugeToFibre := contDiff_gaugeToFibreAlgebra.fderiv_right (m := ∞) (by simp)

theorem gaugeToFibreAlgebra_mul_star_adjoint_fderiv : (∀ a b : GaugeAmbientAlgebra 2 2, bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (a * b) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra b)) ∧
    (∀ a, bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (star a) = (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a).star) ∧
    ∀ a ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ ξ, (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a).mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction a ξ)).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a) ∧
      fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * a) = (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ).mul (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a) := by
  obtain ⟨L, hL⟩ := ((Fact.out : FibreAlgebraOperationsContinuousLinear) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)).1
  obtain ⟨-, h1, h2, -, -, -, -, h3⟩ := (Fact.out : FibreAlgebraGaugeGroupProperties) 2 2 MatterSpace bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) L hL
  exact ⟨h1, h2, fun a ha ξ => ⟨(h3 a ha ξ).1, (h3 a ha ξ).2 a⟩⟩

theorem fibreConj_apply_and_fibreCommutator_apply (k w : ModelFibreAlgebra) : fibreConj k w = (k.mul w).mul k.star ∧ fibreCommutator k w = k.mul w - w.mul k := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    (Fact.out : FieldComponentProperties)
  exact h k w

theorem fderivGaugeToFibre_commutatorCLM {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    fderivGaugeToFibre a (commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) a) = fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ) (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a) := by
  have e : a * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction a ξ) * a := by
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, mul_assoc _ (star a) a, Unitary.star_mul_self_of_mem ha, mul_one]
  unfold fderivGaugeToFibre
  rw [commutatorCLM_apply, map_sub, (gaugeToFibreAlgebra_mul_star_adjoint_fderiv.2.2 a ha ξ).2, e, (gaugeToFibreAlgebra_mul_star_adjoint_fderiv.2.2 a ha (InfinitesimalGaugeAlgebra.adjointAction a ξ)).2, ← (gaugeToFibreAlgebra_mul_star_adjoint_fderiv.2.2 a ha ξ).1,
    (fibreConj_apply_and_fibreCommutator_apply _ _).2]

theorem exists_norm_gaugeToFibreAlgebra_sub_le_mul_norm_sub : ∃ L, 0 ≤ L ∧ ∀ a b : GaugeAmbientAlgebra 2 2, a ∈ unitary (GaugeAmbientAlgebra 2 2) → b ∈ unitary (GaugeAmbientAlgebra 2 2) →
    ‖bifundamentalDoubletFirstRep.gaugeToFibreAlgebra a - bifundamentalDoubletFirstRep.gaugeToFibreAlgebra b‖ ≤ L * ‖a - b‖ := by
  have hc : ContinuousOn (fderiv ℝ bifundamentalDoubletFirstRep.gaugeToFibreAlgebra) (Metric.closedBall 0 1) :=
    (contDiff_gaugeToFibreAlgebra.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : GaugeAmbientAlgebra 2 2) 1).exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg _, fun a b ha hb => ?_⟩
  have hma : a ∈ Metric.closedBall (0 : GaugeAmbientAlgebra 2 2) 1 := by simpa using norm_le_one_of_mem_unitary ha
  have hmb : b ∈ Metric.closedBall (0 : GaugeAmbientAlgebra 2 2) 1 := by simpa using norm_le_one_of_mem_unitary hb
  exact (convex_closedBall (0 : GaugeAmbientAlgebra 2 2) 1).norm_image_sub_le_of_norm_fderiv_le (f := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra)
    (fun x _ => contDiff_gaugeToFibreAlgebra.differentiable (by simp) x) (fun x hx => (hC x hx).trans (le_abs_self C)) hmb hma
end

section
variable [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact HolonomyCentraliserProperties]

theorem fibreAlgebraAngularTransport_eq_fibreConj {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {w : ModelFibreAlgebra} (hw : w ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ≠ 0) :
    D.fibreAlgebraAngularTransport w z = fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp (D.path.exponentsAt s) (Complex.arg z))) w := by
  have hP := ((Fact.out : TipParallelSectionProperties) D hD).2.1 w hw
  have h1 := (hP.2.2.2.2.2 z hz).2.2.1 ‖z‖ (Complex.arg z) (norm_pos_iff.2 hz)
  rw [Complex.norm_mul_exp_arg_mul_I] at h1
  rw [h1, ((Fact.out : HolonomyCentraliserProperties) D hD s).2.2.2.2.2 w hw]

theorem fibreAlgebraAngularTransport_gaugeToFibreAlgebra {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (T g₀ : GaugeAmbientAlgebra 2 2) (hw : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) {z : ℂ} (hz : z ≠ 0)
    (hT : T = torusExp (D.path.exponentsAt s) (Complex.arg z)) :
    D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (T * g₀ * star T) := by
  rw [fibreAlgebraAngularTransport_eq_fibreConj hD s hw hz, (fibreConj_apply_and_fibreCommutator_apply _ _).1, ← hT, ← gaugeToFibreAlgebra_mul_star_adjoint_fderiv.1, ← gaugeToFibreAlgebra_mul_star_adjoint_fderiv.2.1, ← gaugeToFibreAlgebra_mul_star_adjoint_fderiv.1]
end

section
variable [Fact ScaleFunctionsProperties] [Fact WeightProperties]
theorem contDiffOn_scaledCovariantDeriv {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : ContDiffOn ℝ ∞ g originComplement) : ContDiffOn ℝ ∞ (scaledCovariantDeriv y g) originComplement := by
  have hn : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖) originComplement := fun w hw => (contDiffAt_norm ℝ hw).contDiffWithinAt
  have hd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w) originComplement := hg.fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hK : ContDiffOn ℝ ∞ (fun w => commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g w)) originComplement :=
    (commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))).contDiff.comp_contDiffOn hg
  have e : scaledCovariantDeriv y g = fun w => (‖w‖ • fderiv ℝ g w 1 + (w.im / ‖w‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g w),
      ‖w‖ • fderiv ℝ g w Complex.I - (w.re / ‖w‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (g w)) := by
    funext w; exact scaledCovariantDeriv_eq y g w
  rw [e]
  refine ContDiffOn.prodMk ?_ ?_
  · exact (hn.smul (hd.clm_apply contDiffOn_const)).add (isScaledDerivBounded_im_div_norm.contDiffOn.smul hK)
  · exact (hn.smul (hd.clm_apply contDiffOn_const)).sub (isScaledDerivBounded_re_div_norm.contDiffOn.smul hK)
end
end GaugeRayLimit
end MonopoleEquations
