import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedDerivativeClosure
open PlanarFieldEquations

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => Prod.ext (funext fun a => by ext <;> simp)
      (funext fun b => by apply Complex.ext <;> simp) }

theorem starCLM_apply (g : GaugeAmbientAlgebra 2 2) : starCLM g = star g := rfl

theorem star_toGaugeAlgebra_torusVector (y : Fin 4 → ℝ) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · show star (imaginaryQuaternion fun k => (torusVector y) (Sum.inl (a, k))) = -(imaginaryQuaternion fun k => (torusVector y) (Sum.inl (a, k)))
    ext <;> simp [imaginaryQuaternion]
  · show star (⟨0, (torusVector y) (Sum.inr b)⟩ : ℂ) = -(⟨0, (torusVector y) (Sum.inr b)⟩ : ℂ)
    apply Complex.ext <;> simp

theorem normSq_imaginaryUnits_one : Quaternion.normSq (imaginaryUnits 1) = 1 := by
  rw [Quaternion.normSq_def']; simp [imaginaryUnits, quaternionMk]

theorem star_imaginaryUnitGauge_mul_self : star imaginaryUnitGauge * imaginaryUnitGauge = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;> simp [imaginaryUnitGauge, Quaternion.star_mul_self, normSq_imaginaryUnits_one]
  · simp [imaginaryUnitGauge]

theorem imaginaryUnitGauge_mul_star_self : imaginaryUnitGauge * star imaginaryUnitGauge = 1 := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;> simp [imaginaryUnitGauge, Quaternion.self_mul_star, normSq_imaginaryUnits_one]
  · simp [imaginaryUnitGauge]

def mulCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)

theorem mulCLM_apply (a b : GaugeAmbientAlgebra 2 2) : mulCLM a b = a * b := rfl

def commutatorTorusVector (y : Fin 4 → ℝ) : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 :=
  mulCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) - (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))

theorem commutatorTorusVector_apply (y : Fin 4 → ℝ) (x : GaugeAmbientAlgebra 2 2) :
    commutatorTorusVector y x = InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * x - x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) := rfl

theorem isOpen_compl_zero : IsOpen puncturedPlane := isOpen_compl_singleton

theorem scaledCovariantDeriv_eq (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : scaledCovariantDeriv y f z =
    (‖z‖ • fderiv ℝ f z 1 + (z.im / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * f z - f z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)),
      ‖z‖ • fderiv ℝ f z Complex.I - (z.re / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * f z - f z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))) := rfl

theorem contDiffOn_scaledCovariantDeriv (y : Fin 4 → ℝ) (f : ℂ → GaugeAmbientAlgebra 2 2) (hf : ContDiffOn ℝ ∞ f puncturedPlane) :
    ContDiffOn ℝ ∞ (scaledCovariantDeriv y f) puncturedPlane := by
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) puncturedPlane := fun z hz =>
    (contDiffAt_norm ℝ (Set.mem_compl_singleton_iff.1 hz)).contDiffWithinAt
  have hn0 : ∀ z ∈ puncturedPlane, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 (Set.mem_compl_singleton_iff.1 hz)
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z) puncturedPlane :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_compl_zero).1 hf).2
  have hc : ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * f z - f z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) puncturedPlane :=
    (contDiffOn_const.mul hf).sub (hf.mul contDiffOn_const)
  have him : ContDiffOn ℝ ∞ (fun z : ℂ => z.im / ‖z‖) puncturedPlane :=
    (Complex.imCLM.contDiff.contDiffOn).div hn hn0
  have hre : ContDiffOn ℝ ∞ (fun z : ℂ => z.re / ‖z‖) puncturedPlane :=
    (Complex.reCLM.contDiff.contDiffOn).div hn hn0
  have : scaledCovariantDeriv y f = fun z => (‖z‖ • fderiv ℝ f z 1 + (z.im / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * f z - f z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)),
      ‖z‖ • fderiv ℝ f z Complex.I - (z.re / ‖z‖) • (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * f z - f z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y))) :=
    funext fun z => scaledCovariantDeriv_eq y f z
  rw [this]
  refine ContDiffOn.prodMk ?_ ?_
  · exact (hn.smul (hd.clm_apply contDiffOn_const)).add (him.smul hc)
  · exact (hn.smul (hd.clm_apply contDiffOn_const)).sub (hre.smul hc)

end WeightedDerivativeClosure
end MonopoleEquations
