import MonopoleEquations.WeightedAnalysis.WeightedSqNormGaugeFixing
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeGroup
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeActionFreeness

theorem apply_eq_apply_one_of_map_commutator_eq_zero {G : ℂ → GaugeAmbientAlgebra 2 2} (hG : ContDiffOn ℝ ∞ G originComplement) (A B : ℂ → GaugeAmbientAlgebra 2 2)
    (h1 : ∀ z ∈ originComplement, derivAlongReal G z = G z * A z - A z * G z) (h2 : ∀ z ∈ originComplement, derivAlongImag G z = G z * B z - B z * G z)
    (hl : Tendsto G (cocompact ℂ) (𝓝 1)) (L : GaugeAmbientAlgebra 2 2 →L[ℝ] ℝ) (hL : ∀ x y, L (x * y - y * x) = 0) :
    ∀ z ∈ originComplement, L (G z) = L 1 := by
  refine eq_of_fderiv_eq_zero_of_tendsto_cocompact (f := fun z => L (G z)) (L.differentiable.comp_differentiableOn (hG.differentiableOn (by simp)))
    (fun z hz => ?_) (fun z hz => ?_) ((L.continuous.tendsto _).comp hl)
  · have hd : HasFDerivAt (fun x => L (G x)) (L.comp (fderiv ℝ G z)) z :=
      L.hasFDerivAt.comp z (differentiableAt_of_contDiffOn_puncturedPlane hG hz).hasFDerivAt
    rw [hd.fderiv]
    have := h1 z hz
    simp only [derivAlongReal] at this
    simp [this, hL]
  · have hd : HasFDerivAt (fun x => L (G x)) (L.comp (fderiv ℝ G z)) z :=
      L.hasFDerivAt.comp z (differentiableAt_of_contDiffOn_puncturedPlane hG hz).hasFDerivAt
    rw [hd.fderiv]
    have := h2 z hz
    simp only [derivAlongImag] at this
    simp [this, hL]

def quaternionComponentReCLM (a : Fin 2) : GaugeAmbientAlgebra 2 2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => (x.1 a).re
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }
def complexComponentReCLM (b : Fin 2) : GaugeAmbientAlgebra 2 2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => (x.2 b).re
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }

theorem quaternionComponentReCLM_commutator (a : Fin 2) (x y : GaugeAmbientAlgebra 2 2) : quaternionComponentReCLM a (x * y - y * x) = 0 := by
  show ((x * y - y * x).1 a).re = 0
  simp only [Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply, Quaternion.re_sub, Quaternion.re_mul]
  ring
theorem complexComponentReCLM_commutator (b : Fin 2) (x y : GaugeAmbientAlgebra 2 2) : complexComponentReCLM b (x * y - y * x) = 0 := by
  show ((x * y - y * x).2 b).re = 0
  simp only [Prod.snd_sub, Prod.snd_mul, Pi.sub_apply, Pi.mul_apply, mul_comm (x.2 b), sub_self, Complex.zero_re]

theorem eq_one_of_unitary_of_components_eq_one {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ha : ∀ a, quaternionComponentReCLM a g = 1) (hb : ∀ b, complexComponentReCLM b g = 1) :
    g = 1 := by
  rw [mem_unitary_iff] at hg
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · have hn := quaternion_norm_sq_eq_coords (g.1 a)
    rw [hg.1 a] at hn
    have hr : (g.1 a).re = 1 := ha a
    rw [hr] at hn
    have hi : (g.1 a).imI = 0 := by nlinarith [sq_nonneg (g.1 a).imI, sq_nonneg (g.1 a).imJ, sq_nonneg (g.1 a).imK]
    have hj : (g.1 a).imJ = 0 := by nlinarith [sq_nonneg (g.1 a).imI, sq_nonneg (g.1 a).imJ, sq_nonneg (g.1 a).imK]
    have hk : (g.1 a).imK = 0 := by nlinarith [sq_nonneg (g.1 a).imI, sq_nonneg (g.1 a).imJ, sq_nonneg (g.1 a).imK]
    ext <;> simp [hr, hi, hj, hk]
  · have hn : ‖g.2 b‖ ^ 2 = (g.2 b).re * (g.2 b).re + (g.2 b).im * (g.2 b).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hg.2 b] at hn
    have hr : (g.2 b).re = 1 := hb b
    rw [hr] at hn
    have hi : (g.2 b).im = 0 := by nlinarith [sq_nonneg (g.2 b).im]
    apply Complex.ext <;> simp [hr, hi]

end GaugeActionFreeness
end MonopoleEquations
