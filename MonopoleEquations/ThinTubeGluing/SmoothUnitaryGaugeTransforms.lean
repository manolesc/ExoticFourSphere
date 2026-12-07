import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
import MonopoleEquations.ThinTubeGluing.DeformationSymbolAnticommutation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace GaugeTransformEquivariance

theorem fieldSymmetryAction_fst (k : SpinGaugeMonoid 2 2) (v : FieldSpace) :
    (fieldSymmetryAction k v).fst = pullbackTensorMap (leftRightMulCLM (star k.1) (star k.2.1)) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) v.fst := rfl
theorem fieldSymmetryAction_snd (k : SpinGaugeMonoid 2 2) (v : FieldSpace) : (fieldSymmetryAction k v).snd = bifundamentalDoubletFirstRep.positiveAction k v.snd := rfl

theorem fieldSpace_ext {a b : FieldSpace} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem gaugeTransform_const (e : Frame) (a : GaugeAmbientAlgebra 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) (i : Fin 4) :
    gaugeTransform e (fun _ => a) A x i = InfinitesimalGaugeAlgebra.adjointAction a (A x i) := by
  simp [gaugeTransform]

theorem gaugeTransform_apply_congr (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {A A' : GaugePotential 2 2} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by
  simp only [gaugeTransform, h]

theorem gaugeTransform_apply_congr_of_eqOn (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hg : EqOn g g' U) (A : GaugePotential 2 2) {x : RealFourSpace} (hx : x ∈ U) :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  have h1 : g =ᶠ[𝓝 x] g' := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hg
  simp only [gaugeTransform, Frame.directionalDeriv, h1.fderiv_eq, hg hx]

theorem adjointAction_cotangentTensorMap (a : GaugeAmbientAlgebra 2 2) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : GaugeAlgebra →L[ℝ] GaugeAlgebra) (w : CotangentTensor GaugeAlgebra) (i : Fin 4) :
    InfinitesimalGaugeAlgebra.adjointAction a (pullbackTensorMap O κ w i) = pullbackTensorMap O (InfinitesimalGaugeAlgebra.adjointAction a ∘L κ) w i := by
  simp [map_sum, map_smul]

theorem isSmoothUnitaryOn_const {U : Set RealFourSpace} {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsSmoothUnitaryOn (fun _ => a) U := ⟨contDiffOn_const, fun _ _ => ha⟩

theorem isSmoothUnitaryOn_mul {U : Set RealFourSpace} {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) (hg' : IsSmoothUnitaryOn g' U) :
    IsSmoothUnitaryOn (fun x => g x * g' x) U :=
  ⟨hg.contDiffOn.mul hg'.contDiffOn, fun x hx => mul_mem (hg.mem_unitary x hx) (hg'.mem_unitary x hx)⟩

theorem isSmoothUnitaryOn_comp {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {ψ : RealFourSpace → RealFourSpace} (hg : IsSmoothUnitaryOn g U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hm : MapsTo ψ U U) : IsSmoothUnitaryOn (g ∘ ψ) U :=
  ⟨hg.contDiffOn.comp hψ hm, fun x hx => hg.mem_unitary _ (hm hx)⟩

theorem star_smul_quaternion (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨star_smul_quaternion⟩

theorem contDiff_star : ContDiff ℝ ∞ (star : GaugeAmbientAlgebra 2 2 → GaugeAmbientAlgebra 2 2) :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) :
    IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨contDiff_star.comp_contDiffOn hg.contDiffOn, fun x hx => Unitary.star_mem (hg.mem_unitary x hx)⟩

end GaugeTransformEquivariance
end MonopoleEquations
