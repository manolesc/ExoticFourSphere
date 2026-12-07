import MonopoleEquations.ThinTubeGluing.UnitarizingMap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitarizingGaugeMap
open PlanarFieldEquations DeckPeriodicTubeSolutions UnitaryDeviationRemoval

theorem gaugeTransform_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} {P P' : GaugePotential 2 2} {x : RealFourSpace} (hg : g' =ᶠ[𝓝 x] g)
    (hP : P' x = P x) : gaugeTransform e g' P' x = gaugeTransform e g P x := by
  simp only [gaugeTransform, Frame.directionalDeriv, hg.fderiv_eq, hg.eq_of_nhds, hP]

theorem fieldGaugeTransform_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (c : RealFourSpace → FieldSpace) {x : RealFourSpace} (hg : g' =ᶠ[𝓝 x] g) :
    fieldGaugeTransform e g' c x = fieldGaugeTransform e g c x := by
  refine congrArg (WithLp.toLp 2) (Prod.ext (gaugeTransform_congr e hg rfl) ?_)
  show bifundamentalDoubletFirstRep.groupAction (g' x) (c x).snd = bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd
  rw [hg.eq_of_nhds]

theorem fieldGaugeTransform_comp_of_mul_eq (e : Frame) {U : Set RealFourSpace} (hU : IsOpen U) (he : e.IsSmoothOn U) {S : RealFourSpace → FieldSpace}
    (hS : ContDiffOn ℝ ∞ S U) {G u t : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G U) (hu : IsSmoothUnitaryOn u U)
    (ht : ∀ z ∈ U, u z * G z = t z) {x : RealFourSpace} (hx : x ∈ U) :
    fieldGaugeTransform e u (fieldGaugeTransform e G S) x = fieldGaugeTransform e t S x := by
  have hA : ContDiffOn ℝ ∞ (potentialPart S) U := (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hS
  have gc := (Fact.out : CurvatureGaugeCovariant) 2 2 e U (potentialPart S) G he hA hG
  have h1 := gc.2.2.2.1 u hu hx
  have hev : (fun z => u z * G z) =ᶠ[𝓝 x] t := by
    filter_upwards [hU.mem_nhds hx] with z hz using ht z hz
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · show gaugeTransform e u (gaugeTransform e G (potentialPart S)) x = gaugeTransform e t (potentialPart S) x
    rw [h1]
    exact gaugeTransform_congr e hev rfl
  · show bifundamentalDoubletFirstRep.groupAction (u x) (bifundamentalDoubletFirstRep.groupAction (G x) (S x).snd) = bifundamentalDoubletFirstRep.groupAction (t x) (S x).snd
    rw [← groupAction_mul_apply, ht x hx]

theorem fieldGaugeTransform_one (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : fieldGaugeTransform e (fun _ => 1) c x = c x := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) |>.trans rfl
  · show gaugeTransform e (fun _ => 1) (potentialPart c) x = (c x).fst
    ext i : 1
    simp [gaugeTransform, Frame.directionalDeriv, InfinitesimalGaugeAlgebra.adjointAction_one, potentialPart]
  · show bifundamentalDoubletFirstRep.groupAction 1 (c x).snd = (c x).snd
    exact bifundamentalDoubletFirstRep_groupAction_one _

theorem fieldGaugeTransform_ineffectiveKernel_mul [Fact CoverCoordinateDeckProperties] (e : Frame) {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (c : RealFourSpace → FieldSpace) {x : RealFourSpace}
    (hd : DifferentiableAt ℝ g x) (hu : g x ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    fieldGaugeTransform e (fun z => γ * g z) c x = fieldGaugeTransform e g c x := by
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
  · show gaugeTransform e (fun z => γ * g z) (potentialPart c) x = gaugeTransform e g (potentialPart c) x
    have hf : fderiv ℝ (fun z => γ * g z) x = γ • fderiv ℝ g x := fderiv_const_mul hd γ
    ext i : 1
    simp only [gaugeTransform, Frame.directionalDeriv, hf, InfinitesimalGaugeAlgebra.adjointAction_mul, adjointAction_eq_one_of_mem_ineffectiveKernel hγ, one_mul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      star_mul]
    congr 2
    have key : ∀ D : GaugeAmbientAlgebra 2 2, γ * (D * (star (g x) * star γ)) = D * star (g x) := fun D => by
      rw [mul_comm_of_mem_ineffectiveKernel hγ (D * (star (g x) * star γ)), mul_assoc, mul_assoc,
        Unitary.star_mul_self_of_mem (mem_unitary_of_mem_ineffectiveKernel hγ), mul_one]
    rw [mul_assoc]; exact key _
  · show bifundamentalDoubletFirstRep.groupAction (γ * g x) (c x).snd = bifundamentalDoubletFirstRep.groupAction (g x) (c x).snd
    rw [groupAction_mul_apply, groupAction_eq_self_of_mem_ineffectiveKernel hγ]

theorem eq_of_fieldGaugeTransform_eq (e : Frame) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (hu : g x ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h : fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x) : c x = c' x := by
  have h' := congrArg WithLp.ofLp h
  simp only [fieldGaugeTransform] at h'
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  simp only at h1 h2
  have e2 : (c x).snd = (c' x).snd := by
    have := congrArg (bifundamentalDoubletFirstRep.groupAction (star (g x))) h2
    rwa [groupAction_star_groupAction hu, groupAction_star_groupAction hu] at this
  have e1 : (c x).fst = (c' x).fst := by
    ext i : 1
    have := congrArg (fun A => A i) h1
    simp only [gaugeTransform, potentialPart, PiLp.toLp_apply, sub_left_inj] at this
    have := congrArg (InfinitesimalGaugeAlgebra.adjointAction (star (g x))) this
    rwa [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, ← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
      Unitary.star_mul_self_of_mem hu, InfinitesimalGaugeAlgebra.adjointAction_one] at this
  exact WithLp.ofLp_injective 2 (Prod.ext e1 e2)

end UnitarizingGaugeMap
end MonopoleEquations
