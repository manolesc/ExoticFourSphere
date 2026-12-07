import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations.GaugeTransformation
open MonopoleEquations

variable {r s : ℕ}

theorem snd_snd_mem_unitary {k : SpinGaugeMonoid r s} (h : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at h ⊢
  exact ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h.1, congrArg (fun k : SpinGaugeMonoid r s => k.2.2) h.2⟩

theorem gaugeTransform_congr_potential {e : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A x = A' x) :
    gaugeTransform e g A x = gaugeTransform e g A' x := by simp only [gaugeTransform, h]

theorem gaugeTransform_congr_eventuallyEq {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A : GaugePotential r s} {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  have hd : ∀ i, e.directionalDeriv i g x = e.directionalDeriv i g' x := fun i => Frame.directionalDeriv_congr h i
  simp only [gaugeTransform, hd, h.eq_of_nhds]

theorem gaugeTransform_const_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i : 1
  simp [gaugeTransform, InfinitesimalGaugeAlgebra.adjointAction_one]

theorem isTransition_gauge [Fact ConnectionTransitionCovariance] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U)
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) :
    IsTransition e U e U id (fun x => ((1 : ℍ), (1 : ℍ), g x)) := ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg hu).1

theorem transitionPotential_gauge_eq_gaugeTransform [Fact ConnectionTransitionCovariance] {e : Frame} {U : Set RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U)
    (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) :
    transitionPotential e id (fun x => ((1 : ℍ), (1 : ℍ), g x)) A = gaugeTransform e g A :=
  ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition he hg hu).2 A

theorem gaugePotential_mul [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] {e : Frame} {U : Set RealFourSpace} {g g' : RealFourSpace → GaugeAmbientAlgebra r s}
    (he : e.IsSmoothOn U) (hg : ContDiffOn ℝ ∞ g U) (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s))
    (hg' : ContDiffOn ℝ ∞ g' U) (hu' : ∀ x ∈ U, g' x ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) {x : RealFourSpace}
    (hx : x ∈ U) : gaugeTransform e (fun y => g y * g' y) A x = gaugeTransform e g (gaugeTransform e g' A) x := by
  have c := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp (isTransition_gauge he hg hu) (isTransition_gauge he hg' hu')).2 A x hx
  rw [transitionPotential_gauge_eq_gaugeTransform he hg hu, transitionPotential_gauge_eq_gaugeTransform he hg' hu'] at c
  have e1 : (fun y => ((1 : ℍ), (1 : ℍ), g y) * ((1 : ℍ), (1 : ℍ), g' (id y))) =
      fun y => ((1 : ℍ), (1 : ℍ), g y * g' y) := by
    funext y; simp
  rw [show (id ∘ id : RealFourSpace → RealFourSpace) = id from rfl, e1,
    transitionPotential_gauge_eq_gaugeTransform he (hg.mul hg') (fun y hy => mul_mem (hu y hy) (hu' y hy))] at c
  exact c.symm

theorem pullback_id_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W) :
    Γ.pullback id (fun _ => (1 : RealFourSpace →L[ℝ] RealFourSpace)) = Γ := by
  funext x i
  simp [Connection.pullback]

theorem frameMap_gauge_eq_one [Fact LeftRightMulIsDoubleCover] (g : RealFourSpace → GaugeAmbientAlgebra r s) :
    SpinGaugeMonoid.frameChange (fun x => ((1 : ℍ), (1 : ℍ), g x)) = fun _ => 1 := by
  funext x
  simp only [SpinGaugeMonoid.frameChange, star_one]
  exact (Fact.out : LeftRightMulIsDoubleCover).2.1

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem positiveAction_gauge (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : P.positiveAction ((1 : ℍ), (1 : ℍ), g) = P.groupAction g := by
  simp [QuaternionicRepresentation.positiveAction, hP.quaternionMul_one]

theorem isParallel_gaugeTransform [Fact ConnectionTransitionCovariance] [Fact LeftRightMulIsDoubleCover] (hP : P.IsQuaternionicUnitary) {e : Frame} {U : Set RealFourSpace}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} (he : e.IsSmoothOn U) (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) :
    IsParallel e U (P.positiveSpinorConnection e A) (P.positiveSpinorConnection e (gaugeTransform e g A)) (fun x => P.groupAction (g x)) ∧
    IsParallel e U (adjointConnection A) (adjointConnection (gaugeTransform e g A)) (fun x => InfinitesimalGaugeAlgebra.adjointAction (g x)) := by
  have h := (Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint hP (isTransition_gauge he hg hu) (A' := A)
    (A := gaugeTransform e g A) (fun x _ => by rw [transitionPotential_gauge_eq_gaugeTransform he hg hu])
  simp only [frameMap_gauge_eq_one, pullback_id_one] at h
  have e1 : (fun x => P.positiveAction ((1 : ℍ), (1 : ℍ), g x)) = fun x => P.groupAction (g x) := by
    funext x; exact positiveAction_gauge hP (g x)
  rw [e1] at h
  exact ⟨h.1, h.2.2⟩
end

theorem norm_iteratedCovariantDeriv_of_isParallel [Fact ParallelMapProperties] {W W' : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W →L[ℝ] W')} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hp : IsParallel e U Γ Γ' κ) (hu : ContDiffOn ℝ ∞ u U)
    (hκ : ∀ x ∈ U, ∀ v, ‖κ x v‖ = ‖v‖) {x : RealFourSpace} (hx : x ∈ U) (k : ℕ) :
    ‖iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) x‖ = ‖iteratedCovariantDerivTensor e Γ k u x‖ := by
  have h := ((Fact.out : ParallelMapProperties).iteratedCovariantDeriv_map_eq he hΓ hp hu x hx k).1
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, hκ x hx]

theorem exp_unitary_conj {K : GaugeAmbientAlgebra r s} (hK : K ∈ unitary (GaugeAmbientAlgebra r s)) (X : GaugeAmbientAlgebra r s) :
    NormedSpace.exp (K * X * star K) = K * NormedSpace.exp X * star K := by
  let +nondep : NormedAlgebra ℚ (GaugeAmbientAlgebra r s) := .restrictScalars ℚ ℝ (GaugeAmbientAlgebra r s)
  exact NormedSpace.exp_units_conj (Unitary.toUnits ⟨K, hK⟩) X

theorem contDiff_exp : ContDiff ℝ ∞ (NormedSpace.exp : GaugeAmbientAlgebra r s → GaugeAmbientAlgebra r s) :=
  contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

end MonopoleEquations.GaugeTransformation
