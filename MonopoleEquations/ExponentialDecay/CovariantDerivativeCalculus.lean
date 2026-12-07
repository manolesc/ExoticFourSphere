import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
import MonopoleEquations.GaugeRepresentations.UnitaryChart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
  {x : RealFourSpace}

theorem differentiableAt_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem covariantDerivAlong_congr (i : Fin 4) {f g : RealFourSpace → W} (h : f =ᶠ[𝓝 x] g) :
    covariantDerivAlong e Γ i f x = covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem covariantDerivAlong_add (i : Fin 4) {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    covariantDerivAlong e Γ i (fun y => f y + g y) x = covariantDerivAlong e Γ i f x + covariantDerivAlong e Γ i g x := by
  simp only [covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_add hf hg, ContinuousLinearMap.add_apply, map_add]
  abel

theorem directionalDeriv_inner (hskew : ∀ i v w, ⟪Γ x i v, w⟫ = -⟪v, Γ x i w⟫) (i : Fin 4) {u w : RealFourSpace → W}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    e.directionalDeriv i (fun y => ⟪u y, w y⟫) x = ⟪covariantDerivAlong e Γ i u x, w x⟫ + ⟪u x, covariantDerivAlong e Γ i w x⟫ := by
  have h := hu.hasFDerivAt.inner ℝ hw.hasFDerivAt
  simp only [Frame.directionalDeriv, h.fderiv, covariantDerivAlong, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, inner_add_left, inner_add_right,
    hskew]
  ring

theorem directionalDeriv_norm_sq (hskew : ∀ i v w, ⟪Γ x i v, w⟫ = -⟪v, Γ x i w⟫) (i : Fin 4) {u : RealFourSpace → W}
    (hu : DifferentiableAt ℝ u x) :
    e.directionalDeriv i (fun y => ‖u y‖ ^ 2) x = 2 * ⟪u x, covariantDerivAlong e Γ i u x⟫ := by
  have h1 : (fun y => ‖u y‖ ^ 2) = fun y => ⟪u y, u y⟫ := by
    funext y; exact (real_inner_self_eq_norm_sq (u y)).symm
  rw [h1, directionalDeriv_inner hskew i hu hu, real_inner_comm (covariantDerivAlong e Γ i u x)]
  ring
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_quaternionMul {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (a : ℍ) (v : V) : ‖P.quaternionMul a v‖ = ‖a‖ * ‖v‖ := by
  have h1 : ‖P.quaternionMul a v‖ ^ 2 = (‖a‖ * ‖v‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul,
      Quaternion.star_mul_self]
    have : ((Quaternion.normSq a : ℝ) : ℍ) = (Quaternion.normSq a) • (1 : ℍ) := by
      ext <;> simp
    rw [this, map_smul, hP.quaternionMul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, Quaternion.normSq_eq_norm_mul_self]
    ring
  have := abs_eq_abs.mpr (Or.inl rfl : ‖P.quaternionMul a v‖ = ‖P.quaternionMul a v‖ ∨ _)
  nlinarith [norm_nonneg (P.quaternionMul a v), mul_nonneg (norm_nonneg a) (norm_nonneg v),
    sq_nonneg (‖P.quaternionMul a v‖ - ‖a‖ * ‖v‖), sq_nonneg (‖P.quaternionMul a v‖ + ‖a‖ * ‖v‖)]

theorem norm_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    (v : V) : ‖P.groupAction g v‖ = ‖v‖ := by
  have h1 : ‖P.groupAction g v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul,
      Unitary.star_mul_self_of_mem hg, hP.groupAction_one, ContinuousLinearMap.one_apply,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (P.groupAction g v), norm_nonneg v]

theorem fderiv_infinitesimalAction_eq_zero {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (hcay : UnitaryChartSmoothLocalInverse) {f : V → ℝ}
    (hf : Differentiable ℝ f) (hinv : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, f (P.groupAction g v) = f v)
    (v : V) (ξ : InfinitesimalGaugeAlgebra r s) : fderiv ℝ f v (P.infinitesimalAction ξ v) = 0 := by
  obtain ⟨-, hc0, hcu, hcd, -⟩ := hcay r s
  have hact : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) (InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s)) := by
    rw [hc0]
    exact (hP.contDiff_groupAction.differentiable (by simp) 1).hasFDerivAt
  have h1 : HasFDerivAt (fun η : InfinitesimalGaugeAlgebra r s => P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η)) ((fderiv ℝ P.groupAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra) 0 :=
    hact.comp 0 hcd
  have h2 : HasFDerivAt (fun η : InfinitesimalGaugeAlgebra r s => P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η) v)
      ((((fderiv ℝ P.groupAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra)).flip v) 0 := by
    have := h1.clm_apply (hasFDerivAt_const v 0)
    simpa using this
  have hv : P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s)) v = v := by rw [hc0, hP.groupAction_one]; rfl
  have h3 : HasFDerivAt (fun η : InfinitesimalGaugeAlgebra r s => f (P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η) v))
      ((fderiv ℝ f v).comp ((((fderiv ℝ P.groupAction 1).comp InfinitesimalGaugeAlgebra.toGaugeAlgebra)).flip v)) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f v) (P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s)) v) := by
      rw [hv]; exact (hf v).hasFDerivAt
    exact hfd.comp 0 h2
  have hconst : (fun η : InfinitesimalGaugeAlgebra r s => f (P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η) v)) = fun _ => f v := by
    funext η; exact hinv _ (hcu η).1 v
  rw [hconst] at h3
  have h4 := (hasFDerivAt_const (f v) (0 : InfinitesimalGaugeAlgebra r s)).unique h3
  have h5 := congrArg (fun L => L ξ) h4
  simpa [QuaternionicRepresentation.infinitesimalAction] using h5.symm

theorem directionalDeriv_comp_of_invariant {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) (hcay : UnitaryChartSmoothLocalInverse) {f : V → ℝ}
    (hf : Differentiable ℝ f) (hinv : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, f (P.groupAction g v) = f v)
    (e : Frame) (A : GaugePotential r s) (i : Fin 4) {Φ : RealFourSpace → V} {x : RealFourSpace} (hΦ : DifferentiableAt ℝ Φ x) :
    e.directionalDeriv i (fun y => f (Φ y)) x = fderiv ℝ f (Φ x) (covariantDerivAlong e (P.gaugeConnection A) i Φ x) := by
  have h := (hf (Φ x)).hasFDerivAt.comp x hΦ.hasFDerivAt
  simp only [Frame.directionalDeriv, covariantDerivAlong, QuaternionicRepresentation.gaugeConnection, map_add]
  rw [show (fun y => f (Φ y)) = f ∘ Φ from rfl, h.fderiv, fderiv_infinitesimalAction_eq_zero hP hcay hf hinv]
  simp

theorem covariantDerivAlong_quaternionMul {P : QuaternionicRepresentation r s V} (hP : P.BracketIdentities) (e : Frame) (A : GaugePotential r s) (i : Fin 4)
    {σ : RealFourSpace → ℍ} {u : RealFourSpace → V} {x : RealFourSpace} (hσ : DifferentiableAt ℝ σ x)
    (hu : DifferentiableAt ℝ u x) :
    covariantDerivAlong e (P.gaugeConnection A) i (fun y => P.quaternionMul (σ y) (u y)) x =
      P.quaternionMul (e.directionalDeriv i σ x) (u x) + P.quaternionMul (σ x) (covariantDerivAlong e (P.gaugeConnection A) i u x) := by
  have hc : HasFDerivAt (fun y => P.quaternionMul (σ y)) (P.quaternionMul.comp (fderiv ℝ σ x)) x :=
    P.quaternionMul.hasFDerivAt.comp x hσ.hasFDerivAt
  have h := hc.clm_apply hu.hasFDerivAt
  have hr : P.infinitesimalAction (A x i) (P.quaternionMul (σ x) (u x)) = P.quaternionMul (σ x) (P.infinitesimalAction (A x i) (u x)) := by
    have := congrArg (fun L => L (u x)) (hP.infinitesimalAction_commute_quaternionMul (A x i) (σ x))
    simpa using this
  simp only [covariantDerivAlong, Frame.directionalDeriv, h.fderiv, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hr, map_add]
  abel
end

end SpinConnectionCoefficientBounds
end MonopoleEquations
