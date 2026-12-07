import MonopoleEquations.SectionSpacesAndFibreAlgebras.ScaledMomentMapLinearity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace WeightedPerturbationExtension

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def toContinuousBilinear {A A' C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [NormedAddCommGroup C]
    [NormedSpace ℝ C] (F : A →ₗ[ℝ] A' →ₗ[ℝ] C) : A →L[ℝ] A' →L[ℝ] C :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (A' →ₗ[ℝ] C) ≃ₗ[ℝ] (A' →L[ℝ] C)).toLinearMap ∘ₗ F)
theorem continuousBilinear_apply {A A' C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'] [NormedAddCommGroup C]
    [NormedSpace ℝ C] (F : A →ₗ[ℝ] A' →ₗ[ℝ] C) (a : A) (b : A') : toContinuousBilinear F a b = F a b := rfl

def sndComponentMap (π : V →L[ℝ] V) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V := orthogonalSumProd 0 (π ∘L orthogonalSumSnd _ _)
theorem sndComponentMap_fst (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) : (sndComponentMap π w).fst = 0 := by simp [sndComponentMap, orthogonalSumProd]
theorem sndComponentMap_snd (π : V →L[ℝ] V) (w : ConfigurationFibre r s V) : (sndComponentMap π w).snd = π w.snd := by simp [sndComponentMap, orthogonalSumProd]

def quadraticTermBilinear (P : QuaternionicRepresentation r s V) (π : V →L[ℝ] V) (f : GaugeFactor r s) : ConfigurationFibre r s V →L[ℝ] ConfigurationFibre r s V →L[ℝ] EquationFibre r s V :=
  toContinuousBilinear (LinearMap.mk₂ ℝ (fun u v => (WithLp.toLp 2 (P.scaledMomentMap (factorIndicator f) (π u.snd) v.snd, 0) : EquationFibre r s V))
    (fun u u' v => by apply WithLp.ofLp_injective; ext <;> simp [scaledMomentMap_add_left])
    (fun k u v => by apply WithLp.ofLp_injective; ext <;> simp [scaledMomentMap_smul_left])
    (fun u v v' => by apply WithLp.ofLp_injective; ext <;> simp [scaledMomentMap_add_right])
    (fun k u v => by apply WithLp.ofLp_injective; ext <;> simp [scaledMomentMap_smul_right]))
theorem quadraticTermBilinear_apply (P : QuaternionicRepresentation r s V) (π : V →L[ℝ] V) (f : GaugeFactor r s) (u v : ConfigurationFibre r s V) :
    quadraticTermBilinear P π f u v = WithLp.toLp 2 (P.scaledMomentMap (factorIndicator f) (π u.snd) v.snd, 0) := rfl

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜)

theorem map_quaternion_of_isEquivariantProjection {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (p : ℍ) (v : V) : π (P.quaternionMul p v) = P.quaternionMul p (π v) := by
  rw [← ContinuousLinearMap.mul_apply, hπ.2.2.1, ContinuousLinearMap.mul_apply]
theorem map_groupAction_of_isEquivariantProjection {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (g : GaugeAmbientAlgebra r s) (v : V) :
    π (P.groupAction g v) = P.groupAction g (π v) := by
  rw [← ContinuousLinearMap.mul_apply, hπ.2.2.2, ContinuousLinearMap.mul_apply]
theorem map_liftedAction_of_isEquivariantProjection {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (k : SpinGaugeMonoid r s) (v : V) :
    π (P.positiveAction k v) = P.positiveAction k (π v) := by
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, map_quaternion_of_isEquivariantProjection hπ, map_groupAction_of_isEquivariantProjection hπ]

theorem sndComponentMap_isHom_of_isEquivariantProjection {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) : B.configCocycle.IsConstantBundleMap B.configCocycle (sndComponentMap π) := by
  intro a b x hx
  ext w : 1
  apply WithLp.ofLp_injective
  ext
  · simp [sndComponentMap, orthogonalSumProd, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.cotangentTensorCocycle]
  · simp [sndComponentMap, orthogonalSumProd, LiftedPrincipalBundle.configCocycle, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.positiveActionCocycle, map_liftedAction_of_isEquivariantProjection hπ]

theorem quadraticTermBilinear_transition_eq (hTE : FieldEquationTransitionCovariance) (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (hπ : P.IsEquivariantProjection π) (f : GaugeFactor r s) :
    ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, quadraticTermBilinear P π f (B.configCocycle a b x v) (B.configCocycle a b x w) = B.equationCocycle a b x (quadraticTermBilinear P π f v w) := by
  intro a b x hx v w
  have hT := (hTE.norm_action_of_mem_unitary hP (B.liftedTransition_mem_unitary a b x hx)).2.2.2.2.2.2.2
  apply WithLp.ofLp_injective
  ext
  · simp [quadraticTermBilinear_apply, LiftedPrincipalBundle.configCocycle, LiftedPrincipalBundle.equationCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, LiftedPrincipalBundle.positiveActionCocycle, LiftedPrincipalBundle.selfDualCocycle, LiftedPrincipalBundle.adjointCocycle, map_liftedAction_of_isEquivariantProjection hπ, hT, SpinGaugeMonoid.gaugePart]
  · simp [quadraticTermBilinear_apply, LiftedPrincipalBundle.configCocycle, LiftedPrincipalBundle.equationCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd]
end
