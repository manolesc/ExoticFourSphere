import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraGaugeEmbedding

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
variable (hL : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary)
include hL hP

theorem mk_parts (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) :
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).gaugePart = g ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).adjointPart = a ∧
    (FibreAlgebra.mk g a p m : FibreAlgebra r s V).positivePart = p ∧ (FibreAlgebra.mk g a p m : FibreAlgebra r s V).negativePart = m :=
  (hL r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m

theorem fibreAlgebra_ext {w w' : FibreAlgebra r s V} (h1 : w.gaugePart = w'.gaugePart) (h2 : w.adjointPart = w'.adjointPart) (h3 : w.positivePart = w'.positivePart)
    (h4 : w.negativePart = w'.negativePart) : w = w' := by
  have e := (hL r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← e w, ← e w', h1, h2, h3, h4]

theorem mul_parts (w w' : FibreAlgebra r s V) : (w.mul w').gaugePart = w.gaugePart * w'.gaugePart ∧ (w.mul w').adjointPart = w.adjointPart * w'.adjointPart ∧
    (w.mul w').positivePart = w.positivePart * w'.positivePart ∧ (w.mul w').negativePart = w.negativePart * w'.negativePart :=
  mk_parts hL hP _ _ _ _

theorem fibreAlgebra_mul_add (w w₁ w₂ : FibreAlgebra r s V) : w.mul (w₁ + w₂) = w.mul w₁ + w.mul w₂ := by
  obtain ⟨Lm, hLm⟩ := (hL r s V P hP).1
  simp only [← hLm, map_add]

theorem fibreAlgebra_add_mul (w₁ w₂ w : FibreAlgebra r s V) : (w₁ + w₂).mul w = w₁.mul w + w₂.mul w := by
  obtain ⟨Lm, hLm⟩ := (hL r s V P hP).1
  simp only [← hLm, map_add, ContinuousLinearMap.add_apply]

theorem fibreAlgebra_sub_mul (w₁ w₂ w : FibreAlgebra r s V) : (w₁ - w₂).mul w = w₁.mul w - w₂.mul w := by
  obtain ⟨Lm, hLm⟩ := (hL r s V P hP).1
  simp only [← hLm, map_sub, ContinuousLinearMap.sub_apply]

theorem infinitesimalToFibreAlgebra_add (ξ η : InfinitesimalGaugeAlgebra r s) : P.infinitesimalToFibreAlgebra (ξ + η) = P.infinitesimalToFibreAlgebra ξ + P.infinitesimalToFibreAlgebra η := by
  obtain ⟨Lj, hLj⟩ := (hL r s V P hP).2.2.2.2.2.2.2.2.2.2.1
  simp only [← hLj, map_add]

theorem infinitesimalToFibreAlgebra_sub (ξ η : InfinitesimalGaugeAlgebra r s) : P.infinitesimalToFibreAlgebra (ξ - η) = P.infinitesimalToFibreAlgebra ξ - P.infinitesimalToFibreAlgebra η := by
  obtain ⟨Lj, hLj⟩ := (hL r s V P hP).2.2.2.2.2.2.2.2.2.2.1
  simp only [← hLj, map_sub]

theorem gaugeToFibreAlgebra_parts_eq (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).gaugePart = g ∧ (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g ∧ (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g ∧
    (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g :=
  mk_parts hL hP _ _ _ _

theorem infinitesimalToFibreAlgebra_parts_eq (ξ : InfinitesimalGaugeAlgebra r s) : (P.infinitesimalToFibreAlgebra ξ).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ ∧ (P.infinitesimalToFibreAlgebra ξ).adjointPart = InfinitesimalGaugeAlgebra.bracket ξ ∧
    (P.infinitesimalToFibreAlgebra ξ).positivePart = P.infinitesimalAction ξ ∧ (P.infinitesimalToFibreAlgebra ξ).negativePart = P.infinitesimalAction ξ :=
  mk_parts hL hP _ _ _ _

theorem quaternionMul_commute_gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) (p₁ p₂ : ℍ) :
    (FibreAlgebra.mk 0 0 (P.quaternionMul p₁) (P.quaternionMul p₂) : FibreAlgebra r s V).mul (P.gaugeToFibreAlgebra g) =
      (P.gaugeToFibreAlgebra g).mul (FibreAlgebra.mk 0 0 (P.quaternionMul p₁) (P.quaternionMul p₂)) := by
  obtain ⟨k1, k2, k3, k4⟩ := mk_parts hL hP (0 : GaugeAmbientAlgebra r s) 0 (P.quaternionMul p₁) (P.quaternionMul p₂)
  obtain ⟨t1, t2, t3, hquat⟩ := gaugeToFibreAlgebra_parts_eq hL hP (P := P) g
  obtain ⟨a1, a2, a3, a4⟩ := mul_parts hL hP (FibreAlgebra.mk 0 0 (P.quaternionMul p₁) (P.quaternionMul p₂) : FibreAlgebra r s V) (P.gaugeToFibreAlgebra g)
  obtain ⟨b1, b2, b3, b4⟩ := mul_parts hL hP (P.gaugeToFibreAlgebra g) (FibreAlgebra.mk 0 0 (P.quaternionMul p₁) (P.quaternionMul p₂) : FibreAlgebra r s V)
  refine fibreAlgebra_ext hL hP ?_ ?_ ?_ ?_
  · rw [a1, b1, k1]; simp
  · rw [a2, b2, k2]; simp
  · rw [a3, b3, k3, t3, hP.groupAction_commute_quaternionMul]
  · rw [a4, b4, k4, hquat, hP.groupAction_commute_quaternionMul]

end

end FibreAlgebraGaugeEmbedding
end MonopoleEquations

namespace MonopoleEquations
namespace FibreAlgebraGaugeEmbedding
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V}

section
variable (hL : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (hW : FibreAlgebraGaugeGroupProperties)
include hL hP

theorem fibreAlgebra_mk_add (g g' : GaugeAmbientAlgebra r s) (a a' : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p p' m m' : V →L[ℝ] V) :
    (FibreAlgebra.mk (g + g') (a + a') (p + p') (m + m') : FibreAlgebra r s V) = FibreAlgebra.mk g a p m + FibreAlgebra.mk g' a' p' m' := by
  obtain ⟨L, hLk⟩ := (hL r s V P hP).2.2.2.2.2.2.2.2.1
  have h := map_add L (g, a, p, m) (g', a', p', m')
  simp only [hLk, Prod.mk_add_mk] at h
  exact h

include hW

theorem gaugeToFibreAlgebra_conj_and_fderiv : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ ξ, (P.gaugeToFibreAlgebra g).mul (P.infinitesimalToFibreAlgebra ξ) = (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ)).mul (P.gaugeToFibreAlgebra g) ∧
    ∀ h : GaugeAmbientAlgebra r s, (fderiv ℝ P.gaugeToFibreAlgebra g (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g)) = (P.infinitesimalToFibreAlgebra ξ).mul (P.gaugeToFibreAlgebra g) := by
  obtain ⟨Lm, hLm⟩ := (hL r s V P hP).1
  exact (hW r s V P hP Lm hLm).2.2.2.2.2.2.2

theorem fderiv_gaugeToFibreAlgebra_comp {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {w : RealFourSpace → FibreAlgebra r s V} (hw : ∀ y ∈ U, w y = P.gaugeToFibreAlgebra (g y))
    {x : RealFourSpace} (hx : x ∈ U) (v : RealFourSpace) :
    fderiv ℝ w x v = (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x v * star (g x)))).mul (P.gaugeToFibreAlgebra (g x)) := by
  have htup : ContDiff ℝ ∞ P.gaugeToFibreAlgebra := (hL r s V P hP).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hn : U ∈ 𝓝 x := hU.mem_nhds hx
  have hev : w =ᶠ[𝓝 x] P.gaugeToFibreAlgebra ∘ g := Filter.eventually_of_mem hn fun y hy => hw y hy
  have hgd : DifferentiableAt ℝ g x := (hg.contDiffAt hn).differentiableAt (by simp)
  have htd : DifferentiableAt ℝ P.gaugeToFibreAlgebra (g x) := htup.differentiable (by simp) _
  rw [hev.fderiv_eq, fderiv_comp x htd hgd, ContinuousLinearMap.comp_apply]
  have hux : g x ∈ unitary (GaugeAmbientAlgebra r s) := hu x hx
  have sk := (star_fderiv_mul_star_eq_neg_of_unitary hgd.hasFDerivAt (Filter.eventually_of_mem hn hu) v).1
  have hδ : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x v * star (g x))) * g x = fderiv ℝ g x v := by
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg sk, mul_assoc, Unitary.star_mul_self_of_mem hux, mul_one]
  have key := (gaugeToFibreAlgebra_conj_and_fderiv hL hP hW (g x) hux (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x v * star (g x)))).2 0
  rw [hδ] at key
  exact key

theorem exists_covDeriv_gaugeToFibreAlgebra_eq_mul {U : Set RealFourSpace} (hU : IsOpen U) {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ContDiffOn ℝ ∞ g U)
    (hu : ∀ y ∈ U, g y ∈ unitary (GaugeAmbientAlgebra r s)) {w : RealFourSpace → FibreAlgebra r s V} (hw : ∀ y ∈ U, w y = P.gaugeToFibreAlgebra (g y))
    (e : Frame) (A : GaugePotential r s) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    ∃ η, P.fibreAlgebraCovariantDeriv e A w x i = (P.infinitesimalToFibreAlgebra η).mul (P.gaugeToFibreAlgebra (g x)) := by
  have hux := hu x hx
  refine ⟨InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g x (e.basisVector i x) * star (g x)) + A x i - InfinitesimalGaugeAlgebra.adjointAction (g x) (A x i), ?_⟩
  have h0 : P.fibreAlgebraCovariantDeriv e A w x i = e.directionalDeriv i w x +
      ((FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i)).mul (w x) -
        (w x).mul (FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i))) := rfl
  have hJ : (FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i) : FibreAlgebra r s V) =
      P.infinitesimalToFibreAlgebra (A x i) + FibreAlgebra.mk 0 0 (P.quaternionMul (e.selfDualConnectionForm x i)) (P.quaternionMul (e.antiSelfDualConnectionForm x i)) := by
    have h := fibreAlgebra_mk_add hL hP (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) 0 (InfinitesimalGaugeAlgebra.bracket (A x i)) 0 (P.infinitesimalAction (A x i)) (P.quaternionMul (e.selfDualConnectionForm x i))
      (P.infinitesimalAction (A x i)) (P.quaternionMul (e.antiSelfDualConnectionForm x i))
    simp only [add_zero] at h
    rw [show P.infinitesimalToFibreAlgebra (A x i) = FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (InfinitesimalGaugeAlgebra.bracket (A x i)) (P.infinitesimalAction (A x i)) (P.infinitesimalAction (A x i)) from rfl,
      ← h]
    simp only [adjointConnection, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.negativeSpinorConnection, add_comm]
  rw [h0, show e.directionalDeriv i w x = fderiv ℝ w x (e.basisVector i x) from rfl, fderiv_gaugeToFibreAlgebra_comp hL hP hW hU hg hu hw hx,
    hw x hx, hJ, fibreAlgebra_add_mul hL hP, fibreAlgebra_mul_add hL hP, quaternionMul_commute_gaugeToFibreAlgebra hL hP, infinitesimalToFibreAlgebra_sub hL hP, infinitesimalToFibreAlgebra_add hL hP,
    fibreAlgebra_sub_mul hL hP, fibreAlgebra_add_mul hL hP, (gaugeToFibreAlgebra_conj_and_fderiv hL hP hW (g x) hux (A x i)).1]
  abel

theorem infinitesimal_mul_gauge_eq_gauge_mul_sub {g : GaugeAmbientAlgebra r s} (hu : g ∈ unitary (GaugeAmbientAlgebra r s)) (η ξ : InfinitesimalGaugeAlgebra r s) :
    (P.infinitesimalToFibreAlgebra η).mul (P.gaugeToFibreAlgebra g) = (P.gaugeToFibreAlgebra g).mul (P.infinitesimalToFibreAlgebra ξ) -
      (P.infinitesimalToFibreAlgebra ((P.gaugeToFibreAlgebra g).adjointPart ξ + -InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((P.infinitesimalToFibreAlgebra η).mul (P.gaugeToFibreAlgebra g)).gaugePart * star (P.gaugeToFibreAlgebra g).gaugePart))).mul (P.gaugeToFibreAlgebra g) := by
  rw [(mul_parts hL hP _ _).1, (gaugeToFibreAlgebra_parts_eq hL hP g).1, (gaugeToFibreAlgebra_parts_eq hL hP g).2.1, (infinitesimalToFibreAlgebra_parts_eq hL hP η).1, mul_assoc,
    Unitary.mul_star_self_of_mem hu, mul_one, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, ← sub_eq_add_neg, infinitesimalToFibreAlgebra_sub hL hP,
    fibreAlgebra_sub_mul hL hP, (gaugeToFibreAlgebra_conj_and_fderiv hL hP hW g hu ξ).1]
  abel

end
end FibreAlgebraGaugeEmbedding
end MonopoleEquations
