import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace LinearUnitarizer

abbrev infinitesimalOrbitMap (Ψ : MatterSpace) : GaugeAlgebra →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.infinitesimalAction.flip Ψ

def adjointCLM : (GaugeAlgebra →L[ℝ] MatterSpace) →L[ℝ] (MatterSpace →L[ℝ] GaugeAlgebra) := LinearMap.toContinuousLinearMap
  { toFun := fun A => ContinuousLinearMap.adjoint A
    map_add' := fun A B => by simp
    map_smul' := fun c A => by simp }

theorem adjointCLM_apply (A : GaugeAlgebra →L[ℝ] MatterSpace) : adjointCLM A = ContinuousLinearMap.adjoint A := rfl

theorem inner_adjointCLM_infinitesimalOrbitMap (Ψ : MatterSpace) (ξ : GaugeAlgebra) (w : MatterSpace) : ⟪ξ, adjointCLM (infinitesimalOrbitMap Ψ) w⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ Ψ, w⟫ := by
  rw [adjointCLM_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

def adjointActionComp (p : MatterSpace × MatterSpace) : GaugeAlgebra →L[ℝ] GaugeAlgebra := adjointCLM (infinitesimalOrbitMap p.1) ∘L infinitesimalOrbitMap p.2

theorem linearUnitarizer_eq (Ψ Φ : MatterSpace) : linearUnitarizer Ψ Φ = (adjointActionComp (Ψ, Φ)).inverse ∘L adjointCLM (infinitesimalOrbitMap Ψ) := rfl

theorem adjointActionComp_apply (p : MatterSpace × MatterSpace) (ξ : GaugeAlgebra) : adjointActionComp p ξ = adjointCLM (infinitesimalOrbitMap p.1) (bifundamentalDoubletFirstRep.infinitesimalAction ξ p.2) := rfl

def invertibleAdjointActionSet : Set (MatterSpace × MatterSpace) := adjointActionComp ⁻¹' Set.range ((↑) : (GaugeAlgebra ≃L[ℝ] GaugeAlgebra) → GaugeAlgebra →L[ℝ] GaugeAlgebra)

theorem contDiff_adjointCLM_infinitesimalOrbitMap : ContDiff ℝ ∞ fun p : MatterSpace × MatterSpace => adjointCLM (infinitesimalOrbitMap p.1) :=
  (adjointCLM.comp (bifundamentalDoubletFirstRep.infinitesimalAction.flip.comp (ContinuousLinearMap.fst ℝ MatterSpace MatterSpace))).contDiff

theorem contDiff_adjointActionComp : ContDiff ℝ ∞ adjointActionComp :=
  contDiff_adjointCLM_infinitesimalOrbitMap.clm_comp (bifundamentalDoubletFirstRep.infinitesimalAction.flip.comp (ContinuousLinearMap.snd ℝ MatterSpace MatterSpace)).contDiff

theorem isOpen_invertibleAdjointActionSet : IsOpen invertibleAdjointActionSet := ContinuousLinearEquiv.isOpen.preimage contDiff_adjointActionComp.continuous

theorem contDiffOn_linearUnitarizer : ContDiffOn ℝ ∞ (fun p : MatterSpace × MatterSpace => linearUnitarizer p.1 p.2) invertibleAdjointActionSet := by
  intro p hp
  obtain ⟨e, he⟩ := hp
  have h1 : ContDiffAt ℝ ∞ (fun q : MatterSpace × MatterSpace => (adjointActionComp q).inverse) p := by
    have := contDiffAt_map_inverse (n := ∞) e
    rw [he] at this
    exact this.comp p contDiff_adjointActionComp.contDiffAt
  exact (h1.clm_comp contDiff_adjointCLM_infinitesimalOrbitMap.contDiffAt).contDiffWithinAt

theorem adjointActionComp_linearUnitarizer {p : MatterSpace × MatterSpace} (hp : p ∈ invertibleAdjointActionSet) (φ : MatterSpace) : adjointActionComp p (linearUnitarizer p.1 p.2 φ) = adjointCLM (infinitesimalOrbitMap p.1) φ := by
  obtain ⟨e, he⟩ := hp
  rw [linearUnitarizer_eq, Prod.mk.eta, ← he, ContinuousLinearMap.inverse_equiv]
  simp

theorem isSlice_sub_infinitesimalAction_linearUnitarizer {p : MatterSpace × MatterSpace} (hp : p ∈ invertibleAdjointActionSet) (φ : MatterSpace) : IsSlice p.1 (φ - bifundamentalDoubletFirstRep.infinitesimalAction (linearUnitarizer p.1 p.2 φ) p.2) := by
  intro ξ
  have h := adjointActionComp_linearUnitarizer hp φ
  rw [adjointActionComp_apply] at h
  rw [inner_sub_right, ← inner_adjointCLM_infinitesimalOrbitMap, ← inner_adjointCLM_infinitesimalOrbitMap, h, sub_self]

theorem norm_fst_eq_one_and_mem_unitary_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) :
    ‖k.1‖ = 1 ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  have h1 : star k * k = 1 := Unitary.star_mul_self_of_mem hk
  have h2 : k * star k = 1 := Unitary.mul_star_self_of_mem hk
  refine ⟨?_, ⟨congrArg (fun x => x.2.2) h1, congrArg (fun x => x.2.2) h2⟩⟩
  have e : star k.1 * k.1 = 1 := congrArg (fun x => x.1) h1
  rw [Quaternion.star_mul_self] at e
  have e2 : Quaternion.normSq k.1 = 1 := by simpa using congrArg (fun q : ℍ => q.re) e
  rw [Quaternion.normSq_eq_norm_mul_self] at e2
  nlinarith [norm_nonneg k.1]

theorem positiveAction_apply (k : SpinGaugeMonoid 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem adjointAction_star_adjointAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction (star g) (InfinitesimalGaugeAlgebra.adjointAction g ξ) = ξ := by
  rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.star_mul_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem inner_adjointAction_star (g : GaugeAmbientAlgebra 2 2) (ξ η : GaugeAlgebra) : ⟪InfinitesimalGaugeAlgebra.adjointAction (star g) ξ, η⟫ = ⟪ξ, InfinitesimalGaugeAlgebra.adjointAction g η⟫ := by
  rw [InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star, star_star]

def adjointActionEquiv {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : GaugeAlgebra ≃L[ℝ] GaugeAlgebra :=
  ContinuousLinearEquiv.equivOfInverse (InfinitesimalGaugeAlgebra.adjointAction g) (InfinitesimalGaugeAlgebra.adjointAction (star g)) (adjointAction_star_adjointAction hg) (adjointAction_adjointAction_star hg)

theorem adjointActionEquiv_apply {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) : adjointActionEquiv hg ξ = InfinitesimalGaugeAlgebra.adjointAction g ξ := rfl

theorem adjointActionEquiv_symm_apply {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : GaugeAlgebra) :
    (adjointActionEquiv hg).symm ξ = InfinitesimalGaugeAlgebra.adjointAction (star g) ξ := rfl

section
variable (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary)
include hV

theorem infinitesimalAction_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (ξ : GaugeAlgebra) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k v) = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) ξ) v) := by
  rw [positiveAction_apply, positiveAction_apply, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply hV]
  congr 1
  have := congrArg (fun L => L v) (hV.groupAction_mul_infinitesimalAction (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2 (InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) ξ))
  simp only [ContinuousLinearMap.mul_apply, adjointAction_adjointAction_star (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2] at this
  exact this.symm

theorem inner_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v w : MatterSpace) :
    ⟪bifundamentalDoubletFirstRep.positiveAction k v, bifundamentalDoubletFirstRep.positiveAction k w⟫ = ⟪v, w⟫ := by
  rw [positiveAction_apply, positiveAction_apply, hV.inner_quaternionMul_quaternionMul, (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).1, hV.inner_groupAction_groupAction (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2]
  simp

theorem norm_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ := by
  rw [positiveAction_apply, hV.norm_quaternionMul, (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).1, hV.norm_groupAction (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2, one_mul]

theorem adjointCLM_infinitesimalOrbitMap_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Ψ w : MatterSpace) :
    adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k Ψ)) (bifundamentalDoubletFirstRep.positiveAction k w) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (adjointCLM (infinitesimalOrbitMap Ψ) w) := by
  refine ext_inner_left ℝ fun ξ => ?_
  rw [inner_adjointCLM_infinitesimalOrbitMap, infinitesimalAction_positiveAction hV hk, inner_positiveAction hV hk, ← inner_adjointCLM_infinitesimalOrbitMap, inner_adjointAction_star]

theorem adjointActionComp_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Ψ Φ : MatterSpace) :
    adjointActionComp (bifundamentalDoubletFirstRep.positiveAction k Ψ, bifundamentalDoubletFirstRep.positiveAction k Φ) =
      (adjointActionEquiv (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2 : GaugeAlgebra →L[ℝ] GaugeAlgebra) ∘L (adjointActionComp (Ψ, Φ) ∘L ((adjointActionEquiv (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2).symm : GaugeAlgebra →L[ℝ] GaugeAlgebra)) := by
  ext1 η
  show adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k Ψ)) (bifundamentalDoubletFirstRep.infinitesimalAction η (bifundamentalDoubletFirstRep.positiveAction k Φ)) =
    InfinitesimalGaugeAlgebra.adjointAction k.2.2 (adjointCLM (infinitesimalOrbitMap Ψ) (bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) η) Φ))
  rw [infinitesimalAction_positiveAction hV hk, adjointCLM_infinitesimalOrbitMap_positiveAction hV hk]

theorem linearUnitarizer_positiveAction {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Ψ Φ φ : MatterSpace) :
    linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction k Ψ) (bifundamentalDoubletFirstRep.positiveAction k Φ) (bifundamentalDoubletFirstRep.positiveAction k φ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (linearUnitarizer Ψ Φ φ) := by
  rw [linearUnitarizer_eq, linearUnitarizer_eq, adjointActionComp_positiveAction hV hk, ContinuousLinearMap.inverse_equiv_comp,
    ContinuousLinearMap.inverse_comp_equiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_symm,
    adjointCLM_infinitesimalOrbitMap_positiveAction hV hk, adjointActionEquiv_apply, adjointActionEquiv_symm_apply, adjointAction_star_adjointAction (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2]

theorem isSlice_positiveAction_iff {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (Ψ φ : MatterSpace) :
    (IsSlice (bifundamentalDoubletFirstRep.positiveAction k Ψ) (bifundamentalDoubletFirstRep.positiveAction k φ) ↔ IsSlice Ψ φ) := by
  have e : ∀ ξ, ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k Ψ), bifundamentalDoubletFirstRep.positiveAction k φ⟫ = ⟪bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) ξ) Ψ, φ⟫ :=
    fun ξ => by rw [infinitesimalAction_positiveAction hV hk, inner_positiveAction hV hk]
  constructor
  · intro h η
    have := h (InfinitesimalGaugeAlgebra.adjointAction k.2.2 η)
    rwa [e, adjointAction_star_adjointAction (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2] at this
  · intro h ξ
    rw [e]; exact h _

end

theorem le_of_sq_le_mul {a X : ℝ} (_ha : 0 ≤ a) (hX : 0 ≤ X) (h : a ^ 2 ≤ a * X) : a ≤ X := by
  nlinarith

section
variable (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary)
include hV

theorem exists_norm_linearUnitarizer_le_near_orbit (hNF : FreeActionNearOrbit) : ∃ δ > 0, ∃ K > 0, ∀ k ∈ unitary (SpinGaugeMonoid 2 2), ∀ Φ : MatterSpace,
    ‖Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne‖ ≤ δ → (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) ∈ invertibleAdjointActionSet ∧ ‖linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) Φ‖ ≤ K := by
  obtain ⟨m, hm, hNF⟩ := hNF
  have hc0 : ∀ ξ : GaugeAlgebra, m * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖ := by
    refine (hNF firstRepBasePointAtOne ⟨1, one_mem _, ?_⟩).2
    show ‖firstRepBasePointAtOne - bifundamentalDoubletFirstRep.groupAction 1 firstRepBasePointAtOne‖ < m
    rw [hV.groupAction_one]; simpa using hm
  obtain ⟨C, hC0, hup⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : GaugeAlgebra) (w : MatterSpace), ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ w‖ ≤ C * ‖ξ‖ * ‖w‖ :=
    ⟨_, norm_nonneg _, fun ξ w => bifundamentalDoubletFirstRep.infinitesimalAction.le_opNorm₂ ξ w⟩
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ ‖firstRepBasePointAtOne‖ = s := ⟨_, norm_nonneg _, rfl⟩
  obtain ⟨δ, hδ0, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ C ^ 2 * s * δ ≤ m ^ 2 / 2 := by
    refine ⟨m ^ 2 / (2 * (C ^ 2 * s + 1)), by positivity, ?_⟩
    have hD : 0 < C ^ 2 * s + 1 := by positivity
    have e : C ^ 2 * s * (m ^ 2 / (2 * (C ^ 2 * s + 1))) + m ^ 2 / (2 * (C ^ 2 * s + 1)) = m ^ 2 / 2 := by
      field_simp
    have : 0 < m ^ 2 / (2 * (C ^ 2 * s + 1)) := by positivity
    linarith
  have hm2 : 0 < m ^ 2 := by positivity
  refine ⟨δ, hδ0, 2 * C * s / m ^ 2 + 1, by positivity, ?_⟩
  intro k hk Φ hΦ
  have hΨn : ‖bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne‖ = s := by rw [norm_positiveAction hV hk, hs]
  have hcoer : ∀ ξ : GaugeAlgebra, m * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ := fun ξ => by
    rw [infinitesimalAction_positiveAction hV hk, norm_positiveAction hV hk]
    have := hc0 (InfinitesimalGaugeAlgebra.adjointAction (star k.2.2) ξ)
    rwa [InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary (Unitary.star_mem (norm_fst_eq_one_and_mem_unitary_of_mem_unitary hk).2)] at this
  have hquad : ∀ ξ : GaugeAlgebra, m ^ 2 / 2 * ‖ξ‖ ^ 2 ≤ ⟪adjointActionComp (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) ξ, ξ⟫ := fun ξ => by
    have e1 : ⟪adjointActionComp (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) ξ, ξ⟫ =
        ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ Φ, bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)⟫ := by
      rw [adjointActionComp_apply, adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left]; rfl
    have e2 : bifundamentalDoubletFirstRep.infinitesimalAction ξ Φ = bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) + bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) := by
      rw [map_sub]; abel
    rw [e1, e2, inner_add_left, real_inner_self_eq_norm_sq]
    have h1 := hcoer ξ
    have h2 : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ ≤ C * ‖ξ‖ * δ :=
      (hup ξ _).trans (mul_le_mul_of_nonneg_left hΦ (mul_nonneg hC0 (norm_nonneg _)))
    have h3 : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ ≤ C * ‖ξ‖ * s := by
      have := hup ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne); rwa [hΨn] at this
    have h4 := (abs_le.1 (abs_real_inner_le_norm (bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne))
      (bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)))).1
    have h5 : ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ * ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ ≤
        (C * ‖ξ‖ * δ) * (C * ‖ξ‖ * s) :=
      mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) hδ0.le)
    have h6 : (C * ‖ξ‖ * δ) * (C * ‖ξ‖ * s) = (C ^ 2 * s * δ) * ‖ξ‖ ^ 2 := by ring
    have h7 : (C ^ 2 * s * δ) * ‖ξ‖ ^ 2 ≤ m ^ 2 / 2 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hδC (sq_nonneg _)
    have h8 : (m * ‖ξ‖) ^ 2 ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) h1 2
    nlinarith
  have hinj : Function.Injective (adjointActionComp (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ)) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h := hquad ξ
    rw [hξ, inner_zero_left] at h
    have hx : ‖ξ‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖ξ‖]) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)
  have hmem : (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) ∈ invertibleAdjointActionSet :=
    ⟨(LinearEquiv.ofInjectiveEndo (adjointActionComp (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) : GaugeAlgebra →ₗ[ℝ] GaugeAlgebra) hinj).toContinuousLinearEquiv,
      by ext ξ; rfl⟩
  refine ⟨hmem, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_⟩
  have hMη := adjointActionComp_linearUnitarizer hmem φ
  simp only at hMη
  have hadj : ‖adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ‖ ≤ C * s * ‖φ‖ := by
    have h := inner_adjointCLM_infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) (adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ) φ
    rw [real_inner_self_eq_norm_sq] at h
    have h1 := real_inner_le_norm (bifundamentalDoubletFirstRep.infinitesimalAction (adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ) (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ
    have h2 := hup (adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ) (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)
    rw [hΨn] at h2
    refine le_of_sq_le_mul (norm_nonneg _) (by positivity) ?_
    rw [h]
    calc _ ≤ _ := h1
      _ ≤ (C * ‖adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ‖ * s) * ‖φ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = _ := by ring
  set η := linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) Φ φ with hη
  have key : m ^ 2 / 2 * ‖η‖ ^ 2 ≤ ‖η‖ * (C * s * ‖φ‖) := by
    have := hquad η
    rw [hMη] at this
    calc _ ≤ _ := this
      _ ≤ ‖adjointCLM (infinitesimalOrbitMap (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne)) φ‖ * ‖η‖ := real_inner_le_norm _ _
      _ ≤ (C * s * ‖φ‖) * ‖η‖ := mul_le_mul_of_nonneg_right hadj (norm_nonneg _)
      _ = _ := by ring
  have key2 : ‖η‖ ^ 2 ≤ ‖η‖ * (2 * C * s / m ^ 2 * ‖φ‖) := by
    calc ‖η‖ ^ 2 = (2 / m ^ 2) * (m ^ 2 / 2 * ‖η‖ ^ 2) := by field_simp
      _ ≤ (2 / m ^ 2) * (‖η‖ * (C * s * ‖φ‖)) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  have := le_of_sq_le_mul (norm_nonneg _) (by positivity) key2
  nlinarith [norm_nonneg φ]

end
end LinearUnitarizer

open LinearUnitarizer in
theorem smoothEquivariantSliceCorrection [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FreeActionNearOrbit] : SmoothEquivariantSliceCorrection := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨δ, hδ, K, hK, hb⟩ := LinearUnitarizer.exists_norm_linearUnitarizer_le_near_orbit hV (Fact.out : FreeActionNearOrbit)
  exact ⟨δ, hδ, K, hK, invertibleAdjointActionSet, isOpen_invertibleAdjointActionSet, contDiffOn_linearUnitarizer, hb, fun p hp φ => LinearUnitarizer.isSlice_sub_infinitesimalAction_linearUnitarizer hp φ,
    fun k hk Ψ Φ φ => ⟨linearUnitarizer_positiveAction hV hk Ψ Φ φ, isSlice_positiveAction_iff hV hk Ψ φ⟩⟩

instance instFactInfinitesimalOrbitProperties [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FreeActionNearOrbit] : Fact SmoothEquivariantSliceCorrection :=
  ⟨smoothEquivariantSliceCorrection⟩

end MonopoleEquations
