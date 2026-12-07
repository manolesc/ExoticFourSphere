import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem unitary_star_mul_self {g : GaugeAmbientAlgebra 2 2} (h : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : star g * g = 1 := Unitary.star_mul_self_of_mem h
theorem unitary_mul_star_self {g : GaugeAmbientAlgebra 2 2} (h : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : g * star g = 1 := Unitary.mul_star_self_of_mem h
theorem unitary_mul_mem {g h : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    g * h ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ hg hh
theorem star_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : star g ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Unitary.star_mem hg

theorem ineffectiveKernel_spec [Fact CoverCoordinateDeckProperties] : ineffectiveKernel.Finite ∧ 1 ∈ ineffectiveKernel ∧ ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧
    InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧ (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem mem_unitary_of_mem_ineffectiveKernel {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : γ ∈ unitary (GaugeAmbientAlgebra 2 2) := h.1
theorem one_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := ineffectiveKernel_spec.2.1
theorem star_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : star γ ∈ ineffectiveKernel := (ineffectiveKernel_spec.2.2 γ h).1
theorem mul_comm_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (g : GaugeAmbientAlgebra 2 2) : γ * g = g * γ :=
  (ineffectiveKernel_spec.2.2 γ h).2.1 g
theorem mul_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) : γ * γ' ∈ ineffectiveKernel :=
  ((ineffectiveKernel_spec.2.2 γ h).2.2.2.2.1 γ' h').1
theorem eq_of_mem_ineffectiveKernel_of_norm_sub_lt_two [Fact CoverCoordinateDeckProperties] {γ γ' : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) (h' : γ' ∈ ineffectiveKernel) (hd : ‖γ - γ'‖ < 2) : γ = γ' :=
  ((ineffectiveKernel_spec.2.2 γ h).2.2.2.2.1 γ' h').2 hd
theorem adjointAction_eq_one_of_mem_ineffectiveKernel [Fact CoverCoordinateDeckProperties] {γ : GaugeAmbientAlgebra 2 2} (h : γ ∈ ineffectiveKernel) : InfinitesimalGaugeAlgebra.adjointAction γ = 1 := (ineffectiveKernel_spec.2.2 γ h).2.2.1

def IneffectiveKernel : Type := {γ : GaugeAmbientAlgebra 2 2 // γ ∈ ineffectiveKernel}

instance instGroupIneffectiveKernel [Fact CoverCoordinateDeckProperties] : Group IneffectiveKernel where
  mul a b := ⟨a.1 * b.1, mul_mem_ineffectiveKernel a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, one_mem_ineffectiveKernel⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv a := ⟨star a.1, star_mem_ineffectiveKernel a.2⟩
  inv_mul_cancel a := Subtype.ext (unitary_star_mul_self (mem_unitary_of_mem_ineffectiveKernel a.2))

theorem IneffectiveKernel.val_mul [Fact CoverCoordinateDeckProperties] (a b : IneffectiveKernel) : (a * b).1 = a.1 * b.1 := rfl
theorem IneffectiveKernel.val_one [Fact CoverCoordinateDeckProperties] : (1 : IneffectiveKernel).1 = 1 := rfl
theorem IneffectiveKernel.val_inv_eq_star [Fact CoverCoordinateDeckProperties] (a : IneffectiveKernel) : (a⁻¹).1 = star a.1 := rfl

theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion, imCoords]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]

theorem toGaugeAlgebra_ofGaugeAlgebra_conj (h : GaugeAmbientAlgebra 2 2) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (h * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star h)) = h * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star h := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion, imCoords, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra] <;> ring

theorem adjointAction_apply (g : GaugeAmbientAlgebra 2 2) (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl

theorem adjointAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction (g * h) ξ = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction h ξ) := by
  rw [adjointAction_apply, adjointAction_apply, adjointAction_apply, toGaugeAlgebra_ofGaugeAlgebra_conj, star_mul]
  simp only [mul_assoc]

theorem adjointAction_one_apply (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction 1 ξ = ξ := by
  rw [adjointAction_apply, one_mul, star_one, mul_one, ofGaugeAlgebra_toGaugeAlgebra]

theorem adjointAction_apply_of_central {z : GaugeAmbientAlgebra 2 2} (hz : z ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : ∀ g, z * g = g * z) (ξ : InfinitesimalGaugeAlgebra 2 2) :
    InfinitesimalGaugeAlgebra.adjointAction z ξ = ξ := by
  rw [adjointAction_apply, hc, mul_assoc, unitary_mul_star_self hz, mul_one, ofGaugeAlgebra_toGaugeAlgebra]

def realPart (h : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := (fun a => ((h.1 a).re : ℍ), fun b => ((h.2 b).re : ℂ))

theorem realPart_mul_comm (h g : GaugeAmbientAlgebra 2 2) : realPart h * g = g * realPart h := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · simp only [realPart, Prod.fst_mul, Pi.mul_apply]
    exact (Quaternion.coe_commute _ _)
  · simp only [realPart, Prod.snd_mul, Pi.mul_apply]
    exact mul_comm _ _

theorem eq_toGaugeAlgebra_ofGaugeAlgebra_add_realPart (h : GaugeAmbientAlgebra 2 2) : h = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra h) + realPart h := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imaginaryQuaternion, imCoords, realPart]
  · apply Complex.ext <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, realPart]

theorem mul_comm_of_adjointAction_fixed {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (had : ∀ ξ, InfinitesimalGaugeAlgebra.adjointAction g ξ = ξ) (h : GaugeAmbientAlgebra 2 2) :
    g * h = h * g := by
  have key : ∀ ξ, g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g := by
    intro ξ
    have e1 := congrArg InfinitesimalGaugeAlgebra.toGaugeAlgebra (had ξ)
    rw [adjointAction_apply, toGaugeAlgebra_ofGaugeAlgebra_conj] at e1
    calc g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * (star g * g) := by rw [unitary_star_mul_self hg, mul_one]
      _ = (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) * g := by simp only [mul_assoc]
      _ = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * g := by rw [e1]
  rw [eq_toGaugeAlgebra_ofGaugeAlgebra_add_realPart h, mul_add, add_mul, key, realPart_mul_comm]

end RealizationUniqueness
end MonopoleEquations
