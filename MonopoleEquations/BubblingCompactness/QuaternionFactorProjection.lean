import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargePullbackIntegral
open GaugeAlgebraBracketFormulas MonopoleEquations.InfinitesimalGaugeAlgebra
variable {r s : ℕ}

def complexToQuaternionCLM : ℂ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := fun z => quaternionMk z.re z.im 0 0
    map_add' := fun z w => by ext <;> simp
    map_smul' := fun c z => by ext <;> simp }

def factorQuaternion : GaugeFactor r s → GaugeAmbientAlgebra r s →L[ℝ] ℍ
  | .inl a => ContinuousLinearMap.proj a ∘L ContinuousLinearMap.fst ℝ _ _
  | .inr b => complexToQuaternionCLM ∘L ContinuousLinearMap.proj b ∘L ContinuousLinearMap.snd ℝ _ _

theorem factorQuaternion_inl (a : Fin r) (x : GaugeAmbientAlgebra r s) : factorQuaternion (s := s) (.inl a) x = x.1 a := rfl
theorem factorQuaternion_inr (b : Fin s) (x : GaugeAmbientAlgebra r s) :
    factorQuaternion (r := r) (.inr b) x = quaternionMk (x.2 b).re (x.2 b).im 0 0 := rfl

theorem factorQuaternion_mul (f : GaugeFactor r s) (x y : GaugeAmbientAlgebra r s) : factorQuaternion f (x * y) = factorQuaternion f x * factorQuaternion f y := by
  cases f with
  | inl a => rfl
  | inr b =>
    rw [factorQuaternion_inr, factorQuaternion_inr, factorQuaternion_inr]
    ext <;> simp

theorem factorQuaternion_star (f : GaugeFactor r s) (x : GaugeAmbientAlgebra r s) : factorQuaternion f (star x) = star (factorQuaternion f x) := by
  cases f with
  | inl a => rfl
  | inr b =>
    rw [factorQuaternion_inr, factorQuaternion_inr]
    ext <;> simp

theorem factorQuaternion_one (f : GaugeFactor r s) : factorQuaternion f (1 : GaugeAmbientAlgebra r s) = 1 := by
  cases f with
  | inl a => rfl
  | inr b =>
    rw [factorQuaternion_inr]
    ext <;> simp

def quaternionToUnitQuaternionAlgebra : ℍ →L[ℝ] GaugeAmbientAlgebra 1 0 :=
  (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℍ).prod 0

theorem quaternionToUnitQuaternionAlgebra_fst (p : ℍ) (i : Fin 1) : (quaternionToUnitQuaternionAlgebra p).1 i = p := rfl

def factorToUnitQuaternionAlgebra (f : GaugeFactor r s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra 1 0 := quaternionToUnitQuaternionAlgebra ∘L factorQuaternion f

theorem factorToUnitQuaternionAlgebra_fst (f : GaugeFactor r s) (x : GaugeAmbientAlgebra r s) (i : Fin 1) : (factorToUnitQuaternionAlgebra f x).1 i = factorQuaternion f x := rfl

theorem factorToUnitQuaternionAlgebra_mul (f : GaugeFactor r s) (x y : GaugeAmbientAlgebra r s) : factorToUnitQuaternionAlgebra f (x * y) = factorToUnitQuaternionAlgebra f x * factorToUnitQuaternionAlgebra f y :=
  Prod.ext (funext fun _ => factorQuaternion_mul f x y) (Subsingleton.elim _ _)

theorem factorToUnitQuaternionAlgebra_star (f : GaugeFactor r s) (x : GaugeAmbientAlgebra r s) : factorToUnitQuaternionAlgebra f (star x) = star (factorToUnitQuaternionAlgebra f x) :=
  Prod.ext (funext fun _ => factorQuaternion_star f x) (Subsingleton.elim _ _)

theorem ofGaugeAlgebra_star (y : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (star y) = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra y := by
  ext (⟨a, k⟩ | b)
  · simp only [PiLp.neg_apply, ofGaugeAlgebra_inl]
    fin_cases k <;> simp [imCoords]
  · simp [ofGaugeAlgebra_inr]

def projFactorInfinitesimal (f : GaugeFactor r s) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra 1 0 := InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L factorToUnitQuaternionAlgebra f ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra

theorem projFactorInfinitesimal_ofGaugeAlgebra (f : GaugeFactor r s) (y : GaugeAmbientAlgebra r s) : projFactorInfinitesimal f (InfinitesimalGaugeAlgebra.ofGaugeAlgebra y) = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (factorToUnitQuaternionAlgebra f y) := by
  simp only [projFactorInfinitesimal, ContinuousLinearMap.comp_apply, toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, map_smul, map_sub, factorToUnitQuaternionAlgebra_star,
    ofGaugeAlgebra_star, sub_neg_eq_add, ← two_smul ℝ (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (factorToUnitQuaternionAlgebra f y)), smul_smul]
  norm_num

theorem toGaugeAlgebra_projFactorInfinitesimal (f : GaugeFactor r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (projFactorInfinitesimal f ξ) = factorToUnitQuaternionAlgebra f (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := by
  show toGaugeAlgebra (ofGaugeAlgebra (factorToUnitQuaternionAlgebra f (toGaugeAlgebra ξ))) = _
  apply toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg
  rw [← factorToUnitQuaternionAlgebra_star, star_toGaugeAlgebra, map_neg]

theorem projFactorInfinitesimal_bracket (f : GaugeFactor r s) (ξ η : InfinitesimalGaugeAlgebra r s) :
    projFactorInfinitesimal f (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (projFactorInfinitesimal f ξ) (projFactorInfinitesimal f η) := by
  apply toGaugeAlgebra_injective
  rw [toGaugeAlgebra_projFactorInfinitesimal, toGaugeAlgebra_bracket, toGaugeAlgebra_bracket, toGaugeAlgebra_projFactorInfinitesimal, toGaugeAlgebra_projFactorInfinitesimal, map_sub, factorToUnitQuaternionAlgebra_mul, factorToUnitQuaternionAlgebra_mul]

theorem projFactorInfinitesimal_inl (a : Fin r) (ξ : InfinitesimalGaugeAlgebra r s) (i : Fin 1) (k : Fin 3) :
    projFactorInfinitesimal (.inl a) ξ (.inl (i, k)) = ξ (.inl (a, k)) := by
  simp only [projFactorInfinitesimal, ContinuousLinearMap.comp_apply, ofGaugeAlgebra_inl, factorToUnitQuaternionAlgebra_fst, factorQuaternion_inl, toGaugeAlgebra_fst]
  fin_cases k <;> simp [imCoords, imaginaryQuaternion]

theorem projFactorInfinitesimal_inr (b : Fin s) (ξ : InfinitesimalGaugeAlgebra r s) (i : Fin 1) (k : Fin 3) :
    projFactorInfinitesimal (.inr b) ξ (.inl (i, k)) = if k = 0 then ξ (.inr b) else 0 := by
  simp only [projFactorInfinitesimal, ContinuousLinearMap.comp_apply, ofGaugeAlgebra_inl, factorToUnitQuaternionAlgebra_fst, factorQuaternion_inr, toGaugeAlgebra_snd]
  fin_cases k <;> simp [imCoords]

end TopologicalChargePullbackIntegral
end MonopoleEquations
