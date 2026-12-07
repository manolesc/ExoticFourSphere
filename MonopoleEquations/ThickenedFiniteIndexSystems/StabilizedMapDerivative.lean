import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedSystemLocalDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizedGaugeSystem
open ContinuousLinearMap

section
variable {X Y Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]

def fderivStabilizedMap (f : X → Y) (c : X → Λ →L[ℝ] Y) (d : X → Λ →L[ℝ] H) (x : X) (ξ : Λ) : X × Λ →L[ℝ] Y × H :=
  (fderiv ℝ f x ∘L fst ℝ X Λ - fderiv ℝ (fun y => c y ξ) x ∘L fst ℝ X Λ - c x ∘L snd ℝ X Λ).prod
    (fderiv ℝ (fun y => d y ξ) x ∘L fst ℝ X Λ + d x ∘L snd ℝ X Λ)

theorem hasFDerivAt_stabilizedMap (f : X → Y) (c : X → Λ →L[ℝ] Y) (d : X → Λ →L[ℝ] H) (x : X) (ξ : Λ)
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    HasFDerivAt (fun z : X × Λ => (f z.1 - c z.1 z.2, d z.1 z.2)) (fderivStabilizedMap f c d x ξ) (x, ξ) := by
  have h1 : HasFDerivAt (fun z : X × Λ => f z.1) (fderiv ℝ f x ∘L fst ℝ X Λ) (x, ξ) :=
    hf.hasFDerivAt.comp (x, ξ) hasFDerivAt_fst
  have hc1 : HasFDerivAt (fun z : X × Λ => c z.1) (fderiv ℝ c x ∘L fst ℝ X Λ) (x, ξ) :=
    hc.hasFDerivAt.comp (x, ξ) hasFDerivAt_fst
  have hd1 : HasFDerivAt (fun z : X × Λ => d z.1) (fderiv ℝ d x ∘L fst ℝ X Λ) (x, ξ) :=
    hd.hasFDerivAt.comp (x, ξ) hasFDerivAt_fst
  have hs : HasFDerivAt (fun z : X × Λ => z.2) (snd ℝ X Λ) (x, ξ) := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : X × Λ => c z.1 z.2)
      ((c x).comp (snd ℝ X Λ) + (fderiv ℝ c x ∘L fst ℝ X Λ).flip ξ) (x, ξ) := hc1.clm_apply hs
  have h3 : HasFDerivAt (fun z : X × Λ => d z.1 z.2)
      ((d x).comp (snd ℝ X Λ) + (fderiv ℝ d x ∘L fst ℝ X Λ).flip ξ) (x, ξ) := hd1.clm_apply hs
  refine ((h1.sub h2).prodMk h3).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun (p : X × Λ) => ?_
  obtain ⟨v, η⟩ := p
  simp only [fderivStabilizedMap, prod_apply, sub_apply, add_apply, comp_apply, coe_fst', coe_snd',
    fderiv_apply_const hc, fderiv_apply_const hd, flip_apply, Prod.mk.injEq]
  constructor <;> abel

theorem fderivStabilizedMap_zero_apply (f : X → Y) (c : X → Λ →L[ℝ] Y) (d : X → Λ →L[ℝ] H) (x : X)
    (v : X) (η : Λ) : fderivStabilizedMap f c d x 0 (v, η) = (fderiv ℝ f x v - c x η, d x η) := by
  simp [fderivStabilizedMap]
end

end StabilizedGaugeSystem
end MonopoleEquations
