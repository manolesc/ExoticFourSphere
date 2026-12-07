import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningFiniteRankIndex
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)

def perturbationDeriv (t : ℝ) (p : X × RealCoordinateSpace N) : (X × RealCoordinateSpace N) →L[ℝ] Y :=
  ∑ i, ((p.2 i) • (fderiv ℝ (σ i t) p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) +
    ((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ) ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)).smulRight (σ i t p.1))

def linearCombinationSections (t : ℝ) (x : X) : RealCoordinateSpace N →L[ℝ] Y :=
  ∑ i, (EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ).smulRight (σ i t x)

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem hasFDerivAt_trivialThickening_fieldEquation (t : ℝ) (p : X × RealCoordinateSpace N) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) p.1)
    (hσ : ∀ i, DifferentiableAt ℝ (σ i t) p.1) :
    HasFDerivAt ((𝒢.trivialThickening σ O ε).fieldEquation t)
      (𝒢.linearizedEquation t p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) - perturbationDeriv σ t p) p := by
  have h1 : HasFDerivAt (fun q : X × RealCoordinateSpace N => 𝒢.fieldEquation t q.1)
      (𝒢.linearizedEquation t p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) p :=
    hF.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : X × RealCoordinateSpace N => ∑ i, q.2 i • σ i t q.1) (perturbationDeriv σ t p) p := by
    unfold perturbationDeriv
    apply HasFDerivAt.fun_sum
    intro i _
    have hc : HasFDerivAt (fun q : X × RealCoordinateSpace N => q.2 i)
        ((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ) ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)) p :=
      ((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ) ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)).hasFDerivAt
    have hf : HasFDerivAt (fun q : X × RealCoordinateSpace N => σ i t q.1)
        (fderiv ℝ (σ i t) p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) p :=
      (hσ i).hasFDerivAt.comp p hasFDerivAt_fst
    exact hc.smul hf
  exact h1.sub h2

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem linearizedEquation_trivialThickening (t : ℝ) (p : X × RealCoordinateSpace N) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) p.1)
    (hσ : ∀ i, DifferentiableAt ℝ (σ i t) p.1) :
    (𝒢.trivialThickening σ O ε).linearizedEquation t p = 𝒢.linearizedEquation t p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) - perturbationDeriv σ t p :=
  (hasFDerivAt_trivialThickening_fieldEquation 𝒢 σ O ε t p hF hσ).fderiv

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [Group G] in
theorem perturbationDeriv_mk_zero (t : ℝ) (x : X) :
    perturbationDeriv σ t (x, 0) = linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) := by
  ext v <;> simp [perturbationDeriv, linearCombinationSections]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem deformationOperator_trivialThickening (t : ℝ) (p : X × RealCoordinateSpace N) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) p.1)
    (hσ : ∀ i, DifferentiableAt ℝ (σ i t) p.1) :
    (𝒢.trivialThickening σ O ε).deformationOperator t p = 𝒢.deformationOperator t p.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) +
      (-perturbationDeriv σ t p).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L') := by
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [linearizedEquation_trivialThickening 𝒢 σ O ε t p hF hσ]
  ext v <;> simp [ParametrizedGaugeSystem.trivialThickening, sub_eq_add_neg]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem infinitesimalAction_trivialThickening (t : ℝ) (p : X × RealCoordinateSpace N) (h : DifferentiableAt ℝ (fun ξ => 𝒢.action t (𝒢.expMap ξ) p.1) 0) :
    (𝒢.trivialThickening σ O ε).infinitesimalAction t p = (𝒢.infinitesimalAction t p.1).prod 0 := by
  unfold ParametrizedGaugeSystem.infinitesimalAction
  exact (h.hasFDerivAt.prodMk (hasFDerivAt_const p.2 0)).fderiv

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] in
theorem differentiableAt_action_expMap (hsme : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) (t : ℝ)
    (x : X) : DifferentiableAt ℝ (fun ξ => 𝒢.action t (𝒢.expMap ξ) x) 0 := by
  have : ContDiff ℝ ∞ (fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) :=
    hsme.comp (contDiff_id.prodMk (contDiff_const (c := (t, x))))
  exact (this.differentiable (by simp)) 0

omit [CompleteSpace X] [CompleteSpace Y] in
theorem differentiableAt_of_contDiffOn_uncurry (f : ℝ → X → Y) {S : Set (ℝ × X)} (hS : IsOpen S)
    (h : ContDiffOn ℝ ∞ (fun z : ℝ × X => f z.1 z.2) S) {t : ℝ} {x : X} (hx : (t, x) ∈ S) :
    DifferentiableAt ℝ (f t) x := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × X => f z.1 z.2) (t, x) :=
    (h.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  exact h1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)

omit [CompleteSpace L] [CompleteSpace L'] [Group G] in
theorem isFiniteRankLimit_perturbationDeriv (hC : ApproximableIsClosedIdeal) (t : ℝ) (p : X × RealCoordinateSpace N) (h : ∀ i, IsFiniteRankLimit (fderiv ℝ (σ i t) p.1)) :
    IsFiniteRankLimit (perturbationDeriv σ t p) := by
  unfold perturbationDeriv
  refine isFiniteRankLimit_sum hC _ _ fun i _ => isFiniteRankLimit_add hC (isFiniteRankLimit_smul hC _ (isFiniteRankLimit_comp_clm hC _ (h i))) ?_
  have e : ((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ) ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)).smulRight
      (σ i t p.1) = ((EuclideanSpace.proj i : RealCoordinateSpace N →L[ℝ] ℝ).smulRight (σ i t p.1)) ∘L
        ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) := by
    ext v <;> simp
  rw [e]; exact isFiniteRankLimit_comp_clm hC _ (isFiniteRankLimit_of_finiteDimensional_domain hC _)

end TrivialThickeningValidity
end MonopoleEquations
