import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedCokernelSpace
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthogonalSum_fst_sum {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {ι : Type*} (s : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem fst_snd_sum {ι A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C] (s : Finset ι)
    (f : ι → A × B × C) : (∑ i ∈ s, f i).2.1 = ∑ i ∈ s, (f i).2.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem prod_fst_sum {ι A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (s : Finset ι)
    (f : ι → A × B) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem firstOrderOperator_sum_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) {k : ℕ}
    (u : Fin k → RealFourSpace → W) (c : Fin k → ℝ) (x : RealFourSpace) (hu : ∀ b, DifferentiableAt ℝ (u b) x) :
    covariantFirstOrderOperator e Γ γ (fun y => ∑ b, c b • u b y) x = ∑ b, c b • covariantFirstOrderOperator e Γ γ (u b) x := by
  have hd : fderiv ℝ (fun y => ∑ b, c b • u b y) x = ∑ b, c b • fderiv ℝ (u b) x := by
    rw [fderiv_fun_sum (A := fun b y => c b • u b y) fun b _ => (hu b).const_smul (c b)]
    exact Finset.sum_congr rfl fun b _ => fderiv_fun_const_smul (hu b) (c b)
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hd]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib]

theorem spinorOperator_sum_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) {k : ℕ} (u : Fin k → RealFourSpace → V) (c : Fin k → ℝ)
    (x : RealFourSpace) (hu : ∀ b, DifferentiableAt ℝ (u b) x) :
    P.chiralOperatorAdjoint e A (fun y => ∑ b, c b • u b y) x = ∑ b, c b • P.chiralOperatorAdjoint e A (u b) x := by
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, firstOrderOperator_sum_smul _ _ _ u c x hu, smul_neg, Finset.sum_neg_distrib]

theorem continuous_and_memLp_of_mem_chiralAdjointL2Kernel {v : TwoChartConnection r s} {P : QuaternionicRepresentation r s V} {ψ : RealFourSpace → V} (h : ψ ∈ v.chiralAdjointL2Kernel P) : Continuous ψ ∧ MemLp ψ 2 :=
  ⟨h.1.continuous, (memLp_two_iff_integrable_sq_norm h.1.continuous.aestronglyMeasurable).2 h.2.2⟩

theorem sum_smul_mem_chiralAdjointL2Kernel {v : TwoChartConnection r s} (P : QuaternionicRepresentation r s V) {k : ℕ} {ψ : Fin k → RealFourSpace → V} (hψ : ∀ b, ψ b ∈ v.chiralAdjointL2Kernel P)
    (c : Fin k → ℝ) : (fun y => ∑ b, c b • ψ b y) ∈ v.chiralAdjointL2Kernel P := by
  refine ⟨ContDiff.sum fun b _ => (hψ b).1.const_smul (c b), fun y => ?_, ?_⟩
  · rw [spinorOperator_sum_smul P _ _ ψ c y fun b => ((hψ b).1.differentiable (by norm_num)) y]
    simp [fun b => (hψ b).2.1 y]
  · have hm : MemLp (fun y => ∑ b, c b • ψ b y) 2 :=
      memLp_finsetSum _ fun b _ => (continuous_and_memLp_of_mem_chiralAdjointL2Kernel (hψ b)).2.const_smul _
    exact (memLp_two_iff_integrable_sq_norm hm.1).1 hm

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem thickeningMap_sum_smul (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) {k : ℕ}
    (γ : Fin k → StandardInnerSpace p.numWords) (c : Fin k → ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :
    p.wordCombination M c0 (∑ b, c b • γ b) a x = ∑ b, c b • p.wordCombination M c0 (γ b) a x := by
  simp only [ThickeningChoice.wordCombination, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_smul]

theorem sum_smul_mem_chiralAdjointSolutionSet [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V)
    {k : ℕ} {χ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords} (hχ : ∀ b, χ b ∈ p.chiralAdjointSolutionSet M c0) (c : Fin k → ℝ) :
    ∑ b, c b • χ b ∈ p.chiralAdjointSolutionSet M c0 := by
  refine ⟨?_, fun a x hx => ?_⟩
  · simp only [prod_fst_sum, Prod.smul_fst]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hχ b).1
  · have e1 : (∑ b, c b • χ b).1 a = fun y => ∑ b, c b • (χ b).1 a y := by
      funext y; simp [prod_fst_sum, Finset.sum_apply]
    have hd : ∀ b, DifferentiableAt ℝ ((χ b).1 a) x := fun b =>
      (((hχ b).1.1.1 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by norm_num)
    rw [e1, spinorOperator_sum_smul P _ _ _ c x hd]
    have e2 : (∑ b, c b • χ b).2.1 = ∑ b, c b • (χ b).2.1 := by simp [fst_snd_sum]
    rw [e2, thickeningMap_sum_smul, orthogonalSum_fst_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [(hχ b).2 a x hx]; simp

def spanningSubmodule [MeasurableSpace X] (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c0 : Configuration 𝒜 r s V) :
    Submodule ℝ (ThickenedTargetSpace 𝒜 V p.numWords) where
  carrier := p.chiralAdjointSolutionSet M c0
  add_mem' {u v} hu hv := by
    have h := sum_smul_mem_chiralAdjointSolutionSet p M c0 (χ := ![u, v]) (fun b => by fin_cases b <;> assumption) ![1, 1]
    simpa [Fin.sum_univ_two] using h
  zero_mem' := by
    have h := sum_smul_mem_chiralAdjointSolutionSet p M c0 (χ := (Fin.elim0 : Fin 0 → ThickenedTargetSpace 𝒜 V p.numWords)) (fun b => b.elim0) Fin.elim0
    simpa using h
  smul_mem' c u hu := by
    have h := sum_smul_mem_chiralAdjointSolutionSet p M c0 (χ := ![u]) (fun b => by fin_cases b; assumption) ![c]
    simpa using h

def chiralAdjointL2KernelSubmodule (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) : Submodule ℝ (RealFourSpace → V) where
  carrier := v.chiralAdjointL2Kernel P
  add_mem' {u w} hu hw := by
    have h := sum_smul_mem_chiralAdjointL2Kernel P (ψ := ![u, w]) (fun b => by fin_cases b <;> assumption) ![1, 1]
    convert h using 1; funext y; simp [Fin.sum_univ_two]
  zero_mem' := by
    have h := sum_smul_mem_chiralAdjointL2Kernel (v := v) P (ψ := (Fin.elim0 : Fin 0 → RealFourSpace → V)) (fun b => b.elim0) Fin.elim0
    convert h using 1; funext y; simp
  smul_mem' c u hu := by
    have h := sum_smul_mem_chiralAdjointL2Kernel P (ψ := ![u]) (fun b => by fin_cases b; assumption) ![c]
    have e : (fun y => ∑ b, ![c] b • ![u] b y) = c • u := by funext y; simp
    rw [e] at h; exact h

end ThickenedCokernelSpace
end MonopoleEquations
