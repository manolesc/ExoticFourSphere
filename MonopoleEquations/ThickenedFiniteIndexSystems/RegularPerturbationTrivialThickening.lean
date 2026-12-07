import MonopoleEquations.ThickenedFiniteIndexSystems.SmallRegularValue
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RegularPerturbationExistence
open ParametrizedGaugeSystem

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem linearizedEquation_trivialThickening_comp_inl {N : ℕ} (σs : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)
    (hV : (𝒢.trivialThickening σs O ε).IsAdmissible) {t : ℝ} {x : X} {l : RealCoordinateSpace N} (h : (t, (x, l)) ∈ (𝒢.trivialThickening σs O ε).domain) :
    (𝒢.trivialThickening σs O ε).linearizedEquation t (x, l) ∘L ContinuousLinearMap.inl ℝ X (RealCoordinateSpace N) =
      fderiv ℝ (fun y => 𝒢.fieldEquation t y - ∑ i, l i • σs i t y) x := by
  have h1 := (hV.contDiffOn_equation.contDiffAt (hV.isOpen_domain.mem_nhds h)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun p : X × RealCoordinateSpace N => (𝒢.trivialThickening σs O ε).fieldEquation t p) (x, l) :=
    h1.comp (x, l) ((differentiableAt_const t).prodMk differentiableAt_id)
  have h2 : HasFDerivAt (fun y : X => (y, l)) (ContinuousLinearMap.inl ℝ X (RealCoordinateSpace N)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const l x)
  have h3 := hd.hasFDerivAt.comp x h2
  exact h3.fderiv.symm

theorem isOpen_and_equivariant_neg_sum_smul_perturbation {N : ℕ} (σs : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σs i)) (t : ℝ) (l : RealCoordinateSpace N) (Ot : Set X) (hOt : ∀ x, x ∈ Ot ↔ (t, x) ∈ O)
    (σ : X → Y) (hσ : σ = fun x => -∑ i, l i • σs i t x) :
    IsOpen Ot ∧ (∀ x g, x ∈ Ot → 𝒢.action t g x ∈ Ot) ∧ ContDiffOn ℝ ∞ σ Ot ∧
    (∀ x g, x ∈ Ot → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) ∧ (∀ x ∈ Ot, IsFiniteRankLimit (fderiv ℝ σ x)) := by
  have hOteq : Ot = (fun x => (t, x)) ⁻¹' O := by ext x; exact hOt x
  have hOto : IsOpen Ot := by rw [hOteq]; exact hO.1.preimage (continuous_const.prodMk continuous_id)
  have hdiff : ∀ i, ∀ x ∈ Ot, DifferentiableAt ℝ (σs i t) x := by
    intro i x hx
    have h1 := ((hP i).contDiffOn.contDiffAt (hO.1.mem_nhds ((hOt x).1 hx))).differentiableAt (by simp)
    exact h1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  refine ⟨hOto, fun x g hx => (hOt _).2 (hO.2 t x g ((hOt x).1 hx)), ?_, ?_, ?_⟩
  · have : ∀ i, ContDiffOn ℝ ∞ (σs i t) Ot := fun i =>
      (hP i).contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x hx => (hOt x).1 hx)
    rw [hσ]
    exact (ContDiffOn.sum fun i _ => (this i).const_smul (l i)).neg
  · intro x g hx
    rw [hσ]
    beta_reduce
    rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hP i).apply_action_eq t x g ((hOt x).1 hx), map_smul]
  · intro x hx
    have hfd : HasFDerivAt σ (-∑ i, l i • fderiv ℝ (σs i t) x) x := by
      rw [hσ]
      have := (HasFDerivAt.sum (u := Finset.univ)
        fun i _ => ((hdiff i x hx).hasFDerivAt.const_smul (l i))).neg
      convert this using 1
      ext y; simp [Finset.sum_apply]
    rw [hfd.fderiv]
    exact isFiniteRankLimit_neg_sum_smul l _ fun i => (hP i).isFiniteRankLimit_fderiv t x ((hOt x).1 hx)

end
end RegularPerturbationExistence
end MonopoleEquations
