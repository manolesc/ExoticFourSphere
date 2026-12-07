import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedEquivariance
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace StabilizedGaugeSystem
open ContinuousLinearMap ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Λ H : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ}

theorem toGaugeSystem_infinitesimalAction (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (t : ℝ) (x : X) (ξ : Λ) :
    (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, ξ) = (𝒢.infinitesimalAction t x).prod (fderiv ℝ (fun ζ : L => Θ.extensionAction (𝒢.expMap ζ) ξ) 0) := by
  have hsm : ContDiff ℝ ∞ (fun ζ : L => 𝒢.action t (𝒢.expMap ζ) x) :=
    hG.contDiff_act_exp.comp (f := fun ζ : L => (ζ, t, x)) (by fun_prop)
  have h1 : DifferentiableAt ℝ (fun ζ : L => 𝒢.action t (𝒢.expMap ζ) x) 0 :=
    hsm.differentiable (by simp) 0
  have h2 : DifferentiableAt ℝ (fun ζ : L => (Θ.extensionAction (𝒢.expMap ζ) : Λ →L[ℝ] Λ) ξ) 0 :=
    (hΘ.contDiff_extensionAction_expMap.differentiable (by simp) 0).clm_apply (differentiableAt_const ξ)
  exact h1.fderiv_prodMk h2

theorem toGaugeSystem_infinitesimalAction_zero (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (t : ℝ) (x : X) :
    (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, 0) = (𝒢.infinitesimalAction t x).prod 0 := by
  rw [toGaugeSystem_infinitesimalAction hG hΘ]
  congr 1
  simp

theorem toGaugeSystem_gaugeFixing_comp_infinitesimalAction (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (t : ℝ) (z : X × Λ) :
    (Θ.toGaugeSystem 𝒢).gaugeFixing t z ∘L (Θ.toGaugeSystem 𝒢).infinitesimalAction t z = 𝒢.gaugeFixing t z.1 ∘L 𝒢.infinitesimalAction t z.1 := by
  obtain ⟨x, ξ⟩ := z
  rw [toGaugeSystem_infinitesimalAction hG hΘ]
  ext v
  simp [EquivariantKernelBundle.toGaugeSystem]

theorem isFiniteIndex_deformationOperator_and_index_eq_add [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain) (ξ : Λ) :
    IsFiniteIndex ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ)) ∧ index ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ)) = index (𝒢.deformationOperator t x) + r := by
  have hT : (Θ.toGaugeSystem 𝒢).deformationOperator t (x, ξ) = (fderivStabilizedMap (𝒢.fieldEquation t) (Θ.perturbation t) (Θ.kernelOperator t) x ξ).prod
      (𝒢.gaugeFixing t x ∘L ContinuousLinearMap.fst ℝ X Λ) := by
    show ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, ξ)).prod _ = _
    rw [linearizedEquation_toGaugeSystem_eq hG hΘ h ξ]; rfl
  obtain ⟨hs, hk, hr⟩ := hΘ.surjective_kernelOperator_and_finrank_ker t x h
  obtain ⟨c1, c2, c3⟩ := hΘ.isFiniteRankLimit_perturbation_and_fderiv t x ξ h
  have := isFiniteIndex_stabilized_and_index_eq (𝒢.linearizedEquation t x) (𝒢.gaugeFixing t x) (Θ.kernelOperator t x) (fderiv ℝ (fun y => Θ.perturbation t y ξ) x)
    (fderiv ℝ (fun y => Θ.kernelOperator t y ξ) x) (Θ.perturbation t x) (hG.isFiniteIndex_deformationOperator t x (hΘ.domain_subset h)) hs hk c2 c3 c1
  rw [hT]
  refine ⟨this.1, ?_⟩
  rw [← hr]
  exact this.2

theorem surjective_linearizedEquation_zero_of_surjective (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain)
    (hs : Function.Surjective (𝒢.linearizedEquation t x)) : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0)) := by
  rw [linearizedEquation_toGaugeSystem_eq hG hΘ h]
  rintro ⟨y, k⟩
  obtain ⟨η, hη⟩ := (hΘ.surjective_kernelOperator_and_finrank_ker t x h).1 k
  obtain ⟨v, hv⟩ := hs (y + Θ.perturbation t x η)
  refine ⟨(v, η), ?_⟩
  rw [fderivStabilizedMap_zero_apply]
  simp only [Prod.mk.injEq]
  refine ⟨?_, hη⟩
  show 𝒢.linearizedEquation t x v - _ = y
  rw [hv]; abel

end StabilizedGaugeSystem
end MonopoleEquations
