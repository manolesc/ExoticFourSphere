import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountChartCoordinates
import MonopoleEquations.ThickenedFiniteIndexSystems.ReferenceOperatorDerivative
import MonopoleEquations.ThickenedFiniteIndexSystems.ReferenceOperatorRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedDeformationIndex
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationSign
open ParametrizedGaugeSystem EquivariantKernelBundle ContinuousLinearMap CompactPerturbationInvertibility

theorem relativeSign_comp_one_sub_of_sq_eq_zero [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S N : E →L[ℝ] F) (K : E →L[ℝ] E) (hK : IsFiniteRankLimit K) (hKK : ∀ p, K (K p) = 0) (hS : S.IsInvertible)
    (hU : (N ∘L (1 - K)).IsInvertible) (hC : IsFiniteRankLimit (N ∘L (1 - K) - S)) :
    relativeSign S (N ∘L (1 - K)) = relativeSign S N := by
  have h1 := (one_sub_smul_mem_invertibleCompactPerturbations K hK hKK (-1)).1
  have hN : N.IsInvertible := by
    have e : N = (N ∘L (1 - K)) ∘L (1 - (-1 : ℝ) • K) := by
      refine ContinuousLinearMap.ext fun p => ?_
      simp [hKK]
    rw [e]; exact hU.comp h1
  have hCN : IsFiniteRankLimit (N - S) := by
    refine isFiniteRankLimit_of_eq (isFiniteRankLimit_add hC (isFiniteRankLimit_comp_left N hK)) ?_
    refine ContinuousLinearMap.ext fun p => ?_
    simp
    abel
  have h3 : relativeSign N (N ∘L (1 - K)) = 1 := by
    obtain ⟨e0, he0⟩ := hN
    rw [← he0]
    unfold relativeSign
    rw [inverse_equiv]
    have : (e0.symm : F →L[ℝ] E) ∘L ((e0 : E →L[ℝ] F) ∘L (1 - K)) = 1 - K := by
      refine ContinuousLinearMap.ext fun p => ?_
      simp
    rw [this]; exact compactPerturbationSign_one_sub_of_sq_eq_zero K hK hKK
  have h4 := ((Fact.out : RelativeSignCalculus) E F).2.1 _ _ _ hS hN hU hCN hC
  rw [h4.1, h3, mul_one]

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {O : Set (ℝ × X)} {τ : ℝ → X → Λ}

theorem differentiableAt_section (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X} (h : (t, x) ∈ O) : DifferentiableAt ℝ (τ t) x := by
  have : DifferentiableAt ℝ (fun z : ℝ × X => τ z.1 z.2) (t, x) :=
    (hτ.contDiffOn.contDiffAt (hτ.isOpenInvariant.1.mem_nhds h)).differentiableAt (by simp)
  exact StabilizedGaugeSystem.differentiableAt_comp_mk_right (fun z : ℝ × X => τ z.1 z.2) t x this

theorem differentiableAt_perturbBySection_fieldEquation (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X}
    (h : (t, x) ∈ O) : DifferentiableAt ℝ ((Θ.perturbBySection 𝒢 O τ).fieldEquation t) x :=
  (StabilizedGaugeSystem.differentiableAt_fieldEquation h𝒢 (hΘ.domain_subset (hτ.subset_domain h))).add
    ((StabilizedGaugeSystem.differentiableAt_perturbation hΘ (hτ.subset_domain h)).clm_apply (differentiableAt_section hτ h)).neg

theorem linearizedEquation_perturbBySection_zeroSection (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X}
    (h : (t, x) ∈ O) (v : X) (η : Λ) : (Θ.toGaugeSystem (Θ.perturbBySection 𝒢 O τ)).linearizedEquation t (x, 0) (v, η) =
      ((Θ.perturbBySection 𝒢 O τ).linearizedEquation t x v - Θ.perturbation t x η, Θ.kernelOperator t x η) := by
  have h1 := (hasFDerivAt_fieldEquation Θ (Θ.perturbBySection 𝒢 O τ) (ξ := 0) (differentiableAt_perturbBySection_fieldEquation h𝒢 hΘ hτ h)
    (StabilizedGaugeSystem.differentiableAt_perturbation hΘ (hτ.subset_domain h)) (StabilizedGaugeSystem.differentiableAt_kernelOperator hΘ (hτ.subset_domain h))).fderiv
  show fderiv ℝ (Θ.fieldEquation (Θ.perturbBySection 𝒢 O τ) t) (x, 0) (v, η) = _
  rw [h1]
  simp

theorem linearizedEquation_graph_eq_shear (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X}
    (h : (t, x) ∈ O) (p : X × Λ) : (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, τ t x) p =
      (Θ.toGaugeSystem (Θ.perturbBySection 𝒢 O τ)).linearizedEquation t (x, 0) (p.1, p.2 - fderiv ℝ (τ t) x p.1) := by
  have h1 : DifferentiableAt ℝ (Θ.fieldEquation (Θ.perturbBySection 𝒢 O τ) t) (x, τ t x - τ t x) := by
    rw [sub_self]
    exact (hasFDerivAt_fieldEquation Θ (Θ.perturbBySection 𝒢 O τ) (ξ := 0) (differentiableAt_perturbBySection_fieldEquation h𝒢 hΘ hτ h)
      (StabilizedGaugeSystem.differentiableAt_perturbation hΘ (hτ.subset_domain h)) (StabilizedGaugeSystem.differentiableAt_kernelOperator hΘ (hτ.subset_domain h))).differentiableAt
  have h2 : HasFDerivAt (fun z : X × Λ => (z.1, z.2 - τ t z.1))
      ((fst ℝ X Λ).prod (snd ℝ X Λ - fderiv ℝ (τ t) x ∘L fst ℝ X Λ)) (x, τ t x) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub
      ((differentiableAt_section hτ h).hasFDerivAt.comp (x, τ t x) hasFDerivAt_fst))
  have h3 := HasFDerivAt.comp (g := Θ.fieldEquation (Θ.perturbBySection 𝒢 O τ) t) (x, τ t x) h1.hasFDerivAt h2
  have hU : ∀ᶠ z : X × Λ in 𝓝 (x, τ t x), (t, z.1) ∈ O :=
    ((continuous_const.prodMk continuous_fst).continuousAt (x := (x, τ t x))).preimage_mem_nhds
      (hτ.isOpenInvariant.1.mem_nhds h)
  have heq : Θ.fieldEquation 𝒢 t =ᶠ[𝓝 (x, τ t x)]
      (Θ.fieldEquation (Θ.perturbBySection 𝒢 O τ) t ∘ fun z : X × Λ => (z.1, z.2 - τ t z.1)) := hU.mono fun z hz => by
    have hk := hτ.kernelOperator_apply_eq_zero t z.1 hz
    refine Prod.ext ?_ ?_
    · show 𝒢.fieldEquation t z.1 - Θ.perturbation t z.1 z.2 =
        (𝒢.fieldEquation t z.1 + -Θ.perturbation t z.1 (τ t z.1)) - Θ.perturbation t z.1 (z.2 - τ t z.1)
      rw [map_sub]; abel
    · show Θ.kernelOperator t z.1 z.2 = Θ.kernelOperator t z.1 (z.2 - τ t z.1)
      rw [map_sub, hk, sub_zero]
  show fderiv ℝ (Θ.fieldEquation 𝒢 t) (x, τ t x) p = fderiv ℝ (Θ.fieldEquation (Θ.perturbBySection 𝒢 O τ) t) (x, 0) _
  rw [heq.fderiv_eq, h3.fderiv, sub_self]
  rfl

theorem infinitesimalAction_graph (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X}
    (h : (t, x) ∈ O) : (Θ.toGaugeSystem 𝒢).infinitesimalAction t (x, τ t x) =
      (𝒢.infinitesimalAction t x).prod (fderiv ℝ (τ t) x ∘L 𝒢.infinitesimalAction t x) := by
  rw [StabilizedGaugeSystem.toGaugeSystem_infinitesimalAction h𝒢 hΘ]
  congr 1
  have hsm : ContDiff ℝ ∞ (fun ζ : L => 𝒢.action t (𝒢.expMap ζ) x) :=
    h𝒢.contDiff_act_exp.comp (f := fun ζ : L => (ζ, t, x)) (by fun_prop)
  have h1 : HasFDerivAt (fun ζ : L => 𝒢.action t (𝒢.expMap ζ) x) (𝒢.infinitesimalAction t x) 0 :=
    (hsm.differentiable (by simp) 0).hasFDerivAt
  have h0 : 𝒢.action t (𝒢.expMap 0) x = x := by rw [h𝒢.exp_zero, h𝒢.act_one]
  have h2 : HasFDerivAt (τ t) (fderiv ℝ (τ t) x) (𝒢.action t (𝒢.expMap 0) x) := by
    rw [h0]; exact (differentiableAt_section hτ h).hasFDerivAt
  have h3 := HasFDerivAt.comp (g := τ t) (0 : L) h2 h1
  have e : (fun ζ : L => Θ.extensionAction (𝒢.expMap ζ) (τ t x)) = τ t ∘ fun ζ : L => 𝒢.action t (𝒢.expMap ζ) x :=
    funext fun ζ => (hτ.map_action t x _ h).symm
  rw [e, h3.fderiv]

end LinearizationSign
end MonopoleEquations
