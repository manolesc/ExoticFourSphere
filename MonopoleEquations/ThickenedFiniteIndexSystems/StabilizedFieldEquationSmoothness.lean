import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizedFiniteIndex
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

theorem differentiableAt_fieldEquation (hG : 𝒢.IsAdmissible) {t : ℝ} {x : X} (h : (t, x) ∈ 𝒢.domain) : DifferentiableAt ℝ (𝒢.fieldEquation t) x := by
  have : DifferentiableAt ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) (t, x) :=
    (hG.contDiffOn_equation.contDiffAt (hG.isOpen_domain.mem_nhds h)).differentiableAt (by simp)
  exact differentiableAt_comp_mk_right (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) t x this

theorem differentiableAt_perturbation (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain) :
    DifferentiableAt ℝ (Θ.perturbation t) x := by
  have : DifferentiableAt ℝ (fun z : ℝ × X => Θ.perturbation z.1 z.2) (t, x) :=
    (hΘ.contDiffOn_perturbation.contDiffAt (hΘ.isOpen_domain.mem_nhds h)).differentiableAt (by simp)
  exact differentiableAt_comp_mk_right (fun z : ℝ × X => Θ.perturbation z.1 z.2) t x this

theorem differentiableAt_kernelOperator (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain) :
    DifferentiableAt ℝ (Θ.kernelOperator t) x := by
  have : DifferentiableAt ℝ (fun z : ℝ × X => Θ.kernelOperator z.1 z.2) (t, x) :=
    (hΘ.contDiffOn_kernelOperator.contDiffAt (hΘ.isOpen_domain.mem_nhds h)).differentiableAt (by simp)
  exact differentiableAt_comp_mk_right (fun z : ℝ × X => Θ.kernelOperator z.1 z.2) t x this

theorem hasFDerivAt_fieldEquation (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain) (ξ : Λ) :
    HasFDerivAt (Θ.fieldEquation 𝒢 t) (fderivStabilizedMap (𝒢.fieldEquation t) (Θ.perturbation t) (Θ.kernelOperator t) x ξ) (x, ξ) :=
  hasFDerivAt_stabilizedMap (𝒢.fieldEquation t) (Θ.perturbation t) (Θ.kernelOperator t) x ξ (differentiableAt_fieldEquation hG (hΘ.domain_subset h)) (differentiableAt_perturbation hΘ h) (differentiableAt_kernelOperator hΘ h)

theorem linearizedEquation_toGaugeSystem_eq (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X} (h : (t, x) ∈ Θ.domain) (ξ : Λ) :
    (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, ξ) = fderivStabilizedMap (𝒢.fieldEquation t) (Θ.perturbation t) (Θ.kernelOperator t) x ξ :=
  (hasFDerivAt_fieldEquation hG hΘ h ξ).fderiv

def extendedDomain (Θ : EquivariantKernelBundle X Y G Λ H) : Set (ℝ × X × Λ) := {w | (w.1, w.2.1) ∈ Θ.domain}

theorem isOpen_extendedDomain (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) : IsOpen (extendedDomain Θ) :=
  hΘ.isOpen_domain.preimage (by fun_prop)

theorem contDiffOn_fieldEquation_extendedDomain (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) :
    ContDiffOn ℝ ∞ (fun w : ℝ × X × Λ => Θ.fieldEquation 𝒢 w.1 w.2) (extendedDomain Θ) := by
  have hp : ContDiff ℝ ∞ (fun w : ℝ × X × Λ => (w.1, w.2.1)) := by fun_prop
  have hm : MapsTo (fun w : ℝ × X × Λ => (w.1, w.2.1)) (extendedDomain Θ) Θ.domain := fun w hw => hw
  have h1 : ContDiffOn ℝ ∞ (fun w : ℝ × X × Λ => 𝒢.fieldEquation w.1 w.2.1) (extendedDomain Θ) :=
    (hG.contDiffOn_equation.mono hΘ.domain_subset).comp hp.contDiffOn hm
  have h2 : ContDiffOn ℝ ∞ (fun w : ℝ × X × Λ => Θ.perturbation w.1 w.2.1) (extendedDomain Θ) :=
    hΘ.contDiffOn_perturbation.comp hp.contDiffOn hm
  have h3 : ContDiffOn ℝ ∞ (fun w : ℝ × X × Λ => Θ.kernelOperator w.1 w.2.1) (extendedDomain Θ) :=
    hΘ.contDiffOn_kernelOperator.comp hp.contDiffOn hm
  have hs : ContDiffOn ℝ ∞ (fun w : ℝ × X × Λ => w.2.2) (extendedDomain Θ) := by
    exact (contDiff_snd.comp contDiff_snd).contDiffOn
  exact (h1.sub (h2.clm_apply hs)).prodMk (h3.clm_apply hs)

theorem isOpen_toGaugeSystem_domain (hG : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) : IsOpen (Θ.toGaugeSystem 𝒢).domain := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨hO, hip, hsurj⟩ := hw
  set Fu := fun w : ℝ × X × Λ => Θ.fieldEquation 𝒢 w.1 w.2 with hFu
  have hO' : extendedDomain Θ ∈ 𝓝 w := (isOpen_extendedDomain hΘ).mem_nhds hO
  have hcip : Continuous fun w' : ℝ × X × Λ => Θ.innerProduct w'.1 w'.2.2 w'.2.2 := by
    have := hΘ.contDiff_innerProduct.continuous
    fun_prop
  have hip' : ∀ᶠ w' in 𝓝 w, Θ.innerProduct w'.1 w'.2.2 w'.2.2 < Θ.radius ^ 2 :=
    (hcip.tendsto w).eventually (gt_mem_nhds hip)
  have hD : ∀ w' ∈ extendedDomain Θ, fderiv ℝ (Θ.fieldEquation 𝒢 w'.1) w'.2 =
      fderiv ℝ Fu w' ∘L ContinuousLinearMap.inr ℝ ℝ (X × Λ) := by
    intro w' h'
    have hd : DifferentiableAt ℝ Fu w' :=
      ((contDiffOn_fieldEquation_extendedDomain hG hΘ).contDiffAt ((isOpen_extendedDomain hΘ).mem_nhds h')).differentiableAt (by simp)
    exact (hasFDerivAt_comp_mk_right Fu w' hd).fderiv
  have hcont : ContinuousAt (fun w' => fderiv ℝ Fu w' ∘L ContinuousLinearMap.inr ℝ ℝ (X × Λ)) w := by
    have h1 : ContinuousAt (fderiv ℝ Fu) w :=
      ((contDiffOn_fieldEquation_extendedDomain hG hΘ).continuousOn_fderiv_of_isOpen (isOpen_extendedDomain hΘ) (by simp)).continuousAt hO'
    exact h1.clm_comp continuousAt_const
  have hs' : Function.Surjective (fderiv ℝ Fu w ∘L ContinuousLinearMap.inr ℝ ℝ (X × Λ)) := by
    rw [← hD w hO]; exact hsurj
  have hsurj' := hcont.eventually (eventually_nhds_surjective _ hs')
  filter_upwards [hO', hip', hsurj'] with w' h1 h2 h3
  refine ⟨h1, h2, ?_⟩
  show Function.Surjective (fderiv ℝ (Θ.fieldEquation 𝒢 w'.1) w'.2)
  rw [hD w' h1]; exact h3

end StabilizedGaugeSystem
end MonopoleEquations
