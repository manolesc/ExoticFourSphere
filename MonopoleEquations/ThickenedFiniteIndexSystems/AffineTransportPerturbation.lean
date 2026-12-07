import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace DegreeAffineTransport
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}
  {X₂ Y₂ L₂ L₂' G₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂']
  [NormedSpace ℝ L₂'] [Group G₂] {𝒢₂ : ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G₂}
  {t t₂ : ℝ} {a : X ≃L[ℝ] X₂} {x₀ : X₂} {b : Y ≃L[ℝ] Y₂} {c : L' ≃L[ℝ] L₂'}
  {σ : X → Y} {O : Set X}

def affineInverse (a : X ≃L[ℝ] X₂) (x₀ : X₂) (y : X₂) : X := a.symm (y - x₀)

def transportedDomain (a : X ≃L[ℝ] X₂) (x₀ : X₂) (O : Set X) : Set X₂ := {y | affineInverse a x₀ y ∈ O}

def transportedPerturbation (a : X ≃L[ℝ] X₂) (x₀ : X₂) (b : Y ≃L[ℝ] Y₂) (σ : X → Y) : X₂ → Y₂ :=
  fun y => b (σ (affineInverse a x₀ y))

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}
  {X₂ Y₂ L₂ L₂' G₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup Y₂]
  [NormedSpace ℝ Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [NormedAddCommGroup L₂']
  [NormedSpace ℝ L₂'] [Group G₂] {𝒢₂ : ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G₂}
  {t t₂ : ℝ} {a : X ≃L[ℝ] X₂} {x₀ : X₂} {b : Y ≃L[ℝ] Y₂} {c : L' ≃L[ℝ] L₂'}
  {σ : X → Y} {O : Set X}

@[simp] lemma affineInverse_apply_add (x : X) : affineInverse a x₀ (a x + x₀) = x := by simp [affineInverse]
@[simp] lemma apply_affineInverse_add (y : X₂) : a (affineInverse a x₀ y) + x₀ = y := by simp [affineInverse]

lemma contDiff_affineInverse : ContDiff ℝ ∞ (affineInverse a x₀) :=
  (a.symm : X₂ →L[ℝ] X).contDiff.comp (contDiff_id.sub contDiff_const)

lemma hasFDerivAt_affineInverse (y : X₂) : HasFDerivAt (affineInverse a x₀) (a.symm : X₂ →L[ℝ] X) y := by
  have h := (a.symm : X₂ →L[ℝ] X).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
  simp only [ContinuousLinearMap.comp_id] at h
  exact h

lemma isOpen_transportedDomain (hO : IsOpen O) : IsOpen (transportedDomain a x₀ O) :=
  hO.preimage (contDiff_affineInverse (a := a) (x₀ := x₀)).continuous

lemma action_mem_transportedDomain (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hOi : ∀ x g, x ∈ O → 𝒢.action t g x ∈ O) :
    ∀ y g₂, y ∈ transportedDomain a x₀ O → 𝒢₂.action t₂ g₂ y ∈ transportedDomain a x₀ O := by
  intro y g₂ hy
  obtain ⟨g, hg, -⟩ := hiso.exists_intertwining_of_target g₂
  have h := hg (affineInverse a x₀ y)
  rw [apply_affineInverse_add] at h
  show affineInverse a x₀ (𝒢₂.action t₂ g₂ y) ∈ O
  rw [h, affineInverse_apply_add]
  exact hOi _ _ hy

lemma mem_domain_of_mem_transportedDomain (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) :
    ∀ y ∈ transportedDomain a x₀ O, (t₂, y) ∈ 𝒢₂.domain := by
  intro y hy
  have h := (hiso.mem_domain_iff _).1 (hOΩ _ hy)
  rwa [apply_affineInverse_add] at h

lemma mem_transportedDomain_of_mem_zeroSet (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) :
    ∀ y, (t₂, y) ∈ 𝒢₂.zeroSet → y ∈ transportedDomain a x₀ O := by
  rintro y ⟨hΩ, hF⟩
  have hΩ' : (t₂, a (affineInverse a x₀ y) + x₀) ∈ 𝒢₂.domain := by rwa [apply_affineInverse_add]
  have h1 := (hiso.mem_domain_iff _).2 hΩ'
  have h2 := hiso.fieldEquation_map _ h1
  rw [apply_affineInverse_add] at h2
  rw [h2] at hF
  exact hZ _ ⟨h1, (b.map_eq_zero_iff).1 hF⟩

lemma contDiffOn_transportedPerturbation (hσ : ContDiffOn ℝ ∞ σ O) : ContDiffOn ℝ ∞ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O) :=
  (b : Y →L[ℝ] Y₂).contDiff.comp_contDiffOn
    (hσ.comp (contDiff_affineInverse (a := a) (x₀ := x₀)).contDiffOn fun _ hy => hy)

lemma transportedPerturbation_equivariant (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c)
    (hσe : ∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) :
    ∀ y g₂, y ∈ transportedDomain a x₀ O → transportedPerturbation a x₀ b σ (𝒢₂.action t₂ g₂ y) = 𝒢₂.equationAction g₂ (transportedPerturbation a x₀ b σ y) := by
  intro y g₂ hy
  obtain ⟨g, hg, hY⟩ := hiso.exists_intertwining_of_target g₂
  have h := hg (affineInverse a x₀ y)
  rw [apply_affineInverse_add] at h
  simp only [transportedPerturbation]
  rw [h, affineInverse_apply_add, hσe _ _ hy, hY]

lemma fderiv_transportedPerturbation (hO : IsOpen O) (hσ : ContDiffOn ℝ ∞ σ O) {y : X₂} (hy : y ∈ transportedDomain a x₀ O) :
    fderiv ℝ (transportedPerturbation a x₀ b σ) y =
      (b : Y →L[ℝ] Y₂) ∘L fderiv ℝ σ (affineInverse a x₀ y) ∘L (a.symm : X₂ →L[ℝ] X) := by
  have hd : DifferentiableAt ℝ σ (affineInverse a x₀ y) :=
    (hσ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
  have h := (b : Y →L[ℝ] Y₂).hasFDerivAt.comp y (hd.hasFDerivAt.comp y (hasFDerivAt_affineInverse y))
  exact h.fderiv

end DegreeAffineTransport
end MonopoleEquations
