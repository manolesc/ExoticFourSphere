import MonopoleEquations.ThickenedFiniteIndexSystems.AffineTransportPerturbation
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

lemma mem_zeroSet_linearPerturbationAt_iff (s : ℝ) (x : X) : (s, x) ∈ (𝒢.linearPerturbationAt t σ O).zeroSet ↔ x ∈ O ∧ 𝒢.fieldEquation t x + s • σ x = 0 := by
  show ((s, x) ∈ (univ ×ˢ O : Set (ℝ × X)) ∧ 𝒢.fieldEquation t x + s • σ x = 0) ↔ _
  simp

lemma affine_mem_zeroSet_transport_iff (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (s : ℝ) (x : X) :
    (s, a x + x₀) ∈ (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).zeroSet ↔ (s, x) ∈ (𝒢.linearPerturbationAt t σ O).zeroSet := by
  rw [mem_zeroSet_linearPerturbationAt_iff, mem_zeroSet_linearPerturbationAt_iff]
  simp only [transportedDomain, transportedPerturbation, mem_setOf_eq, affineInverse_apply_add]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, (b.map_eq_zero_iff).1 ?_⟩
    rw [map_add, map_smul, ← hiso.fieldEquation_map x (hOΩ x hx)]
    exact h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [hiso.fieldEquation_map x (hOΩ x hx), ← map_smul, ← map_add, h, map_zero]

lemma linearizedEquation_transport_eq_comp (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hV : 𝒢.IsAdmissible) (hO : IsOpen O)
    (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (hσ : ContDiffOn ℝ ∞ σ O) (s : ℝ) {x : X} (hx : x ∈ O) :
    (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).linearizedEquation s (a x + x₀) =
      (b : Y →L[ℝ] Y₂) ∘L (𝒢.linearPerturbationAt t σ O).linearizedEquation s x ∘L (a.symm : X₂ →L[ℝ] X) := by
  have hFd : DifferentiableAt ℝ (fun x => 𝒢.fieldEquation t x) x := by
    have h1 : DifferentiableAt ℝ (fun z : ℝ × X => 𝒢.fieldEquation z.1 z.2) (t, x) :=
      (hV.contDiffOn_equation.contDiffAt (hV.isOpen_domain.mem_nhds (hOΩ x hx))).differentiableAt (by simp)
    exact h1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
  have hσd : DifferentiableAt ℝ σ x := (hσ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fun x => 𝒢.fieldEquation t x + s • σ x) (affineInverse a x₀ (a x + x₀)) := by
    rw [affineInverse_apply_add]; exact hFd.add (hσd.const_smul s)
  have hm : a x + x₀ ∈ transportedDomain a x₀ O := by simp [transportedDomain, hx]
  have heq : (fun y => 𝒢₂.fieldEquation t₂ y + s • transportedPerturbation a x₀ b σ y) =ᶠ[𝓝 (a x + x₀)]
      fun y => b ((fun x => 𝒢.fieldEquation t x + s • σ x) (affineInverse a x₀ y)) := by
    filter_upwards [(isOpen_transportedDomain hO).mem_nhds hm] with y hy
    have h := hiso.fieldEquation_map (affineInverse a x₀ y) (hOΩ _ hy)
    rw [apply_affineInverse_add] at h
    simp only [transportedPerturbation, h, map_add, map_smul]
  show fderiv ℝ (fun y => 𝒢₂.fieldEquation t₂ y + s • transportedPerturbation a x₀ b σ y) (a x + x₀) = _
  rw [heq.fderiv_eq]
  have hd := (b : Y →L[ℝ] Y₂).hasFDerivAt.comp (a x + x₀)
    (hfd.hasFDerivAt.comp (a x + x₀) (hasFDerivAt_affineInverse (a x + x₀)))
  rw [affineInverse_apply_add] at hd
  exact hd.fderiv

lemma gaugeFixing_transport_eq_comp (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (s : ℝ) {x : X} (hx : (t, x) ∈ 𝒢.domain) :
    (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).gaugeFixing s (a x + x₀) = (c : L' →L[ℝ] L₂') ∘L (𝒢.linearPerturbationAt t σ O).gaugeFixing s x ∘L (a.symm : X₂ →L[ℝ] X) := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h := hiso.gaugeFixing_map x (a.symm w) hx
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

lemma deformationOperator_transport_eq_conjugate (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hV : 𝒢.IsAdmissible) (hO : IsOpen O)
    (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (hσ : ContDiffOn ℝ ∞ σ O) (s : ℝ) {x : X} (hx : x ∈ O) :
    ((𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).deformationOperator s (a x + x₀)).prod (0 : X₂ →L[ℝ] RealCoordinateSpace 0) =
      conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (((𝒢.linearPerturbationAt t σ O).deformationOperator s x).prod 0) := by
  unfold ParametrizedGaugeSystem.deformationOperator
  rw [linearizedEquation_transport_eq_comp hiso hV hO hOΩ hσ s hx, gaugeFixing_transport_eq_comp hiso s (hOΩ x hx)]
  refine ContinuousLinearMap.ext fun w => ?_
  simp [conjugate]

lemma surjective_linearizedEquation_transport (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hV : 𝒢.IsAdmissible) (hO : IsOpen O)
    (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (hσ : ContDiffOn ℝ ∞ σ O) (s : ℝ) {x : X} (hx : x ∈ O)
    (h : Function.Surjective ((𝒢.linearPerturbationAt t σ O).linearizedEquation s x)) : Function.Surjective ((𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).linearizedEquation s (a x + x₀)) := by
  rw [linearizedEquation_transport_eq_comp hiso hV hO hOΩ hσ s hx]
  intro w
  obtain ⟨v, hv⟩ := h (b.symm w)
  exact ⟨a v, by simp [hv]⟩

lemma exists_compact_orbit_cover_transport (hiso : 𝒢.IsAffineIsoAt t 𝒢₂ t₂ a x₀ b c) (hOΩ : ∀ x ∈ O, (t, x) ∈ 𝒢.domain) (S : Set ℝ)
    (hK : ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ (𝒢.linearPerturbationAt t σ O).zeroSetOn S ∧
      ∀ z ∈ (𝒢.linearPerturbationAt t σ O).zeroSetOn S, ∃ g, (z.1, (𝒢.linearPerturbationAt t σ O).action z.1 g z.2) ∈ K) :
    ∃ K : Set (ℝ × X₂), IsCompact K ∧ K ⊆ (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).zeroSetOn S ∧
      ∀ z ∈ (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).zeroSetOn S, ∃ g, (z.1, (𝒢₂.linearPerturbationAt t₂ (transportedPerturbation a x₀ b σ) (transportedDomain a x₀ O)).action z.1 g z.2) ∈ K := by
  obtain ⟨K, hKc, hKs, hKg⟩ := hK
  refine ⟨(fun z : ℝ × X => (z.1, a z.2 + x₀)) '' K,
    hKc.image (continuous_fst.prodMk ((a.continuous.comp continuous_snd).add continuous_const)),
    ?_, ?_⟩
  · rintro _ ⟨⟨s, x⟩, hz, rfl⟩
    have h := hKs hz
    exact ⟨(affine_mem_zeroSet_transport_iff hiso hOΩ s x).2 h.1, h.2⟩
  · rintro ⟨s, y⟩ ⟨hz, hs⟩
    have hz1 : (s, affineInverse a x₀ y) ∈ (𝒢.linearPerturbationAt t σ O).zeroSet := (affine_mem_zeroSet_transport_iff hiso hOΩ s _).1 (by rwa [apply_affineInverse_add])
    obtain ⟨g, hg⟩ := hKg (s, affineInverse a x₀ y) ⟨hz1, hs⟩
    obtain ⟨g₂, hg₂, -⟩ := hiso.exists_intertwining_of_source g
    refine ⟨g₂, (s, 𝒢.action t g (affineInverse a x₀ y)), hg, ?_⟩
    show (s, a (𝒢.action t g (affineInverse a x₀ y)) + x₀) = (s, 𝒢₂.action t₂ g₂ y)
    rw [← hg₂, apply_affineInverse_add]

end DegreeAffineTransport
end MonopoleEquations
