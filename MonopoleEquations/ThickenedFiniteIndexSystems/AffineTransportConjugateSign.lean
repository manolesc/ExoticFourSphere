import MonopoleEquations.ThickenedFiniteIndexSystems.AffineTransportPerturbation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace DegreeAffineTransport

section
variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

lemma isInvertible_conjugate {S : E →L[ℝ] F} (h : S.IsInvertible) (A : E ≃L[ℝ] E') (B : F ≃L[ℝ] F') :
    (conjugate A B S).IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨A.symm.trans (e.trans B), by ext; simp [conjugate]⟩

lemma conjugate_sub (A : E ≃L[ℝ] E') (B : F ≃L[ℝ] F') (S T : E →L[ℝ] F) :
    conjugate A B (S - T) = conjugate A B S - conjugate A B T := by
  ext; simp [conjugate]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']

lemma isFiniteRankLimit_conjugate (hC : ApproximableIsClosedIdeal) (A : E ≃L[ℝ] E') (B : F ≃L[ℝ] F') {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate A B K) :=
  (hC E' F F').2.2.2.2.1 _ _ ((hC E' E F).2.2.2.2.2.1 _ _ h)

lemma relativeSign_conjugate_eq_mul (hRs : RelativeSignCalculus) (hC : ApproximableIsClosedIdeal) (A : E ≃L[ℝ] E') (B : F ≃L[ℝ] F')
    (R₁ T₁ : E →L[ℝ] F) (R₂ : E' →L[ℝ] F') (hR1 : R₁.IsInvertible) (hT1 : T₁.IsInvertible)
    (hR2 : R₂.IsInvertible) (hc1 : IsFiniteRankLimit (T₁ - R₁)) (hc2 : IsFiniteRankLimit (conjugate A B T₁ - R₂)) :
    relativeSign R₂ (conjugate A B T₁) = relativeSign R₂ (conjugate A B R₁) * relativeSign R₁ T₁ := by
  have hc3 : IsFiniteRankLimit (conjugate A B R₁ - R₂) := by
    have e : conjugate A B R₁ - R₂ = (conjugate A B T₁ - R₂) + (-1 : ℝ) • conjugate A B (T₁ - R₁) := by
      rw [conjugate_sub, neg_one_smul]; abel
    rw [e]
    exact (hC E' F' F').2.1 _ _ hc2 ((hC E' F' F').2.2.1 _ _ (isFiniteRankLimit_conjugate hC A B hc1))
  have h2 := ((hRs E' F').2.1 R₂ (conjugate A B R₁) (conjugate A B T₁) hR2 (isInvertible_conjugate hR1 A B) (isInvertible_conjugate hT1 A B)
    hc3 hc2).1
  have h3 := ((hRs E F).2.2 R₁ T₁ hR1 hT1 hc1).2.1 E' F' A B
  rw [h2, h3]
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

lemma exists_zero_orbit_representatives (𝒮 : ParametrizedGaugeSystem X Y L L' G) (t : ℝ)
    (hQ : ∀ z z', 𝒮.toOrbitSpace z = 𝒮.toOrbitSpace z' → z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒮.action z.1 g z.2)
    (hfin : (𝒮.orbitZeroSetOn {t}).Finite) :
    ∃ (m : ℕ) (x : Fin m → X), (∀ i, (t, x i) ∈ 𝒮.zeroSet) ∧ (∀ i j g, x j = 𝒮.action t g (x i) → i = j) ∧
      ∀ y, (t, y) ∈ 𝒮.zeroSet → ∃ i g, y = 𝒮.action t g (x i) := by
  classical
  let s := hfin.toFinset
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hmem : ∀ i, ∃ z ∈ 𝒮.zeroSetOn {t}, 𝒮.toOrbitSpace z = (e i : 𝒮.OrbitSpace) := fun i => by
    exact hfin.mem_toFinset.1 (e i).2
  choose z hz hπ using hmem
  have hz1 : ∀ i, (z i).1 = t := fun i => (hz i).2
  refine ⟨s.card, fun i => (z i).2, fun i => ?_, fun i j g h => ?_, fun y hy => ?_⟩
  · have h := (hz i).1
    rwa [← hz1 i]
  · apply e.injective
    apply Subtype.ext
    rw [← hπ i, ← hπ j]
    apply Quot.sound
    refine ⟨by rw [hz1 i, hz1 j], g, ?_⟩
    rw [hz1 i]
    exact h
  · have hq : 𝒮.toOrbitSpace (t, y) ∈ 𝒮.orbitZeroSetOn {t} := ⟨(t, y), ⟨hy, rfl⟩, rfl⟩
    have hs : 𝒮.toOrbitSpace (t, y) ∈ s := hfin.mem_toFinset.2 hq
    refine ⟨e.symm ⟨_, hs⟩, ?_⟩
    have h1 : 𝒮.toOrbitSpace (z (e.symm ⟨_, hs⟩)) = 𝒮.toOrbitSpace (t, y) := by
      rw [hπ]; simp
    obtain ⟨-, g, hg⟩ := hQ _ _ h1
    refine ⟨g, ?_⟩
    rw [hz1] at hg
    exact hg
end

section
variable {X Y X₂ Y₂ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂]
  {a : X ≃L[ℝ] X₂} {x₀ : X₂} {b : Y ≃L[ℝ] Y₂} {σ : X → Y} {O : Set X}

lemma isFiniteRankLimit_fderiv_transportedPerturbation (hC : ApproximableIsClosedIdeal) (hO : IsOpen O) (hσ : ContDiffOn ℝ ∞ σ O)
    (hσc : ∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) : ∀ y ∈ transportedDomain a x₀ O, IsFiniteRankLimit (fderiv ℝ (transportedPerturbation a x₀ b σ) y) := by
  intro y hy
  rw [fderiv_transportedPerturbation hO hσ hy]
  exact (hC X₂ Y Y₂).2.2.2.2.1 _ _ ((hC X₂ X Y).2.2.2.2.2.1 _ _ (hσc _ hy))
end

end DegreeAffineTransport
end MonopoleEquations
