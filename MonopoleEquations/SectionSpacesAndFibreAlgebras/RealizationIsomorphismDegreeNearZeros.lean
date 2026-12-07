import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationIsomorphism
open ParametrizedGaugeSystem

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}

theorem good_freeze_and_match (hS : OperationsPreserveAdmissibility) (hg : 𝒢.IsOrientedIndexZero R) (t : ℝ) (W : Set X) (ho : IsOpen W)
    (hi : ∀ x g, x ∈ W → 𝒢.action t g x ∈ W) (hs : ∀ x ∈ W, (t, x) ∈ 𝒢.domain) (hz : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ W)
    (hne : W.Nonempty) :
    (𝒢.linearPerturbationAt t 0 W).IsOrientedIndexZero (fun _ => R t) ∧ 𝒢.HasSameGermAlongZeros R t (𝒢.linearPerturbationAt t 0 W) (fun _ => R t) 0 := by
  have hc : IsFiniteRankLimit (0 : X →L[ℝ] Y) := by
    refine subset_closure ?_
    show FiniteDimensional ℝ (0 : X →L[ℝ] Y).range
    have : (0 : X →L[ℝ] Y).range = ⊥ := by simp
    rw [this]; infer_instance
  obtain ⟨h1, h2, h3, h4⟩ := (hS X Y L L' G 𝒢 hg.isAdmissible).2.2.2.2 t 0 W ho hi hs contDiffOn_const
    (fun x g _ => by simp) (fun x _ => by
      have : fderiv ℝ (0 : X → Y) x = 0 := by simp
      rw [this]; exact hc)
  refine ⟨⟨h1, h2 hg.cutoffPerturbable, h3 0 R hg.invariantOrientation⟩, rfl, rfl, rfl, rfl, rfl, fun g => (h4 hne g).symm, rfl,
    W, ho, hi, fun x hx => ⟨hs x hx, ⟨mem_univ _, hx⟩, ?_, rfl⟩, hz, fun x hx => hx.1.2⟩
  simp [linearPerturbationAt]

variable {X₂ Y₂ L₂ L₂' G₂ : Type} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂]
  [CompleteSpace L₂] [NormedAddCommGroup L₂'] [NormedSpace ℝ L₂'] [CompleteSpace L₂'] [Group G₂]
  {𝒢₂ : ParametrizedGaugeSystem X₂ Y₂ L₂ L₂' G₂} {R₂ : ℝ → X₂ →L[ℝ] (Y₂ × L₂') × RealCoordinateSpace 0}

theorem hasDegree_of_iso_near_zeros (hS : OperationsPreserveAdmissibility) (hM : SameGermAlongZerosInvariance) (hB : DegreeWellDefined) (hI : DegreeNaturalityUnderIso)
    (hg : 𝒢.IsOrientedIndexZero R) (hg₂ : 𝒢₂.IsOrientedIndexZero R₂) (t t₂ : ℝ) (a : X ≃L[ℝ] X₂) (x₀ : X₂) (b : Y ≃L[ℝ] Y₂)
    (c : L' ≃L[ℝ] L₂')
    (fwd : ∀ g, ∃ g₂, (∀ x, 𝒢₂.action t₂ g₂ (a x + x₀) = a (𝒢.action t g x) + x₀) ∧
      ∀ y, 𝒢₂.equationAction g₂ (b y) = b (𝒢.equationAction g y))
    (bwd : ∀ g₂, ∃ g, (∀ x, 𝒢₂.action t₂ g₂ (a x + x₀) = a (𝒢.action t g x) + x₀) ∧
      ∀ y, 𝒢₂.equationAction g₂ (b y) = b (𝒢.equationAction g y))
    (hF : ∀ x, 𝒢₂.fieldEquation t₂ (a x + x₀) = b (𝒢.fieldEquation t x))
    (hδ : ∀ x v, 𝒢₂.gaugeFixing t₂ (a x + x₀) (a v) = c (𝒢.gaugeFixing t x v))
    (hz : ∀ x, (t, x) ∈ 𝒢.zeroSet → (t₂, a x + x₀) ∈ 𝒢₂.domain)
    (hz₂ : ∀ x, (t₂, a x + x₀) ∈ 𝒢₂.zeroSet → (t, x) ∈ 𝒢.domain) (n : ℤ) (hn : 𝒢.HasDegree R t n) :
    𝒢₂.HasDegree R₂ t₂
      (relativeSign (R₂ t₂) (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) * n) := by
  have hsur : ∀ y : X₂, a (a.symm (y - x₀)) + x₀ = y := fun y => by simp
  by_cases hne : ∃ x, (t, x) ∈ 𝒢.zeroSet
  swap
  · have e1 : 𝒢.zeroSetOn {t} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz' => hne ⟨z.2, ?_⟩
      have : z.1 = t := hz'.2
      rw [← this]; exact hz'.1
    have e2 : 𝒢₂.zeroSetOn {t₂} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz' => hne ⟨a.symm (z.2 - x₀), ?_⟩
      have h1 : z.1 = t₂ := hz'.2
      have h2 : (t₂, a (a.symm (z.2 - x₀)) + x₀) ∈ 𝒢₂.zeroSet := by
        rw [hsur, ← h1]; exact hz'.1
      refine ⟨hz₂ _ h2, ?_⟩
      have h3 : 𝒢₂.fieldEquation t₂ (a (a.symm (z.2 - x₀)) + x₀) = 0 := h2.2
      rw [hF] at h3
      exact b.injective (h3.trans (map_zero b).symm)
    have h0 := (hB X Y L L' G 𝒢 R hg t).2.1 e1
    have : n = 0 := (hB X Y L L' G 𝒢 R hg t).2.2.1 n 0 hn h0
    rw [this, mul_zero]
    exact (hB X₂ Y₂ L₂ L₂' G₂ 𝒢₂ R₂ hg₂ t₂).2.1 e2
  obtain ⟨x₁, hx₁⟩ := hne
  set W : Set X := {x | (t, x) ∈ 𝒢.domain ∧ (t₂, a x + x₀) ∈ 𝒢₂.domain} with hW
  set W₂ : Set X₂ := {y | a.symm (y - x₀) ∈ W} with hW₂
  have hWo : IsOpen W :=
    (hg.isAdmissible.isOpen_domain.preimage (by fun_prop : Continuous fun x : X => (t, x))).inter
      (hg₂.isAdmissible.isOpen_domain.preimage (by fun_prop : Continuous fun x : X => (t₂, a x + x₀)))
  have hW₂o : IsOpen W₂ := hWo.preimage (by fun_prop : Continuous fun y : X₂ => a.symm (y - x₀))
  have hmem : ∀ x, a x + x₀ ∈ W₂ ↔ x ∈ W := fun x => by simp [hW₂]
  have hWi : ∀ x g, x ∈ W → 𝒢.action t g x ∈ W := fun x g hx => by
    obtain ⟨g₂, h, -⟩ := fwd g
    refine ⟨hg.isAdmissible.act_mem_domain _ _ _ hx.1, ?_⟩
    rw [← h]; exact hg₂.isAdmissible.act_mem_domain _ _ _ hx.2
  have hW₂i : ∀ y g, y ∈ W₂ → 𝒢₂.action t₂ g y ∈ W₂ := fun y g₂ hy => by
    obtain ⟨g, h, -⟩ := bwd g₂
    rw [← hsur y, h, hmem]
    exact hWi _ _ hy
  have hx₁W : x₁ ∈ W := ⟨hx₁.1, hz _ hx₁⟩
  obtain ⟨k1, m1⟩ := good_freeze_and_match hS hg t W hWo hWi (fun x hx => hx.1) (fun x hx => ⟨hx.1, hz x hx⟩)
    ⟨x₁, hx₁W⟩
  obtain ⟨k2, m2⟩ := good_freeze_and_match hS hg₂ t₂ W₂ hW₂o hW₂i
    (fun y hy => by rw [← hsur y]; exact hy.2)
    (fun y hy => by
      have h2 : (t₂, a (a.symm (y - x₀)) + x₀) ∈ 𝒢₂.zeroSet := by rw [hsur]; exact hy
      exact ⟨hz₂ _ h2, h2.1⟩)
    ⟨_, (hmem x₁).2 hx₁W⟩
  have d1 := ((hM X Y L L' G 𝒢 hg.isAdmissible R t).2.2 _ _ _ k1.isAdmissible m1).2.2.2.2.2 n hn
  have iso : (𝒢.linearPerturbationAt t 0 W).IsAffineIsoAt 0 (𝒢₂.linearPerturbationAt t₂ 0 W₂) 0 a x₀ b c :=
    ⟨fwd, bwd, fun x => by simp [linearPerturbationAt, hmem], fun x _ => by simp [linearPerturbationAt, hF], fun x v _ => hδ x v⟩
  have d2 := hI X Y L L' G _ _ k1 X₂ Y₂ L₂ L₂' G₂ _ _ k2 0 0 a x₀ b c n iso d1
  have m2' := ((hM X₂ Y₂ L₂ L₂' G₂ 𝒢₂ hg₂.isAdmissible R₂ t₂).2.2 _ _ _ k2.isAdmissible m2).1
  exact ((hM X₂ Y₂ L₂ L₂' G₂ _ k2.isAdmissible _ 0).2.2 _ _ _ hg₂.isAdmissible m2').2.2.2.2.2 _ d2

theorem hasDegree_or_hasDegree_neg_of_relativeSign_mul {t : ℝ} {n : ℤ} (S T : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (h : 𝒢.HasDegree R t (relativeSign S T * n)) :
    𝒢.HasDegree R t n ∨ 𝒢.HasDegree R t (-n) := by
  unfold relativeSign compactPerturbationSign at h
  split_ifs at h
  · left; simpa using h
  · right; simpa using h
end
end RealizationIsomorphism
end MonopoleEquations
