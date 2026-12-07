import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealStructureConjugation

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem isOrientedIndexZero_freeze_and_sameGerm (hS : OperationsPreserveAdmissibility) (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hG : 𝒢.IsOrientedIndexZero R)
    (t : ℝ) (W : Set X) (hW : IsOpen W) (hinv : ∀ x g, x ∈ W → 𝒢.action t g x ∈ W)
    (hsub : ∀ x ∈ W, (t, x) ∈ 𝒢.domain) (hZ : ∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ W) (hne : W.Nonempty) :
    (𝒢.linearPerturbationAt t (fun _ => 0) W).IsOrientedIndexZero (fun _ => R t) ∧
      𝒢.HasSameGermAlongZeros R t (𝒢.linearPerturbationAt t (fun _ => 0) W) (fun _ => R t) 0 := by
  have h0 : IsFiniteRankLimit (0 : X →L[ℝ] Y) := by
    apply subset_closure
    show FiniteDimensional ℝ (LinearMap.range ((0 : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    infer_instance
  obtain ⟨h1, h2, h3, h4⟩ := (hS X Y L L' G 𝒢 hG.isAdmissible).2.2.2.2 t (fun _ => 0) W hW hinv hsub
    contDiffOn_const (fun x g _ => (map_zero _).symm) (fun x _ => by rw [fderiv_fun_const]; exact h0)
  refine ⟨⟨h1, h2 hG.cutoffPerturbable, h3 0 R hG.invariantOrientation⟩, rfl, rfl, rfl, rfl, rfl, fun g => (h4 hne g).symm, rfl,
    W, hW, hinv, fun x hx => ⟨hsub x hx, ⟨trivial, hx⟩, ?_, rfl⟩, hZ, fun x hx => hx.1.2⟩
  show 𝒢.fieldEquation t x = 𝒢.fieldEquation t x + (0 : ℝ) • (0 : Y)
  simp

theorem hasDegree_withFieldEquation_of_affine_conj (hS : OperationsPreserveAdmissibility) (hM : SameGermAlongZerosInvariance) (hB : DegreeWellDefined) (hI : DegreeNaturalityUnderIso)
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (F : ℝ → X → Y) (Ω₁ Ω₂ : Set (ℝ × X)) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (h₁ : (𝒢.withFieldEquation F Ω₁).IsOrientedIndexZero R) (h₂ : (𝒢.withFieldEquation F Ω₂).IsOrientedIndexZero R) (t : ℝ) (a : X ≃L[ℝ] X) (x₀ : X)
    (b : Y ≃L[ℝ] Y) (c : L' ≃L[ℝ] L') (ha : ∀ x, a (a x + x₀) + x₀ = x) (hb : ∀ y, b (b y) = y)
    (hg : ∀ g, ∃ g₂, (∀ x, 𝒢.action t g₂ (a x + x₀) = a (𝒢.action t g x) + x₀) ∧
      ∀ y, 𝒢.equationAction g₂ (b y) = b (𝒢.equationAction g y))
    (hF : ∀ x, F t (a x + x₀) = b (F t x)) (hδ : ∀ x v, 𝒢.gaugeFixing t (a x + x₀) (a v) = c (𝒢.gaugeFixing t x v))
    (h12 : ∀ x, (t, x) ∈ (𝒢.withFieldEquation F Ω₁).zeroSet → (t, a x + x₀) ∈ Ω₂)
    (h21 : ∀ x, (t, x) ∈ (𝒢.withFieldEquation F Ω₂).zeroSet → (t, a x + x₀) ∈ Ω₁)
    (hs : ∀ x, (t, x) ∈ Ω₁ → relativeSign (R t) (conjugate a ((b.prodCongr c).prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t)) = 1)
    (n : ℤ) (hn : (𝒢.withFieldEquation F Ω₁).HasDegree R t n) : (𝒢.withFieldEquation F Ω₂).HasDegree R t n := by
  have hc : Continuous fun x => ((t, a x + x₀) : ℝ × X) :=
    continuous_const.prodMk (a.continuous.add continuous_const)
  have hc0 : Continuous fun x : X => ((t, x) : ℝ × X) := continuous_const.prodMk continuous_id
  let W₁ : Set X := {x | (t, x) ∈ Ω₁ ∧ (t, a x + x₀) ∈ Ω₂}
  let W₂ : Set X := {x | (t, x) ∈ Ω₂ ∧ (t, a x + x₀) ∈ Ω₁}
  have o₁ : IsOpen W₁ := (h₁.isAdmissible.isOpen_domain.preimage hc0).inter (h₂.isAdmissible.isOpen_domain.preimage hc)
  have o₂ : IsOpen W₂ := (h₂.isAdmissible.isOpen_domain.preimage hc0).inter (h₁.isAdmissible.isOpen_domain.preimage hc)
  have i₁ : ∀ x g, x ∈ W₁ → 𝒢.action t g x ∈ W₁ := fun x g hx => by
    obtain ⟨g₂, hg₂, -⟩ := hg g
    refine ⟨h₁.isAdmissible.act_mem_domain t x g hx.1, ?_⟩
    rw [← hg₂]; exact h₂.isAdmissible.act_mem_domain t _ g₂ hx.2
  have i₂ : ∀ x g, x ∈ W₂ → 𝒢.action t g x ∈ W₂ := fun x g hx => by
    obtain ⟨g₂, hg₂, -⟩ := hg g
    refine ⟨h₂.isAdmissible.act_mem_domain t x g hx.1, ?_⟩
    rw [← hg₂]; exact h₁.isAdmissible.act_mem_domain t _ g₂ hx.2
  have hdom : ∀ x, x ∈ W₁ ↔ a x + x₀ ∈ W₂ := fun x => by
    show _ ∧ _ ↔ _ ∧ (t, a (a x + x₀) + x₀) ∈ Ω₁
    rw [ha, and_comm]
  by_cases hne : W₁.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    obtain ⟨g₁, m₁⟩ := isOrientedIndexZero_freeze_and_sameGerm hS _ R h₁ t W₁ o₁ i₁ (fun x hx => hx.1)
      (fun x hx => ⟨hx.1, h12 x hx⟩) ⟨x₁, hx₁⟩
    obtain ⟨g₂, m₂⟩ := isOrientedIndexZero_freeze_and_sameGerm hS _ R h₂ t W₂ o₂ i₂ (fun x hx => hx.1)
      (fun x hx => ⟨hx.1, h21 x hx⟩) ⟨_, (hdom x₁).1 hx₁⟩
    have d₁ := ((hM X Y L L' G _ h₁.isAdmissible R t).2.2 _ _ 0 g₁.isAdmissible m₁).2.2.2.2.2 n hn
    have iso : ((𝒢.withFieldEquation F Ω₁).linearPerturbationAt t (fun _ => 0) W₁).IsAffineIsoAt 0
        ((𝒢.withFieldEquation F Ω₂).linearPerturbationAt t (fun _ => 0) W₂) 0 a x₀ b c := by
      refine ⟨hg, fun g₂ => ?_, fun x => ?_, fun x _ => ?_, fun x v _ => hδ x v⟩
      · obtain ⟨g, h1, h2⟩ := hg g₂
        refine ⟨g, fun x => ?_, fun y => ?_⟩
        · have := h1 (a x + x₀)
          rw [ha] at this
          show 𝒢.action t g₂ (a x + x₀) = a (𝒢.action t g x) + x₀
          rw [this, ha]
        · have := h2 (b y)
          rw [hb] at this
          show 𝒢.equationAction g₂ (b y) = b (𝒢.equationAction g y)
          rw [this, hb]
      · show ((0 : ℝ) ∈ univ ∧ x ∈ W₁) ↔ ((0 : ℝ) ∈ univ ∧ a x + x₀ ∈ W₂)
        rw [hdom]
      · show F t (a x + x₀) + (0 : ℝ) • (0 : Y) = b (F t x + (0 : ℝ) • (0 : Y))
        simp [hF]
    have d₂ := hI X Y L L' G _ _ g₁ X Y L L' G _ _ g₂ 0 0 a x₀ b c n iso d₁
    simp only [hs x₁ hx₁.1, one_mul] at d₂
    have m₂' := ((hM X Y L L' G _ h₂.isAdmissible R t).2.2 _ _ 0 g₂.isAdmissible m₂).1
    exact ((hM X Y L L' G _ g₂.isAdmissible _ 0).2.2 _ _ t h₂.isAdmissible m₂').2.2.2.2.2 n d₂
  · have z₁ : (𝒢.withFieldEquation F Ω₁).zeroSetOn {t} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hne ⟨z.2, ?_⟩
      obtain ⟨s, x⟩ := z
      obtain ⟨hz, rfl⟩ := hz
      exact ⟨hz.1, h12 x hz⟩
    have z₂ : (𝒢.withFieldEquation F Ω₂).zeroSetOn {t} = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => hne ⟨a z.2 + x₀, ?_⟩
      obtain ⟨s, x⟩ := z
      obtain ⟨hz, rfl⟩ := hz
      rw [hdom, ha]
      exact ⟨hz.1, h21 x hz⟩
    have e := (hB X Y L L' G _ R h₁ t).2.2.1 n 0 hn ((hB X Y L L' G _ R h₁ t).2.1 z₁)
    rw [e]
    exact (hB X Y L L' G _ R h₂ t).2.1 z₂
end

end RealStructureConjugation
end MonopoleEquations
