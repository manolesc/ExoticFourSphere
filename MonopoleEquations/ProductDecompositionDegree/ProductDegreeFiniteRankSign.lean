import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionDegree
open ParametrizedGaugeSystem ContinuousLinearMap

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'
theorem isFiniteRankLimit_smul [Fact ApproximableIsClosedIdeal] (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h
theorem isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have := isFiniteRankLimit_add h (isFiniteRankLimit_smul (-1) h'); rwa [neg_one_smul, ← sub_eq_add_neg] at this
theorem isFiniteRankLimit_clm_comp [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h
theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  have : (0 : E →L[ℝ] F).range = ⊥ := by ext y; simp
  rw [this]; infer_instance
theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := subset_closure isFiniteRank_zero

theorem relativeSign_eq_one_or_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := by
  unfold relativeSign compactPerturbationSign; split_ifs <;> simp

theorem isFiniteRankLimit_sub_of_prod_zero [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F}
    (h : IsFiniteRankLimit (K.prod (0 : E →L[ℝ] RealCoordinateSpace 0) - K'.prod (0 : E →L[ℝ] RealCoordinateSpace 0))) : IsFiniteRankLimit (K - K') := by
  have := isFiniteRankLimit_clm_comp (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)) h
  have e : (ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0)) ∘L
      (K.prod (0 : E →L[ℝ] RealCoordinateSpace 0) - K'.prod (0 : E →L[ℝ] RealCoordinateSpace 0)) = K - K' := by
    ext x; simp
  rwa [e] at this

theorem surjective_of_isInvertible_prod_prod_zero {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : E →L[ℝ] A) (g : E →L[ℝ] B) (h : ((f.prod g).prod (0 : E →L[ℝ] C)).IsInvertible) :
    Function.Surjective f := by
  obtain ⟨e, he⟩ := h
  intro a
  refine ⟨e.symm ((a, 0), 0), ?_⟩
  have h2 : ((f.prod g).prod (0 : E →L[ℝ] C)) (e.symm ((a, 0), 0)) = ((a, 0), 0) := by
    rw [← he]; exact e.apply_symm_apply _
  simpa using congrArg (fun p => p.1.1) h2
end

section
variable {E F E₁ F₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]

theorem exists_sign_relativeSign_eq_mul_relativeSign [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] (q : ℕ) (R : E →L[ℝ] F) (R₁ : E₁ →L[ℝ] F₁)
    (Tf S : Fin q → E →L[ℝ] F) (P : Fin q → E₁ →L[ℝ] F₁)
    (hR : ∀ _ : Fin q, R.IsInvertible) (hR₁ : ∀ _ : Fin q, R₁.IsInvertible)
    (hTf : ∀ j, (Tf j).IsInvertible) (hS : ∀ j, (S j).IsInvertible) (hP : ∀ j, (P j).IsInvertible)
    (hTfR : ∀ j, IsFiniteRankLimit (Tf j - R)) (hTfS : ∀ j, IsFiniteRankLimit (Tf j - S j)) (hSS : ∀ i j, IsFiniteRankLimit (S j - S i))
    (hPR : ∀ j, IsFiniteRankLimit (P j - R₁)) (h1 : ∀ j, relativeSign (S j) (Tf j) = 1)
    (hSP : ∀ i j, relativeSign (S i) (S j) = relativeSign (P i) (P j)) :
    ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ j, relativeSign R (Tf j) = κ * relativeSign R₁ (P j) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, Or.inl rfl, fun j => j.elim0⟩
  set j₀ : Fin q := ⟨0, hq⟩
  have hA := (Fact.out : RelativeSignCalculus) E F
  have hB := (Fact.out : RelativeSignCalculus) E₁ F₁
  have hS0R : IsFiniteRankLimit (S j₀ - R) := by
    have := isFiniteRankLimit_sub (hTfR j₀) (hTfS j₀)
    rwa [sub_sub_sub_cancel_left] at this
  refine ⟨relativeSign R (S j₀) * relativeSign R₁ (P j₀), ?_, fun j => ?_⟩
  · rcases relativeSign_eq_one_or_neg_one R (S j₀) with h | h <;> rcases relativeSign_eq_one_or_neg_one R₁ (P j₀) with h' | h' <;> simp [h, h']
  · have e1 := (hA.2.1 R (S j₀) (Tf j) (hR j₀) (hS j₀) (hTf j) hS0R (hTfR j)).1
    have hTS0 : IsFiniteRankLimit (Tf j - S j₀) := by
      have := isFiniteRankLimit_add (hTfS j) (hSS j₀ j); rwa [sub_add_sub_cancel] at this
    have e2 := (hA.2.1 (S j₀) (S j) (Tf j) (hS j₀) (hS j) (hTf j) (hSS j₀ j) hTS0).1
    have e3 := (hB.2.1 R₁ (P j₀) (P j) (hR₁ j₀) (hP j₀) (hP j) (hPR j₀) (hPR j)).1
    rw [e1, e2, h1 j, hSP j₀ j, mul_one, e3]
    rcases relativeSign_eq_one_or_neg_one R₁ (P j₀) with h | h <;> rw [h] <;> ring
end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem linearPerturbationAt_linearPerturbationAt_zero (t : ℝ) (O' : Set X) (σ : X → Y) (O : Set X) :
    (𝒢.linearPerturbationAt t (0 : X → Y) O').linearPerturbationAt 0 σ O = 𝒢.linearPerturbationAt t σ O := by
  simp only [ParametrizedGaugeSystem.linearPerturbationAt, Pi.zero_apply, smul_zero, add_zero]

theorem eq_action_inv_of_action_eq (hv : 𝒢.IsAdmissible) {s : ℝ} {g : G} {w w' : X} (h : 𝒢.action s g w = w') :
    w = 𝒢.action s g⁻¹ w' := by
  rw [← h, ← hv.act_mul, inv_mul_cancel, hv.act_one]

theorem action_mem_zeroSet (hv : 𝒢.IsAdmissible) {s : ℝ} {z : X} (hz : (s, z) ∈ 𝒢.zeroSet) (g : G) :
    (s, 𝒢.action s g z) ∈ 𝒢.zeroSet := by
  refine ⟨hv.act_mem_domain s z g hz.1, ?_⟩
  show 𝒢.fieldEquation s (𝒢.action s g z) = 0
  rw [hv.equation_act s z g hz.1, show 𝒢.fieldEquation s z = 0 from hz.2, map_zero]
end

theorem exists_orbit_representatives_of_finite [Fact OrbitMapOpenSeparated] {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L']
    [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (s : ℝ)
    (hfin : (𝒢.orbitZeroSetOn {s}).Finite) :
    ∃ (q : ℕ) (y : Fin q → X), (∀ j, (s, y j) ∈ 𝒢.zeroSet) ∧ (∀ i j g, y j = 𝒢.action s g (y i) → i = j) ∧
      ∀ x, (s, x) ∈ 𝒢.zeroSet → ∃ i g, x = 𝒢.action s g (y i) := by
  have hQ := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv).2.2.1
  have := hfin.fintype
  let f := (Fintype.equivFin (𝒢.orbitZeroSetOn {s})).symm
  have hz : ∀ j, ∃ z, z ∈ 𝒢.zeroSetOn {s} ∧ 𝒢.toOrbitSpace z = (f j : 𝒢.OrbitSpace) := fun j => (f j).2
  choose z hzZ hzπ using hz
  have hz1 : ∀ j, z j = (s, (z j).2) := fun j => Prod.ext (Set.mem_singleton_iff.1 (hzZ j).2) rfl
  refine ⟨_, fun j => (z j).2, fun j => ?_, fun i j g h => ?_, fun x hx => ?_⟩
  · rw [← hz1 j]; exact (hzZ j).1
  · apply f.injective; apply Subtype.ext
    rw [← hzπ i, ← hzπ j, hz1 i, hz1 j]
    exact (hQ _ _).2 ⟨rfl, g, h⟩
  · have hm : 𝒢.toOrbitSpace (s, x) ∈ 𝒢.orbitZeroSetOn {s} := ⟨(s, x), ⟨hx, rfl⟩, rfl⟩
    set i := f.symm ⟨_, hm⟩
    have hi : 𝒢.toOrbitSpace (z i) = 𝒢.toOrbitSpace (s, x) := by rw [hzπ i]; simp [i]
    rw [hz1 i] at hi
    obtain ⟨-, g, hg⟩ := (hQ _ _).1 hi
    exact ⟨i, g, hg⟩

end ProductDecompositionDegree
end MonopoleEquations
