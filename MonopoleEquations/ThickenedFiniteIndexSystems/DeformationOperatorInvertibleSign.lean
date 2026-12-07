import MonopoleEquations.ThickenedFiniteIndexSystems.SignedZeroCountSliceSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem isInvertible_deformationOperator_action_and_relativeSign_eq [Fact OrbitDirectionsEquivariant] [Fact RelativeSignCalculus] [Fact ApproximableIsClosedIdeal] (h𝒢 : 𝒢.IsAdmissible) (hR : 𝒢.InvariantOrientation 0 R)
    {t : ℝ} {x : X} (hΩ : (t, x) ∈ 𝒢.domain) (hT : (𝒢.deformationOperator t x).IsInvertible) (g : G) :
    (𝒢.deformationOperator t (𝒢.action t g x)).IsInvertible ∧
      relativeSign (R t) ((𝒢.deformationOperator t (𝒢.action t g x)).prod 0) = relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) := by
  have hOrb := ((((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 h𝒢).2.2.2.2 t x hΩ).2 g).2
  set a := 𝒢.configurationAction g
  set b := ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (ContinuousLinearEquiv.refl ℝ (RealCoordinateSpace 0))
  set T1 := (𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)
  have hT2 : (𝒢.deformationOperator t (𝒢.action t g x)).prod (0 : X →L[ℝ] RealCoordinateSpace 0) = conjugate a b T1 := by
    rw [hOrb]
    exact ContinuousLinearMap.ext fun w => Prod.ext rfl (Subsingleton.elim _ _)
  have hcj : ∀ S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0, S.IsInvertible → (conjugate a b S).IsInvertible :=
    fun S hS => ContinuousLinearMap.isInvertible_equiv.comp
      (hS.comp ContinuousLinearMap.isInvertible_equiv)
  have hT1 : T1.IsInvertible := (isInvertible_prod_zero_iff _).2 hT
  have hT2i : ((𝒢.deformationOperator t (𝒢.action t g x)).prod (0 : X →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
    rw [hT2]; exact hcj _ hT1
  refine ⟨(isInvertible_prod_zero_iff _).1 hT2i, ?_⟩
  obtain ⟨hRi, hC1⟩ := hR.isInvertible_and_isFiniteRankLimit_sub t x hΩ
  have hC2 := (hR.isInvertible_and_isFiniteRankLimit_sub t _ (h𝒢.act_mem_domain t x g hΩ)).2
  have hgauge : relativeSign (R t) (conjugate a b (R t)) = 1 := hR.relativeSign_conjugate_eq_one t x g hΩ
  have hCI := (Fact.out : ApproximableIsClosedIdeal) X ((Y × L') × RealCoordinateSpace 0) ((Y × L') × RealCoordinateSpace 0)
  have hCI' := (Fact.out : ApproximableIsClosedIdeal) X X ((Y × L') × RealCoordinateSpace 0)
  have hC3 : IsFiniteRankLimit (conjugate a b (T1 - R t)) :=
    hCI.2.2.2.2.1 _ (b : (Y × L') × RealCoordinateSpace 0 →L[ℝ] (Y × L') × RealCoordinateSpace 0)
      (hCI'.2.2.2.2.2.1 _ (a.symm : X →L[ℝ] X) hC1)
  have hsplit : conjugate a b (R t) - R t =
      ((𝒢.deformationOperator t (𝒢.action t g x)).prod (0 : X →L[ℝ] RealCoordinateSpace 0) - R t) + (-1 : ℝ) • conjugate a b (T1 - R t) := by
    have hlin : conjugate a b (T1 - R t) = conjugate a b T1 - conjugate a b (R t) := by
      simp only [conjugate, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [hT2, hlin, neg_smul, one_smul]
    abel
  have hC4 : IsFiniteRankLimit (conjugate a b (R t) - R t) := by
    rw [hsplit]; exact hCI.2.1 _ _ hC2 (hCI.2.2.1 _ _ hC3)
  have hRA := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace 0)
  have h1 := (hRA.2.1 (R t) (conjugate a b (R t)) _ hRi (hcj _ hRi) hT2i hC4 hC2).1
  have h2 := (hRA.2.2 (R t) T1 hRi hT1 hC1).2.1 X ((Y × L') × RealCoordinateSpace 0) a b
  rw [h1, hgauge, one_mul, hT2, h2]

end SignedZeroCount
end MonopoleEquations
