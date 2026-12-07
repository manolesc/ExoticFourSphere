import MonopoleEquations.BundlePairOrientation.DiagonalCocycle
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace DiagonalCocycleIndex

section
variable {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
theorem orthogonalSum_ext {v w : OrthogonalSum W W₁} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
def consCLM (n : ℕ) : OrthogonalSum W (PiLpPower n W) →L[ℝ] PiLpPower (n + 1) W :=
  piLpCLM (Fin.cases (motive := fun _ => OrthogonalSum W (PiLpPower n W) →L[ℝ] W) (orthogonalSumFst W (PiLpPower n W))
    (fun i => piLpProj W i ∘L orthogonalSumSnd W (PiLpPower n W)))
def headTailCLM (n : ℕ) : PiLpPower (n + 1) W →L[ℝ] OrthogonalSum W (PiLpPower n W) := orthogonalSumProd (piLpProj W 0) (piLpCLM fun i => piLpProj W i.succ)

theorem consCLM_isInvertible (n : ℕ) : (consCLM (W := W) n).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse (consCLM n) (headTailCLM n)
    (fun u => orthogonalSum_ext rfl (by ext i; rfl))
    (fun v => by ext j; induction j using Fin.cases <;> rfl), rfl⟩
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
  {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) [Fact CodiffSelfDualSignProperties]
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
include hP

theorem codiffSelfDualIndex_orthogonalSum {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle) :
    M.codiffSelfDualIndex (κ.orthogonalSum κ₁) = M.codiffSelfDualIndex κ + M.codiffSelfDualIndex κ₁ :=
  (((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP 0 W κ hκ).2.2 W₁ κ₁ hκ₁).1

theorem codiffSelfDualIndex_eq_of_isBundleIsomorphism {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle)
    {c : 𝒜.LocalFamily (W →L[ℝ] W₁)} (hc : κ.IsBundleIsomorphism κ₁ c) : M.codiffSelfDualIndex κ₁ = M.codiffSelfDualIndex κ :=
  ((((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP 0 W κ hκ).2.2 W₁ κ₁ hκ₁).2.2 c hc).1

theorem codiffSelfDualSign_eq_of_isBundleIsomorphism (k : ℕ) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle)
    {c : 𝒜.LocalFamily (W →L[ℝ] W₁)} (hc : κ.IsBundleIsomorphism κ₁ c) {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)}
    (hL : κ.IsBundleIsomorphism κ L) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L c a x = c a x ∘L L a x) :
    κ₁.IsBundleIsomorphism κ₁ L₁ ∧ M.codiffSelfDualSign κ₁ k L₁ = M.codiffSelfDualSign κ k L :=
  have H := ((((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ).2.2 W₁ κ₁ hκ₁).2.2 c hc).2 L L₁ hL h
  ⟨H.1, H.2.1⟩

theorem codiffSelfDualSign_orthogonalSum (k : ℕ) {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} (hκ : κ.IsOrthogonalCocycle) (hκ₁ : κ₁.IsOrthogonalCocycle)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)} (hL : κ.IsBundleIsomorphism κ L) (hL₁ : κ₁.IsBundleIsomorphism κ₁ L₁) :
    (κ.orthogonalSum κ₁).IsBundleIsomorphism (κ.orthogonalSum κ₁) (fun a x => orthogonalSumMap (L a x) (L₁ a x)) ∧
      M.codiffSelfDualSign (κ.orthogonalSum κ₁) k (fun a x => orthogonalSumMap (L a x) (L₁ a x)) = M.codiffSelfDualSign κ k L * M.codiffSelfDualSign κ₁ k L₁ :=
  have H := (((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ).2.2 W₁ κ₁ hκ₁).2.1 L L₁ hL hL₁
  ⟨H.1, H.2.1⟩

theorem codiffSelfDualSign_one (k : ℕ) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) : M.codiffSelfDualSign κ k (fun _ _ => 1) = 1 :=
  (((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ).2.1 _ (Or.inl rfl)).1

theorem codiffSelfDualSign_neg_one (k : ℕ) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) :
    M.codiffSelfDualSign κ k (fun _ _ => -1) = if Even (M.codiffSelfDualIndex κ) then 1 else -1 :=
  (((Fact.out : CodiffSelfDualSignProperties) X 𝒜 r s V P B M hP k W κ hκ).2.1 _ (Or.inl rfl)).2.1

omit [FiniteDimensional ℝ W₁] in
theorem codiffSelfDualIndex_and_sign_diagonalCocycle [Fact HasSmoothSectionCalculus] (k : ℕ) : ∀ (n : ℕ) (κ : Fin n → TransitionCocycle 𝒜 W) (L : Fin n → 𝒜.LocalFamily (W →L[ℝ] W)),
    (∀ i, (κ i).IsOrthogonalCocycle) → (∀ i, (κ i).IsBundleIsomorphism (κ i) (L i)) →
    M.codiffSelfDualIndex (diagonalCocycle κ) = ∑ i, M.codiffSelfDualIndex (κ i) ∧ M.codiffSelfDualSign (diagonalCocycle κ) k (diagonalFamily L) = ∏ i, M.codiffSelfDualSign (κ i) k (L i) := by
  intro n
  induction n with
  | zero =>
    intro κ L hv hL
    have hv0 := diagonalCocycle_isOrthogonalCocycle κ hv
    have e0 : ∀ v w : PiLpPower 0 W, v = w := fun v w => (eq_zero_of_piLpPower_zero v).trans (eq_zero_of_piLpPower_zero w).symm
    have e1 : ∀ v w : OrthogonalSum (PiLpPower 0 W) (PiLpPower 0 W), v = w := fun v w => orthogonalSum_ext (e0 _ _) (e0 _ _)
    have hs : (diagonalCocycle κ).IsBundleIsomorphism ((diagonalCocycle κ).orthogonalSum (diagonalCocycle κ)) (fun _ _ => 0) := by
      refine ⟨⟨fun _ => contDiffOn_const, fun a b x _ => ?_⟩, fun a x _ => ?_⟩
      · ext v; exact e1 _ _
      · exact ⟨ContinuousLinearEquiv.equivOfInverse 0 0 (fun v => e0 _ _) (fun w => e1 _ _), rfl⟩
    have hvs := (‹Fact HasSmoothSectionCalculus›.out M.frameGeometry (diagonalCocycle κ) (diagonalCocycle κ)).orthogonalSum_isOrthogonalCocycle hv0 hv0
    have h1 := codiffSelfDualIndex_eq_of_isBundleIsomorphism M hP hv0 hvs hs
    have h2 := codiffSelfDualIndex_orthogonalSum M hP hv0 hv0
    have hF : diagonalFamily L = fun _ _ => 1 := by
      funext a x; ext v i; exact i.elim0
    refine ⟨?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]; linarith
    · rw [hF, codiffSelfDualSign_one M hP k hv0]; simp
  | succ n ih =>
    intro κ L hv hL
    obtain ⟨ih1, ih2⟩ := ih (fun i => κ i.succ) (fun i => L i.succ) (fun i => hv _) (fun i => hL _)
    have hvt := diagonalCocycle_isOrthogonalCocycle (fun i : Fin n => κ i.succ) (fun i => hv i.succ)
    have hvs := (‹Fact HasSmoothSectionCalculus›.out M.frameGeometry (κ 0) (diagonalCocycle fun i : Fin n => κ i.succ)).orthogonalSum_isOrthogonalCocycle (hv 0) hvt
    have hv1 := diagonalCocycle_isOrthogonalCocycle κ hv
    have hc : ((κ 0).orthogonalSum (diagonalCocycle fun i : Fin n => κ i.succ)).IsBundleIsomorphism (diagonalCocycle κ) (fun _ _ => consCLM n) := by
      refine ⟨⟨fun _ => contDiffOn_const, fun a b x _ => ?_⟩, fun _ _ _ => consCLM_isInvertible n⟩
      ext u j; induction j using Fin.cases <;> rfl
    have hLt := diagonalCocycle_isBundleIsomorphism_diagonalFamily _ _ (fun i : Fin n => hL i.succ)
    obtain ⟨hs1, hs2⟩ := codiffSelfDualSign_orthogonalSum M hP k (hv 0) hvt (hL 0) hLt
    obtain ⟨-, hs3⟩ := codiffSelfDualSign_eq_of_isBundleIsomorphism M hP k hvs hv1 hc (L₁ := diagonalFamily L) hs1
      (fun a x _ => by ext u j; induction j using Fin.cases <;> rfl)
    refine ⟨?_, ?_⟩
    · rw [codiffSelfDualIndex_eq_of_isBundleIsomorphism M hP hvs hv1 hc, codiffSelfDualIndex_orthogonalSum M hP (hv 0) hvt, ih1, Fin.sum_univ_succ]
    · rw [hs3, hs2, ih2, Fin.prod_univ_succ]

end
end DiagonalCocycleIndex
end MonopoleEquations
