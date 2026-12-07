import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace RestrictionIndexComparison

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁}

theorem frameChange_eq_of_isRestriction {σ : Fin s₁ → Fin s} {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} (h : IsRestriction σ B B₁) (a b : Fin 𝒜.numCharts)
    (x : RealFourSpace) : SpinGaugeMonoid.frameChange (B₁.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := by
  simp only [SpinGaugeMonoid.frameChange, h a b x, SpinGaugeMonoid.restrict]

theorem frameGeometry_eq_of_frameChange_eq {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} (M : CompatibleMetric B) (M₁ : CompatibleMetric B₁)
    (hO : ∀ a b x, SpinGaugeMonoid.frameChange (B₁.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (he : M₁.frame = M.frame) : M₁.frameGeometry = M.frameGeometry := by
  have h : (fun a b => SpinGaugeMonoid.frameChange (B₁.liftedTransition a b)) = fun a b => SpinGaugeMonoid.frameChange (B.liftedTransition a b) :=
    funext fun a => funext fun b => funext fun x => hO a b x
  unfold CompatibleMetric.frameGeometry
  simp only [OrthonormalFrameMetric.mk.injEq]
  exact ⟨he, h⟩

theorem codiffSelfDualPair_eq_of_frameChange_eq {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} (hO : ∀ a b x, SpinGaugeMonoid.frameChange (B₁.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x)
    (h1 : ∀ a b x, (B₁.liftedTransition a b x).1 = (B.liftedTransition a b x).1) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) : B₁.codiffSelfDualPair κ = B.codiffSelfDualPair κ := by
  have h2 : B₁.cotangentTensor κ = B.cotangentTensor κ := by
    funext a b x; simp only [LiftedPrincipalBundle.cotangentTensor, hO]
  have h3 : B₁.selfDualCocycle κ = B.selfDualCocycle κ := by
    funext a b x; simp only [LiftedPrincipalBundle.selfDualCocycle, h1]
  simp only [LiftedPrincipalBundle.codiffSelfDualPair, h2, h3]

theorem codiffSelfDualIndex_eq_of_frameGeometry_eq {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} (M : CompatibleMetric B) (M₁ : CompatibleMetric B₁) (hg : M₁.frameGeometry = M.frameGeometry)
    (hc : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W), B₁.codiffSelfDualPair κ = B.codiffSelfDualPair κ)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) : M₁.codiffSelfDualIndex κ = M.codiffSelfDualIndex κ := by
  simp only [CompatibleMetric.codiffSelfDualIndex, hg, hc]

theorem quaternionicAdjointCocycle_eq_of_isRestriction {σ : Fin s₁ → Fin s} {B : LiftedPrincipalBundle P 𝒜} {B₁ : LiftedPrincipalBundle P₁ 𝒜} (h : IsRestriction σ B B₁) (i : Fin r) :
    B₁.selfDualAdjointCocycle i = B.selfDualAdjointCocycle i := by
  funext a b x; simp only [LiftedPrincipalBundle.selfDualAdjointCocycle, h a b x, SpinGaugeMonoid.restrict, GaugeAmbientAlgebra.restrict]
end

theorem eq_succ_of_injective_of_not_mem_range {s s₁ : ℕ} (σ : Fin s₁ → Fin s) (hinj : Function.Injective σ) (b₀ : Fin s)
    (h1 : b₀ ∉ Set.range σ) (h2 : ∀ b, b = b₀ ∨ b ∈ Set.range σ) : s = s₁ + 1 := by
  have hu : (Finset.univ : Finset (Fin s)) = insert b₀ (Finset.univ.image σ) := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    rcases h2 b with h | ⟨c, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hc⟩
  have hn : b₀ ∉ Finset.univ.image σ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c hc; exact h1 ⟨c, hc⟩
  have h := congrArg Finset.card hu
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hinj] at h
  simpa using h

section
variable {V₁ W V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem isInvertible_orthogonalSumProd {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W}
    (hl : ∀ v, ρ (ι v) = v) (ho : ∀ w, ρ (ι' w) = 0) (ho' : ∀ v, ρ' (ι v) = 0)
    (hl' : ∀ w, ρ' (ι' w) = w) (hs : ∀ v, ι (ρ v) + ι' (ρ' v) = v) : (orthogonalSumProd ρ ρ').IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (g := ι ∘L orthogonalSumFst V₁ W + ι' ∘L orthogonalSumSnd V₁ W)
    (by
      ext u
      simp [orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hl, ho, ho', hl']
      first
        | (rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]; rfl))
    (by ext v; simp [orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hs])
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W}

theorem spinorPair_iso_sum_of_isRestriction (B : LiftedPrincipalBundle P 𝒜) (B₁ : LiftedPrincipalBundle P₁ 𝒜) (BQ : LiftedPrincipalBundle Q 𝒜) {σ : Fin s₁ → Fin s} {ρ : V →L[ℝ] V₁}
    {ρ' : V →L[ℝ] W} (hres : IsRestriction σ B B₁) (hk : BQ.liftedTransition = B.liftedTransition)
    (hq1 : ∀ a v, ρ (P.quaternionMul a v) = P₁.quaternionMul a (ρ v)) (hq2 : ∀ a v, ρ' (P.quaternionMul a v) = Q.quaternionMul a (ρ' v))
    (ha1 : ∀ g v, ρ (P.groupAction g v) = P₁.groupAction (GaugeAmbientAlgebra.restrict σ g) (ρ v))
    (ha2 : ∀ g v, ρ' (P.groupAction g v) = Q.groupAction g (ρ' v)) (hinv : (orthogonalSumProd ρ ρ').IsInvertible) :
    B.spinorPair.IsIso (B₁.spinorPair.orthogonalSum BQ.spinorPair) (fun _ _ => orthogonalSumProd ρ ρ') (fun _ _ => orthogonalSumProd ρ ρ') where
  isBundleMap_source := ⟨fun _ => contDiffOn_const, fun a b x _ => by
    ext v
    simp [LiftedPrincipalBundle.spinorPair, BundlePairWithSymbol.orthogonalSum, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.positiveActionCocycle, QuaternionicRepresentation.positiveAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hres a b x, hk, SpinGaugeMonoid.restrict,
      hq1, hq2, ha1, ha2]⟩
  isBundleMap_target := ⟨fun _ => contDiffOn_const, fun a b x _ => by
    ext v
    simp [LiftedPrincipalBundle.spinorPair, BundlePairWithSymbol.orthogonalSum, TransitionCocycle.orthogonalSum, LiftedPrincipalBundle.negativeActionCocycle, QuaternionicRepresentation.negativeAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hres a b x, hk, SpinGaugeMonoid.restrict,
      hq1, hq2, ha1, ha2]⟩
  isInvertible_apply := fun _ _ _ => ⟨hinv, hinv⟩
  comp_symbol_eq_symbol_comp := fun _ _ _ i => by
    ext v
    simp [LiftedPrincipalBundle.spinorPair, BundlePairWithSymbol.orthogonalSum, orthogonalSumMap, QuaternionicRepresentation.symbol, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, hq1, hq2]
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem adjointCocycle_valid [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) : B.adjointCocycle.IsOrthogonalCocycle := by
  have h : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  exact (h (B := B) B.adjointCocycle hP).adjointCocycle_isOrthogonalCocycle

theorem index_deformationPair_eq [Fact BundlePairAxioms] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) :
    B.deformationPair.index M.frameGeometry = M.codiffSelfDualIndex B.adjointCocycle + B.spinorPair.index M.frameGeometry := by
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  exact ((Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry _ _ (B.codiffSelfDualPair B.adjointCocycle) (hCP.2.2.1 _ B.adjointCocycle (adjointCocycle_valid hP)).1
    _ _ B.spinorPair hCP.1).2.1
end

end RestrictionIndexComparison

theorem index_deformationPair_of_isSplitWithCircleFactor [Fact BundlePairAxioms] [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact IndexSignIsoInvariant] [Fact AdjointIndexFormula]
    [Fact PassiveBlockFibreAlgebra] : DeformationIndexAdditive := by
  intro X _ _ _ _ _ _ _ 𝒜 r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ P P₁ σ ι ρ Q ι' ρ' b₀ hPas B B₁ BQ M M₁ MQ
    hres hk he₁ heQ
  have hA := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W P P₁ σ ι ρ Q ι' ρ' b₀ hPas
  obtain ⟨hP, hP₁, hQ⟩ := hPas.isQuaternionicUnitary
  have hO₁ : ∀ a b x, SpinGaugeMonoid.frameChange (B₁.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := RestrictionIndexComparison.frameChange_eq_of_isRestriction hres
  have hOQ : ∀ a b x, SpinGaugeMonoid.frameChange (BQ.liftedTransition a b) x = SpinGaugeMonoid.frameChange (B.liftedTransition a b) x := fun a b x => by rw [hk]
  have h1₁ : ∀ a b x, (B₁.liftedTransition a b x).1 = (B.liftedTransition a b x).1 := fun a b x => by rw [hres a b x]; rfl
  have h1Q : ∀ a b x, (BQ.liftedTransition a b x).1 = (B.liftedTransition a b x).1 := fun a b x => by rw [hk]
  have hg₁ : M₁.frameGeometry = M.frameGeometry := RestrictionIndexComparison.frameGeometry_eq_of_frameChange_eq M M₁ hO₁ he₁
  have hgQ : MQ.frameGeometry = M.frameGeometry := RestrictionIndexComparison.frameGeometry_eq_of_frameChange_eq M MQ hOQ heQ
  have hd₁ : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W),
      M₁.codiffSelfDualIndex κ = M.codiffSelfDualIndex κ :=
    fun W _ _ κ => RestrictionIndexComparison.codiffSelfDualIndex_eq_of_frameGeometry_eq M M₁ hg₁ (fun W _ _ κ => RestrictionIndexComparison.codiffSelfDualPair_eq_of_frameChange_eq hO₁ h1₁ κ) κ
  have hdQ : ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W),
      MQ.codiffSelfDualIndex κ = M.codiffSelfDualIndex κ :=
    fun W _ _ κ => RestrictionIndexComparison.codiffSelfDualIndex_eq_of_frameGeometry_eq M MQ hgQ (fun W _ _ κ => RestrictionIndexComparison.codiffSelfDualPair_eq_of_frameChange_eq hOQ h1Q κ) κ
  have hd0₁ : M₁.trivialCodiffSelfDualIndex = M.trivialCodiffSelfDualIndex := hd₁ ℝ _
  have hd0Q : MQ.trivialCodiffSelfDualIndex = M.trivialCodiffSelfDualIndex := hdQ ℝ _
  refine ⟨?_, hd0₁, hd0Q⟩
  rw [RestrictionIndexComparison.index_deformationPair_eq hP M, RestrictionIndexComparison.index_deformationPair_eq hP₁ M₁]
  have hAd := ((Fact.out : AdjointIndexFormula) X 𝒜 r s V P B M hP).1
  have hAd₁ := ((Fact.out : AdjointIndexFormula) X 𝒜 r s₁ V₁ P₁ B₁ M₁ hP₁).1
  have hs : s = s₁ + 1 := RestrictionIndexComparison.eq_succ_of_injective_of_not_mem_range σ hPas.isSubrepresentation_base.injective_factorIndex b₀ hPas.circleIndex_isCompl_range.1 hPas.circleIndex_isCompl_range.2
  have hκ : ∀ i, M₁.codiffSelfDualIndex (B₁.selfDualAdjointCocycle i) = M.codiffSelfDualIndex (B.selfDualAdjointCocycle i) := fun i => by
    rw [RestrictionIndexComparison.quaternionicAdjointCocycle_eq_of_isRestriction hres, hd₁]
  have hinv := RestrictionIndexComparison.isInvertible_orthogonalSumProd hPas.isSubrepresentation_base.proj_incl hPas.proj_incl_complement_eq_zero hA.2.2.2.1 hPas.isSubrepresentation_complement.proj_incl hPas.incl_proj_add_incl_proj_eq
  have hiso := RestrictionIndexComparison.spinorPair_iso_sum_of_isRestriction B B₁ BQ hres hk (fun a v => (hA.2.2.2.2.2.1 a v).1)
    (fun a v => (hA.2.2.2.2.2.1 a v).2) (fun g v => (hA.2.2.2.2.1 g v).1)
    (fun g v => (hA.2.2.2.2.1 g v).2) hinv
  have hCP := (Fact.out : BundlePairAxioms) X 𝒜 r s V P B M hP
  have hCP₁ := (Fact.out : BundlePairAxioms) X 𝒜 r s₁ V₁ P₁ B₁ M₁ hP₁
  have hCPQ := (Fact.out : BundlePairAxioms) X 𝒜 r s W Q BQ MQ hQ
  have hv₁ : B₁.spinorPair.IsAnticommutingSymbol M.frameGeometry := hg₁ ▸ hCP₁.1
  have hvQ : BQ.spinorPair.IsAnticommutingSymbol M.frameGeometry := hgQ ▸ hCPQ.1
  have hsum := (Fact.out : IndexSignAdditive) X 𝒜 M.frameGeometry V₁ V₁ B₁.spinorPair hv₁ W W BQ.spinorPair hvQ
  have hI := ((Fact.out : IndexSignIsoInvariant) X 𝒜 M.frameGeometry V V B.spinorPair hCP.1 _ _ (B₁.spinorPair.orthogonalSum BQ.spinorPair) hsum.1 _ _
    hiso).1
  have e1 : B.spinorPair.index M.frameGeometry = B₁.spinorPair.index M.frameGeometry + BQ.spinorPair.index M.frameGeometry := by rw [← hI, hsum.2.1]
  rw [hg₁, hgQ, e1, hAd, hAd₁, hd0₁]
  simp only [hκ]
  have hs' : (s : ℤ) = s₁ + 1 := by exact_mod_cast hs
  rw [hs']
  ring

instance instFactDeformationIndexAdditive [Fact BundlePairAxioms]
    [Fact HasAssociatedBundleCocycles] [Fact IndexSignAdditive] [Fact IndexSignIsoInvariant] [Fact AdjointIndexFormula] [Fact PassiveBlockFibreAlgebra] :
    Fact DeformationIndexAdditive := ⟨index_deformationPair_of_isSplitWithCircleFactor⟩

end MonopoleEquations
