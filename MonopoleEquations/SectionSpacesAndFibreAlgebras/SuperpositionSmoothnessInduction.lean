import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.DerivativeAlongLine
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CoordinateNormEquivalence
import MonopoleEquations.SectionSpacesAndFibreAlgebras.CompletedLevelLineDerivative

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

def IsContinuousSuperposition {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections)
    (m : ℕ) (n : ℝ → 𝒜.LocalFamily (W → W')) (f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m) : Prop :=
  (Continuous fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) ∧ ∀ t (u : κ.smoothSections) (u' : κ'.smoothSections),
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) → f t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m u'

def SuperpositionContDiffOfOrder (𝒜 : FiniteAtlas X) (N : ℕ) : Prop :=
  ∀ (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections) (n : ℝ → 𝒜.LocalFamily (W → W'))
    (m : ℕ) (f : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m), κ.IsOrthogonalCocycle → κ'.IsOrthogonalCocycle → IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → κ.IsSmoothFibreMapFamily κ' n →
    8 ≤ m → IsContinuousSuperposition σ σ' m n f → ContDiff ℝ N (fun z : ℝ × σ.CompletedLevel m => f z.1 z.2)

theorem hasDerivAt_superposition_along_line [Fact ContinuousExtensionProperties] {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {σ : InnerProductScale κ.smoothSections} {σ' : InnerProductScale κ'.smoothSections} {σH : InnerProductScale (homCocycle κ κ').smoothSections}
    {n : ℝ → 𝒜.LocalFamily (W → W')} {m : ℕ} {f f1 : ℝ → σ.CompletedLevel m → σ'.CompletedLevel m} {f2 : ℝ → σ.CompletedLevel m → σH.CompletedLevel m}
    {Q : (homCocycle κ κ').smoothSections →ₗ[ℝ] κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Bt : σH.CompletedLevel m →L[ℝ] σ.CompletedLevel m →L[ℝ] σ'.CompletedLevel m}
    (hσ' : IsEquivalentToCoordinateNorm σ') (hn : κ.IsSmoothFibreMapFamily κ' n) (K : CompactShrinking 𝒜)
    (hf : ∀ t (u : κ.smoothSections) (u' : κ'.smoothSections),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x)) → f t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m u')
    (hf1 : ∀ t (u : κ.smoothSections) (u' : κ'.smoothSections),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = timeDerivFamily n t a x (u.1 a x)) → f1 t (σ.toCompletedLevel m u) = σ'.toCompletedLevel m u')
    (hf2 : ∀ t (u : κ.smoothSections) (u' : (homCocycle κ κ').smoothSections),
      (∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = fibreDeriv n t a x (u.1 a x)) → f2 t (σ.toCompletedLevel m u) = σH.toCompletedLevel m u')
    (hQ : IsPointwiseBilinearRepresentedBy Q fun _ _ => ofColumns W W')
    (hext2 : ∀ c v, Bt (σH.toCompletedLevel m c) (σ.toCompletedLevel m v) = σ'.toCompletedLevel m (Q c v))
    (hs : ∀ t (u : κ.smoothSections), ∃ u' : κ'.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = n t a x (u.1 a x))
    (hs1 : ∀ t (u : κ.smoothSections), ∃ u' : κ'.smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = timeDerivFamily n t a x (u.1 a x))
    (hs2 : ∀ t (u : κ.smoothSections), ∃ u' : (homCocycle κ κ').smoothSections, ∀ a, ∀ x ∈ 𝒜.chartTarget a, u'.1 a x = fibreDeriv n t a x (u.1 a x))
    (t τ : ℝ) (u v : κ.smoothSections) :
    HasDerivAt (fun s : ℝ => f (t + s * τ) (σ.toCompletedLevel m u + s • σ.toCompletedLevel m v))
      (τ • f1 t (σ.toCompletedLevel m u) + Bt (f2 t (σ.toCompletedLevel m u)) (σ.toCompletedLevel m v)) 0 := by
  choose Sx hSx using hs
  obtain ⟨S1, hS1⟩ := hs1 t u
  obtain ⟨S2, hS2⟩ := hs2 t u
  have hfun : (fun s : ℝ => f (t + s * τ) (σ.toCompletedLevel m u + s • σ.toCompletedLevel m v))
      = fun s => σ'.toCompletedLevel m (Sx (t + s * τ) (u + s • v)) := by
    funext s
    rw [← map_smul, ← map_add]
    exact hf _ _ _ (hSx _ _)
  have hSl : ∀ r a, ∀ x ∈ 𝒜.chartTarget a,
      (Sx (t + r * τ) (u + r • v)).1 a x = n (t + r * τ) a x (u.1 a x + r • v.1 a x) := by
    intro r a x hx
    rw [hSx _ _ a x hx]; rfl
  have hG : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (τ • S1 + Q S2 v).1 a x =
      τ • timeDerivFamily n t a x (u.1 a x) + fderiv ℝ (n t a x) (u.1 a x) (v.1 a x) := by
    intro a x hx
    show τ • S1.1 a x + (Q S2 v).1 a x = _
    rw [hS1 a x hx, hQ S2 v a x hx, hS2 a x hx]
    simp only [fibreDeriv, ofColumns_toColumns]
  have hder := hasDerivAt_toCompletedLevel_along_line hσ' hn K m (fun s => Sx (t + s * τ) (u + s • v)) u v t τ hSl
    (τ • S1 + Q S2 v) hG
  rw [hfun, hf1 t u S1 hS1, hf2 t u S2 hS2, hext2, ← map_smul, ← map_add]
  exact hder

theorem superpositionProperty_succ [Fact SmoothCompositionContinuous] [Fact AtlasShrinkingExists] [Fact ChartJetNormBound] [Fact CoordinateScaleBilinearBounds] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist]
    (N : ℕ) (ih : SuperpositionContDiffOfOrder 𝒜 N) : SuperpositionContDiffOfOrder 𝒜 (N + 1) := by
  intro W W' _ _ _ _ _ _ κ κ' σ σ' n m f hκ hκ' hσ hσ' hn hm hf
  have hS := (Fact.out : AtlasShrinkingExists) X 𝒜
  obtain ⟨K⟩ := hS.2.1
  have hψ : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) := fun a b => (hS.2.2.2 a b).2.1
  have hcH : (homCocycle κ κ').IsOrthogonalCocycle := homCocycle_isOrthogonalCocycle hψ hκ hκ'
  obtain ⟨σH, hσH⟩ := exists_isEquivalentToCoordinateNorm hcH
  have hNC := (Fact.out : SmoothCompositionContinuous) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' n hn
  have hNt := (Fact.out : SmoothCompositionContinuous) X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' (timeDerivFamily n) (isSmoothFibreMapFamily_timeDeriv hn)
  have hNv := (Fact.out : SmoothCompositionContinuous) X 𝒜 W κ hκ (HomColumns W W') (homCocycle κ κ') hcH σ σH hσ hσH (fibreDeriv n)
    (isSmoothFibreMapFamily_fibreDeriv hκ hn)
  obtain ⟨f1, hf1c, hf1⟩ := hNt.2 m hm
  obtain ⟨f2, hf2c, hf2⟩ := hNv.2 m hm
  have hg1 := ih W W' κ κ' σ σ' (timeDerivFamily n) m f1 hκ hκ' hσ hσ' (isSmoothFibreMapFamily_timeDeriv hn) hm ⟨hf1c, hf1⟩
  have hg2 := ih W (HomColumns W W') κ (homCocycle κ κ') σ σH (fibreDeriv n) m f2 hκ hcH hσ hσH (isSmoothFibreMapFamily_fibreDeriv hκ hn) hm ⟨hf2c, hf2⟩
  obtain ⟨Q, hQ⟩ := ((Fact.out : LocalOperatorsExist) X 𝒜 (HomColumns W W') (homCocycle κ κ') hcH W κ hκ).2.2.2.2 W' κ' hκ'
    (ofColumns W W') (fun a b x hx c w => ofColumns_homCocycle_apply hκ hx c w)
  have hQ0 : IsPointwiseBilinear Q := ⟨fun _ _ => ofColumns W W', fun _ => contDiffOn_const, hQ⟩
  have hB2 := ((Fact.out : CoordinateScaleBilinearBounds) X 𝒜 (HomColumns W W') (homCocycle κ κ') hcH W κ hκ W' κ' hκ' σH σ σ' hσH hσ hσ'
    Q hQ0 m m (by omega) le_rfl).1
  have hE := (Fact.out : ContinuousExtensionProperties) _ σH _ σ m m
  have hext2 : ∀ c v, σH.bilinearExtension σ σ' m m m Q (σH.toCompletedLevel m c) (σ.toCompletedLevel m v) = σ'.toCompletedLevel m (Q c v) :=
    (hE.2.2.2.2.2.2.2.2.2.2.2 _ σ' m).2.1 Q hB2
  clear hE
  obtain ⟨Bt, hBt⟩ : ∃ Bt, Bt = σH.bilinearExtension σ σ' m m m Q := ⟨_, rfl⟩
  rw [← hBt] at hext2
  obtain ⟨D, hD⟩ : ∃ D : ℝ × σ.CompletedLevel m → (ℝ × σ.CompletedLevel m) →L[ℝ] σ'.CompletedLevel m, D = fun z =>
      (ContinuousLinearMap.fst ℝ ℝ (σ.CompletedLevel m)).smulRight (f1 z.1 z.2) +
        (Bt (f2 z.1 z.2)).comp (ContinuousLinearMap.snd ℝ ℝ (σ.CompletedLevel m)) := ⟨_, rfl⟩
  have hDc : ContDiff ℝ N D := by
    rw [hD]
    exact (contDiff_const.smulRight hg1).add ((Bt.contDiff.comp hg2).clm_comp contDiff_const)
  have hdense : DenseRange (σ.toCompletedLevel m) := ((Fact.out : ContinuousExtensionProperties) _ σ _ σ m m).2.2.1
  obtain ⟨A, hAd⟩ : ∃ A : Submodule ℝ (ℝ × σ.CompletedLevel m), A = Submodule.prod ⊤ (LinearMap.range (σ.toCompletedLevel m)) :=
    ⟨_, rfl⟩
  have hA : Dense (A : Set (ℝ × σ.CompletedLevel m)) := by
    have : (A : Set (ℝ × σ.CompletedLevel m)) = univ ×ˢ range (σ.toCompletedLevel m) := by
      ext z; simp [hAd, Submodule.mem_prod]
    rw [this]
    exact dense_univ.prod hdense
  have hline : ∀ z ∈ A, ∀ w ∈ A, HasDerivAt (fun s : ℝ => f (z + s • w).1 (z + s • w).2) (D z w) 0 := by
    rw [hAd]
    rintro ⟨t, y⟩ ⟨-, u, rfl⟩ ⟨τ, y'⟩ ⟨-, v, rfl⟩
    have h := hasDerivAt_superposition_along_line hσ' hn K hf.2 hf1 hf2 hQ hext2 hNC.1 hNt.1 hNv.1 t τ u v
    rw [hD]
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] using h
  rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
  exact ⟨D, hDc, hasFDerivAt_of_hasDerivAt_line (fun z : ℝ × σ.CompletedLevel m => f z.1 z.2) D hf.1 hDc.continuous A hA hline⟩

end SuperpositionOperatorSmoothness
end MonopoleEquations
