import MonopoleEquations.NeckSplicingLimits.RootSplicingAdjointEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RootSplicingLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {M : ℝ → CompatibleMetric B} {ι : Type} {l : Ultrafilter ι} {tn : ι → ℝ}
  {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem tendstoSectionsModGauge_congr {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : GaugeAmbientAlgebra r s → W → W} {u v : ι → 𝒜.LocalFamily W}
    {u' v' : 𝒜.LocalFamily W} (h : TendstoSectionsModGauge l S g ρ u u') (hu : u = v) (hu' : u' = v') :
    TendstoSectionsModGauge l S g ρ v v' := hu ▸ hu' ▸ h

def projSpinorComponent : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))) 0
def projFormComponent : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd 0 (orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))
theorem domainFiberAction_projSpinorComponent (k : SpinGaugeMonoid r s) (w : DeformationDomainFiber r s V) : P.domainFiberTangentAction k (projSpinorComponent w) = projSpinorComponent (P.domainFiberTangentAction k w) := by
  simp [projSpinorComponent, QuaternionicRepresentation.domainFiberTangentAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]
theorem domainFiberAction_projFormComponent (k : SpinGaugeMonoid r s) (w : DeformationDomainFiber r s V) : P.domainFiberTangentAction k (projFormComponent w) = projFormComponent (P.domainFiberTangentAction k w) := by
  simp [projFormComponent, QuaternionicRepresentation.domainFiberTangentAction, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]
theorem projSpinorComponent_add_projFormComponent (w w' : DeformationDomainFiber r s V) : projSpinorComponent w + projFormComponent w' = orthogonalSumMk w.fst w'.snd := by
  simp only [projSpinorComponent, projFormComponent, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd, orthogonalSumMk]
  rw [← WithLp.toLp_add]; simp

theorem tendsto_l2Inner_fst [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hconv : TendstoModGaugeOffFinite (l : Filter ι) M (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g)
    (hcfg : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ (M (tn n)).IsSmoothConfiguration (cn n))
    (u v : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (u' v' : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (O O₂ : Set X)
    (hu : ∀ᶠ n in (l : Filter ι), u n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn O (u n))
    (hv : ∀ᶠ n in (l : Filter ι), v n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn O₂ (v n))
    (hO : IsOpen O) (hO₂ : IsOpen O₂) (hSO : ↑S ⊆ O) (hSO₂ : ↑S ⊆ O₂)
    (hu' : B'.1.negativeFieldCocycle.IsSmoothSection u') (hv' : B'.1.negativeFieldCocycle.IsSmoothSection v')
    (hcu : TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) u u') (hcv : TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) v v') :
    Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).fst) (fun a x => (v n a x).fst)) l
      (𝓝 ((M t').l2Inner (fun a x => (u' a x).fst) (fun a x => (v' a x).fst))) := by
  obtain ⟨⟨-, -, -, -, oM, -⟩, ⟨-, -, -, -, kM, -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  obtain ⟨-, ⟨-, -, -, -, kM', -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  obtain ⟨-, -, -, -, -, hnegDom, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (M 0) hP
  obtain ⟨-, -, -, -, -, hnegDom₁, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  have hSP := (Fact.out : ConvergentSectionsCalculus) r s V X P 𝒜 B M hP hM ι l (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g
    hconv hcfg V P.negativeAction oM
  have hsm : ∀ (w : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (O : Set X), (∀ᶠ n in (l : Filter ι), w n ∈ B.negativeFieldCocycle.smoothSections ∧
      𝒜.VanishesOn O (w n)) → ∀ᶠ n in (l : Filter ι),
      (B.associatedCocycle P.negativeAction).IsSmoothSection (fun a x => (w n a x).fst) ∧ 𝒜.VanishesOn O (fun a x => (w n a x).fst) :=
    fun w O hw => hw.mono fun n h => ⟨kM ▸ ((hnegDom _).1 h.1.1).1, fun a x hx => by
      simp [h.2 a x hx]⟩
  have hsm' : ∀ w, B'.1.negativeFieldCocycle.IsSmoothSection w → (B'.1.associatedCocycle P.negativeAction).IsSmoothSection (fun a x => (w a x).fst) :=
    fun w h => kM' ▸ ((hnegDom₁ _).1 h).1
  have hc : ∀ (w : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) w', TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) w w' →
      TendstoSectionsModGauge l S g (gaugeAction P.negativeAction) (fun n a x => (w n a x).fst) (fun a x => (w' a x).fst) :=
    fun w w' h => tendstoSectionsModGauge_clm_comp (ρ := P.targetFiberTangentAction) (ρ' := P.negativeAction) (orthogonalSumFst _ _) (fun _ _ => rfl) h
  have hu1 := (hsm u O hu).mono fun n h => h.1
  have hv1 := (hsm v O₂ hv).mono fun n h => h.1
  have H1 := hSP (fun n a x => (u n a x).fst) _ hu1 (hsm' u' hu') (hc u u' hcu)
  have H2 := hSP (fun n a x => (v n a x).fst) _ hv1 (hsm' v' hv') (hc v v' hcv)
  obtain ⟨C1, hC1⟩ := (H1.2.1 O hO hSO ((hsm u O hu).mono fun n h => h.2)).2
  obtain ⟨C2, hC2⟩ := (H2.2.1 O₂ hO₂ hSO₂ ((hsm v O₂ hv).mono fun n h => h.2)).2
  refine ((H1.2.2.2 _ _ hv1 (hsm' v' hv') (hc v v' hcv)).2.2 (max C1 C2) ?_).1
  filter_upwards [hC1, hC2] with n h1 h2
  exact ⟨fun a x hx => (h1 a x hx).trans (le_max_left _ _),
    fun a x hx => (h2 a x hx).trans (le_max_right _ _)⟩

theorem tendsto_l2Inner_snd [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hconv : TendstoModGaugeOffFinite (l : Filter ι) M (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g)
    (hcfg : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ (M (tn n)).IsSmoothConfiguration (cn n))
    (u v : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (u' v' : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (O O₂ : Set X)
    (hu : ∀ᶠ n in (l : Filter ι), u n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn O (u n))
    (hv : ∀ᶠ n in (l : Filter ι), v n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn O₂ (v n))
    (hO : IsOpen O) (hO₂ : IsOpen O₂) (hSO : ↑S ⊆ O) (hSO₂ : ↑S ⊆ O₂)
    (hu' : B'.1.negativeFieldCocycle.IsSmoothSection u') (hv' : B'.1.negativeFieldCocycle.IsSmoothSection v')
    (hcu : TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) u u') (hcv : TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) v v') :
    Tendsto (fun n => (M (tn n)).l2Inner (fun a x => (u n a x).snd) (fun a x => (v n a x).snd)) l
      (𝓝 ((M t').l2Inner (fun a x => (u' a x).snd) (fun a x => (v' a x).snd))) := by
  obtain ⟨⟨-, -, oM, -⟩, ⟨-, -, kM, -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  obtain ⟨-, ⟨-, -, kM', -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  obtain ⟨-, -, -, -, -, hnegDom, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (M 0) hP
  obtain ⟨-, -, -, -, -, hnegDom₁, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  have hSP := (Fact.out : ConvergentSectionsCalculus) r s V X P 𝒜 B M hP hM ι l (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g
    hconv hcfg (CotangentTensor (InfinitesimalGaugeAlgebra r s)) cotangentTensorAction oM
  have hsm : ∀ (w : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (O : Set X), (∀ᶠ n in (l : Filter ι), w n ∈ B.negativeFieldCocycle.smoothSections ∧
      𝒜.VanishesOn O (w n)) → ∀ᶠ n in (l : Filter ι),
      (B.associatedCocycle cotangentTensorAction).IsSmoothSection (fun a x => (w n a x).snd) ∧ 𝒜.VanishesOn O (fun a x => (w n a x).snd) :=
    fun w O hw => hw.mono fun n h => ⟨kM ▸ ((hnegDom _).1 h.1.1).2, fun a x hx => by
      simp [h.2 a x hx]⟩
  have hsm' : ∀ w, B'.1.negativeFieldCocycle.IsSmoothSection w → (B'.1.associatedCocycle cotangentTensorAction).IsSmoothSection (fun a x => (w a x).snd) :=
    fun w h => kM' ▸ ((hnegDom₁ _).1 h).2
  have hc : ∀ (w : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) w', TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) w w' →
      TendstoSectionsModGauge l S g (gaugeAction cotangentTensorAction) (fun n a x => (w n a x).snd) (fun a x => (w' a x).snd) :=
    fun w w' h => tendstoSectionsModGauge_clm_comp (ρ := P.targetFiberTangentAction) (ρ' := cotangentTensorAction) (orthogonalSumSnd _ _) (fun _ _ => rfl) h
  have hu1 := (hsm u O hu).mono fun n h => h.1
  have hv1 := (hsm v O₂ hv).mono fun n h => h.1
  have H1 := hSP (fun n a x => (u n a x).snd) _ hu1 (hsm' u' hu') (hc u u' hcu)
  have H2 := hSP (fun n a x => (v n a x).snd) _ hv1 (hsm' v' hv') (hc v v' hcv)
  obtain ⟨C1, hC1⟩ := (H1.2.1 O hO hSO ((hsm u O hu).mono fun n h => h.2)).2
  obtain ⟨C2, hC2⟩ := (H2.2.1 O₂ hO₂ hSO₂ ((hsm v O₂ hv).mono fun n h => h.2)).2
  refine ((H1.2.2.2 _ _ hv1 (hsm' v' hv') (hc v v' hcv)).2.2 (max C1 C2) ?_).1
  filter_upwards [hC1, hC2] with n h1 h2
  exact ⟨fun a x hx => (h1 a x hx).trans (le_max_left _ _),
    fun a x hx => (h2 a x hx).trans (le_max_right _ _)⟩

theorem metric_localDeformationAdjoint (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationTargetFiber r s V)) :
    (B'.metric M t).localDeformationAdjoint A u = (M t).localDeformationAdjoint A u := ofSameSpinTransitions_localDeformationAdjoint _ _ A u

theorem metric_l2NormSq (B' : B.EquivalentOffFinite) (M : ℝ → CompatibleMetric B) (t : ℝ) {W : Type} [NormedAddCommGroup W]
    (u : 𝒜.LocalFamily W) : (B'.metric M t).l2NormSq u = (M t).l2NormSq u := ofSameSpinTransitions_l2NormSq _ _ u

theorem norm_wordCombination_le (M₀ : CompatibleMetric B) (c : Configuration 𝒜 r s V) (p : ThickeningChoice 𝒜 r s V) (κ : ℝ)
    (h : ∀ i, 𝒜.IsNormBoundedBy (M₀.wordValue p.shift c (p.word i)) κ) (γ : StandardInnerSpace p.numWords) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) :
    ‖p.wordCombination M₀ c γ a x‖ ≤ ∑ i, ‖γ i‖ * κ := by
  unfold ThickeningChoice.wordCombination
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h i a x hx) (norm_nonneg _)

theorem isSmoothSection_and_tendsto_norm_thickenedMap [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus] [Fact OperatorsTendstoModGauge] [Fact WordValuesAreSections]
    [Fact SourcesAreSmoothSections] [Fact AtlasPropertiesHold] [Fact DeformationOperatorLocalCalculus] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hconv : TendstoModGaugeOffFinite (l : Filter ι) M (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g)
    (hcfg : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ (M (tn n)).IsSmoothConfiguration (cn n))
    (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (κ : ℝ)
    (hsol : ∀ᶠ n in (l : Filter ι), (cn n).matterField ∈ B.positiveActionCocycle.smoothSections ∧
      ∀ i, ∀ w ∈ (p.word i).subwords, 𝒜.IsNormBoundedBy ((M (tn n)).wordValue p.shift (cn n) w) κ)
    (hc'0 : (B'.metric M t').IsSmoothConfigurationSection c')
    (hval : ∀ i, ∀ w ∈ (p.word i).subwords, TendstoSectionsModGauge l S g P.positiveGaugeAction (fun n => (M (tn n)).wordValue p.shift (cn n) w)
      ((B'.metric M t').wordValue p.shift c' w))
    (u : ι → 𝒜.LocalFamily (DeformationTargetFiber r s V)) (u' : 𝒜.LocalFamily (DeformationTargetFiber r s V)) (O : Set X) (hO : IsOpen O) (hSO : ↑S ⊆ O)
    (hu : ∀ᶠ n in (l : Filter ι), u n ∈ B.negativeFieldCocycle.smoothSections ∧ 𝒜.VanishesOn O (u n)) (hu' : B'.1.negativeFieldCocycle.IsSmoothSection u')
    (hcu : TendstoSectionsModGauge l S g (gaugeAction P.targetFiberTangentAction) u u') (γ : StandardInnerSpace p.numWords × StandardInnerSpace p.numWords) :
    (∀ᶠ n in (l : Filter ι), B.positiveFieldCocycle.IsSmoothSection (p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ))) ∧
    B'.1.positiveFieldCocycle.IsSmoothSection (p.thickenedAdjointOperator (B'.metric M t') c' (u', γ)) ∧
    Tendsto (fun n => (M (tn n)).l2NormSq (p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ))) l
      (𝓝 ((B'.metric M t').l2NormSq (p.thickenedAdjointOperator (B'.metric M t') c' (u', γ)))) := by
  have hat : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hU : ∀ a, IsOpen (𝒜.chartTargetOver (↑S)ᶜ a) := fun a =>
    hat.isOpen_chartImage _ S.finite_toSet.isClosed.isOpen_compl a
  obtain ⟨⟨-, -, -, -, -, oWp, -⟩, ⟨-, -, -, -, -, kWp, -⟩, ⟨gWp, -⟩, -⟩ :=
    (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  obtain ⟨-, ⟨-, -, -, -, -, kWp', -⟩, -, -⟩ := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  obtain ⟨hWpV, -, -, -, hWpI, -⟩ := (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (M 0) hP
  obtain ⟨hWpV', -, -, -, hWpI', -, -, -, hpot'⟩ :=
    (Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric M t') hP
  have hOp := (Fact.out : OperatorsTendstoModGauge) r s V X P 𝒜 B M hP hM ι l (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g
    hconv hcfg
  have hSP := (Fact.out : ConvergentSectionsCalculus) r s V X P 𝒜 B M hP hM ι l (fun _ => ⟨B, hB⟩) tn cn B' t' c' S g
    hconv hcfg (DeformationDomainFiber r s V) P.domainFiberTangentAction oWp
  have hmem : ∀ w : OperatorWord 𝒜 r s V, w ∈ w.subwords := ((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M 0) hP).2.2.1
  have hDmc : TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) (fun n => (M (tn n)).localDeformationAdjoint (cn n).potential (u n))
      ((M t').localDeformationAdjoint c'.potential u') := hOp.2.2.1 u u' (hu.mono fun n h => h.1.1.1) hcu
  have hvalc : ∀ i, TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) (fun n => (M (tn n)).wordValue p.shift (cn n) (p.word i))
      ((B'.metric M t').wordValue p.shift c' (p.word i)) := fun i => by rw [gWp]; exact hval i _ (hmem _)
  have hUc : ∀ γ' : StandardInnerSpace p.numWords, TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) (fun n => p.wordCombination (M (tn n)) (cn n) γ')
      (p.wordCombination (B'.metric M t') c' γ') := fun γ' =>
    tendstoSectionsModGauge_sum hU Finset.univ (fun i n => γ' i • (M (tn n)).wordValue p.shift (cn n) (p.word i))
      (fun i => γ' i • (B'.metric M t').wordValue p.shift c' (p.word i)) fun i _ => tendstoSectionsModGauge_smul (γ' i) (hvalc i)
  have hUp : TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction)
      (fun n a x => orthogonalSumMk (p.wordCombination (M (tn n)) (cn n) γ.1 a x).fst (p.wordCombination (M (tn n)) (cn n) γ.2 a x).snd)
      (fun a x => orthogonalSumMk (p.wordCombination (B'.metric M t') c' γ.1 a x).fst (p.wordCombination (B'.metric M t') c' γ.2 a x).snd) :=
    tendstoSectionsModGauge_congr (tendstoSectionsModGauge_add (tendstoSectionsModGauge_clm_comp projSpinorComponent (fun h w => domainFiberAction_projSpinorComponent _ w) (hUc γ.1))
      (tendstoSectionsModGauge_clm_comp projFormComponent (fun h w => domainFiberAction_projFormComponent _ w) (hUc γ.2)))
      (by funext n a x; exact projSpinorComponent_add_projFormComponent _ _) (by funext a x; exact projSpinorComponent_add_projFormComponent _ _)
  have hR : TendstoSectionsModGauge l S g (gaugeAction P.domainFiberTangentAction) (fun n => p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ))
      (p.thickenedAdjointOperator (B'.metric M t') c' (u', γ)) :=
    tendstoSectionsModGauge_congr (tendstoSectionsModGauge_sub hDmc hUp) rfl (by rw [← metric_localDeformationAdjoint B' M t']; rfl)
  have hposSmooth : ∀ (M₀ : CompatibleMetric B) (c : Configuration 𝒜 r s V), M₀.IsSmoothConfigurationSection c →
      B.positiveFieldCocycle.IsSmoothSection (fun a x => orthogonalSumMk (p.wordCombination M₀ c γ.1 a x).fst (p.wordCombination M₀ c γ.2 a x).snd) := by
    intro M₀ c hc
    have hV := (Fact.out : WordValuesAreSections) r s V X P 𝒜 B M₀ hP p.shift c hp.1 hc
    have h1 := (hWpI _).1 (hV.2 p rfl hp γ.1).1
    have h2 := (hWpI _).1 (hV.2 p rfl hp γ.2).1
    exact (hWpI _).2 ⟨h1.1, h2.2.1, h2.2.2⟩
  have hposSmooth₁ : B'.1.positiveFieldCocycle.IsSmoothSection
      (fun a x => orthogonalSumMk (p.wordCombination (B'.metric M t') c' γ.1 a x).fst (p.wordCombination (B'.metric M t') c' γ.2 a x).snd) := by
    have hV := (Fact.out : WordValuesAreSections) r s V X P 𝒜 B'.1 (B'.metric M t') hP p.shift c' hp.1 hc'0
    have hp' : p.IsAdmissible B'.1 := ⟨hp.1, fun i => (((Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (M 0) hP).2.1 _
      (hp.2.1 i)).1 _ B'.2.1, hp.2.2⟩
    have h1 := (hWpI' _).1 (hV.2 p rfl hp' γ.1).1
    have h2 := (hWpI' _).1 (hV.2 p rfl hp' γ.2).1
    exact (hWpI' _).2 ⟨h1.1, h2.2.1, h2.2.2⟩
  have hadjSmooth : ∀ n, (M (tn n)).IsSmoothConfiguration (cn n) → B.negativeFieldCocycle.IsSmoothSection (u n) →
      B.positiveFieldCocycle.IsSmoothSection ((M (tn n)).localDeformationAdjoint (cn n).potential (u n)) := fun n hc h =>
    (((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B (M (tn n)) hP).2.2.2.2.2.2.2.2 _ hc.isConnection).2.2.2.1 _ h
  have hadjSmooth₁ : B'.1.positiveFieldCocycle.IsSmoothSection ((B'.metric M t').localDeformationAdjoint c'.potential u') := (hpot' _ hc'0.1.isConnection).2.2.2.1 _ hu'
  have hcocB := fun n => (@Fact.out HasSmoothSectionCalculus _) (M (tn n)).frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle
  have hcocB' := (@Fact.out HasSmoothSectionCalculus _) (B'.metric M t').frameGeometry B'.1.positiveFieldCocycle B'.1.positiveFieldCocycle
  have hRsm : ∀ᶠ n in (l : Filter ι), B.positiveFieldCocycle.IsSmoothSection (p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ)) := by
    filter_upwards [hcfg, hsol, hu] with n hc hs hun
    exact (hcocB n).isSmoothSection_sub (hadjSmooth n hc.2 hun.1.1) (hposSmooth _ _ ⟨hc.2, hs.1⟩)
  have hRsm' : B'.1.positiveFieldCocycle.IsSmoothSection (p.thickenedAdjointOperator (B'.metric M t') c' (u', γ)) := hcocB'.isSmoothSection_sub hadjSmooth₁ hposSmooth₁
  refine ⟨hRsm, hRsm', ?_⟩
  have hsmDm : ∀ᶠ n in (l : Filter ι), ((fun _ => (⟨B, hB⟩ : B.EquivalentOffFinite)) n).1.associatedCocycle P.domainFiberTangentAction |>.IsSmoothSection
      ((M (tn n)).localDeformationAdjoint (cn n).potential (u n)) := by
    filter_upwards [hcfg, hu] with n hc hun
    rw [kWp]; exact hadjSmooth n hc.2 hun.1.1
  have hsmDm' : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection ((M t').localDeformationAdjoint c'.potential u') := by
    rw [kWp', ← metric_localDeformationAdjoint B' M t']; exact hadjSmooth₁
  have HD := hSP _ _ hsmDm hsmDm' hDmc
  have hvanD : ∀ᶠ n in (l : Filter ι), 𝒜.VanishesOn O ((M (tn n)).localDeformationAdjoint (cn n).potential (u n)) := by
    filter_upwards [hu] with n hun
    intro a x hx
    have hnb : u n a =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      ((hat.isOpen_chartImage O hO a).mem_nhds hx) fun y hy => hun.2 a y hy
    exact adjointChiralCodiffOperator_eq_zero_of_eventuallyEq hP _ _ _ x hnb
  obtain ⟨C1, hC1⟩ := (HD.2.1 O hO hSO hvanD).2
  obtain ⟨Kγ, hKγ⟩ : ∃ K : ℝ, K = ∑ i, ‖γ.1 i‖ * κ + ∑ i, ‖γ.2 i‖ * κ := ⟨_, rfl⟩
  have hbd : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ)) (max (C1 + Kγ) 0) ∧
      𝒜.IsNormBoundedBy (fun _ _ => (0 : DeformationDomainFiber r s V)) (max (C1 + Kγ) 0) := by
    filter_upwards [hC1, hsol] with n h1 hs
    refine ⟨fun a x hx => ?_, fun a x _ => by simp⟩
    have hv : ∀ i, 𝒜.IsNormBoundedBy ((M (tn n)).wordValue p.shift (cn n) (p.word i)) κ := fun i => hs.2 i _ (hmem _)
    have e1 := norm_wordCombination_le (M (tn n)) (cn n) p κ hv γ.1 a x hx
    have e2 := norm_wordCombination_le (M (tn n)) (cn n) p κ hv γ.2 a x hx
    have e6 := h1 a x hx
    have e7 := norm_thickenedAdjointOperator_le (M (tn n)) (cn n) p (u n) γ a x
    refine le_trans ?_ (le_max_left _ _)
    linarith
  have hz : ∀ᶠ n in (l : Filter ι), ((fun _ => (⟨B, hB⟩ : B.EquivalentOffFinite)) n).1.associatedCocycle P.domainFiberTangentAction |>.IsSmoothSection
      (fun _ _ => (0 : DeformationDomainFiber r s V)) := Filter.Eventually.of_forall fun n => (hcocB n).isSmoothSection_zero
  have hz' : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection (fun _ _ => (0 : DeformationDomainFiber r s V)) := hcocB'.isSmoothSection_zero
  have hRsmT : ∀ᶠ n in (l : Filter ι), ((fun _ => (⟨B, hB⟩ : B.EquivalentOffFinite)) n).1.associatedCocycle P.domainFiberTangentAction |>.IsSmoothSection
      (p.thickenedAdjointOperator (M (tn n)) (cn n) (u n, γ)) := hRsm.mono fun n h => by rw [kWp]; exact h
  have hRsmT' : (B'.1.associatedCocycle P.domainFiberTangentAction).IsSmoothSection (p.thickenedAdjointOperator (B'.metric M t') c' (u', γ)) := by rw [kWp']; exact hRsm'
  have HR := ((hSP _ _ hRsmT hRsmT' hR).2.2.2 _ _ hz hz' (tendstoSectionsModGauge_zero hU)).2.2 _ hbd
  have hz0 : (fun _ _ => (0 : DeformationDomainFiber r s V) : 𝒜.LocalFamily (DeformationDomainFiber r s V)) = 0 := rfl
  simp only [hz0, sub_zero] at HR
  rw [metric_l2NormSq]
  exact HR.2

end RootSplicingLimit
end MonopoleEquations
