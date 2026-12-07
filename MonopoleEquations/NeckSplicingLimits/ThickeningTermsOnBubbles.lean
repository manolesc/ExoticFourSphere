import MonopoleEquations.NeckSplicingLimits.RescaledFiberActionBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledWordBounds

theorem tendstoSmoothLocally_zero_finset_sum [Fact TendstoSmoothLocallyClosureProperties] {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (l : Ultrafilter ι) (U : Set E) (hU : IsOpen U) {κ : Type} (S : Finset κ) (f : κ → ι → E → W)
    (hf : ∀ a ∈ S, TendstoSmoothLocally (l : Filter ι) U (f a) fun _ => 0) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => ∑ a ∈ S, f a n x) fun _ => 0 := by
  classical
  have hA := (Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W W l U
  induction S using Finset.induction_on with
  | empty => simpa using hA.2.1 (fun _ => 0) hU contDiffOn_const
  | insert a S ha ih =>
    have h := hA.2.2.2.2.1 (f a) (fun n x => ∑ b ∈ S, f b n x) (fun _ => 0) (fun _ => 0)
      (hf a (Finset.mem_insert_self a S)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using h

theorem locallyUniformContDiffBounded_clm_comp [Fact UniformContDiffBoundClosure] {ι E W W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (l : Filter ι) (U : Set E) (f : ι → E → W) (L : W →L[ℝ] W') (h : LocallyUniformContDiffBounded l U f) :
    LocallyUniformContDiffBounded l U fun n x => L (f n x) := by
  intro x hx k
  obtain ⟨ρ, hρ, hb⟩ := h x hx k
  exact ⟨ρ, hρ, ((Fact.out : UniformContDiffBoundClosure) ι E W W' W' l (fun _ => ball x ρ)).2.2.2.1 k L f hb⟩

theorem orthogonalSumFst_domainFiberAction {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (k : SpinGaugeMonoid r s) (u : DeformationDomainFiber r s V) :
    orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (P.domainFiberAction k u) = P.positiveAction k (orthogonalSumFst V _ u) := rfl

end RescaledWordBounds

open RescaledWordBounds in
theorem thickeningTermsVanishOnBubbles_holds [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact CovariantCoordinateBounds] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact BubbleTreeCombinatorics] [Fact FiberActionProperties] : ThickeningTermsVanishOnBubbles := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hT v γ hγ
  obtain ⟨Cc, Kc, R, j, -, hLF, hWv, -, hJ⟩ := hT.bubbleVertexControl v
  have hCT := (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv hT.bubbleTreeConvergence
  have hfin : (T.childAttachPoints v).Finite := (hCT.2.2.1 v).1
  have hKc : IsClosed (T.childAttachPoints v) := hfin.isClosed
  have hKo : IsOpen (T.childAttachPoints v)ᶜ := hKc.isOpen_compl
  have hscl := hT.bubbleTreeConvergence.isBlowUpSequenceAt v
  set ψ : ι → RealFourSpace → RealFourSpace := fun n => rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) with hψ
  set Wf : Fin p.numWords → ι → RealFourSpace → DeformationDomainFiber r s V := fun i n y => lam v n • P.domainFiberAction ((T.spinFrame v).1, (T.spinFrame v).2, gv v n y)
    ((𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) (T.chartIndex v) (ψ n y)) with hWf
  have hloc : ∀ i, LocallyUniformContDiffBounded (l : Filter ι) (T.childAttachPoints v)ᶜ (Wf i) := fun i =>
    locallyUniformContDiffBounded_rescaled_domainFiberAction P hSet.isAdmissible l (frameSeq 𝒟 z (T.chartIndex v)) ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) (zv v) (lam v) (T.spinFrame v)
      (gv v) (T.childAttachPoints v) (T.bubble v).potential (T.chartBasePoint v) R Cc Kc j
      (fun n => (𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) (T.chartIndex v)) Kc hKc hLF (hWv.mono fun n h => h i)
      hscl (hT.bubbleTreeConvergence.tendstoRescaledPotentialAwayFrom v) hJ
  have hc : ∀ i, Tendsto (fun n => lam v n ^ 2 * γ n i) (l : Filter ι) (𝓝 0) := by
    intro i
    have h0 : Tendsto (fun n => lam v n ^ 2) (l : Filter ι) (𝓝 0) := by simpa using hscl.tendsto_scale_zero.pow 2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hγ] with n hn
    have h1 : ‖γ n i‖ ≤ 1 := (PiLp.norm_apply_le (γ n) i).trans hn
    rw [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  have hterm : ∀ i ∈ Finset.univ, TendstoSmoothLocally (l : Filter ι) (T.childAttachPoints v)ᶜ
      (fun n y => (lam v n ^ 2 * γ n i) • orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (Wf i n y)) fun _ => 0 :=
    fun i _ => ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace V V V l (T.childAttachPoints v)ᶜ).2.2.2.2.2.2.2.2.1 _ _ hKo
      (locallyUniformContDiffBounded_clm_comp _ _ (Wf i) _ (hloc i)) (hc i)
  have hsum := tendstoSmoothLocally_zero_finset_sum l (T.childAttachPoints v)ᶜ hKo Finset.univ _ hterm
  convert hsum using 1
  funext n y
  rw [show ∀ u : DeformationDomainFiber r s V, u.fst = orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) u from fun _ => rfl]
  simp only [hWf, ThickeningChoice.wordCombination, map_sum, map_smul, orthogonalSumFst_domainFiberAction, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

instance instFactBubbleWordConvergence
    [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact CovariantCoordinateBounds] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact BubbleTreeCombinatorics] [Fact FiberActionProperties] : Fact ThickeningTermsVanishOnBubbles := ⟨thickeningTermsVanishOnBubbles_holds⟩

end MonopoleEquations
