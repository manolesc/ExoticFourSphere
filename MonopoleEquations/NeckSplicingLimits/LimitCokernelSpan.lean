import MonopoleEquations.NeckSplicingLimits.ThickenedBubbleInnerProduct
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedCokernelSpace
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def limitCokernelSubmodule (p : ThickeningChoice 𝒜 r s V) {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) {n : ℕ} (vx : Fin n → TwoChartConnection r s) :
    Submodule ℝ (ThickenedBubbleSpace 𝒜 V p.numWords n) :=
  (spanningSubmodule p M c).prod (Submodule.pi Set.univ fun v => chiralAdjointL2KernelSubmodule (vx v) P)

theorem mem_limitCokernelSubmodule_iff {p : ThickeningChoice 𝒜 r s V} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} {n : ℕ}
    {vx : Fin n → TwoChartConnection r s} {x : ThickenedBubbleSpace 𝒜 V p.numWords n} :
    x ∈ limitCokernelSubmodule (P := P) p M c vx ↔ x.1 ∈ p.chiralAdjointSolutionSet M c ∧ ∀ v, x.2 v ∈ (vx v).chiralAdjointL2Kernel P := by
  simp only [limitCokernelSubmodule, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ, true_implies]
  rfl

theorem isAdmissible_of_mem_limitCokernelSubmodule {p : ThickeningChoice 𝒜 r s V} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B} {c : Configuration 𝒜 r s V} {n : ℕ}
    {vx : Fin n → TwoChartConnection r s} {x : ThickenedBubbleSpace 𝒜 V p.numWords n} (h : x ∈ limitCokernelSubmodule (P := P) p M c vx) : IsAdmissible B x :=
  ⟨(mem_limitCokernelSubmodule_iff.1 h).1.1, fun v => continuous_and_memLp_of_mem_chiralAdjointL2Kernel ((mem_limitCokernelSubmodule_iff.1 h).2 v)⟩

theorem false_of_orthonormal_of_mem_limitCokernelSubmodule [Fact LimitKernelApproximatedByKernel] [Fact SymmetricFormOrthonormalFamilies] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles]
    {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) (𝒟 : DeformationPath B) [ConnectedSpace X] (hSet : StandingHypotheses 𝒟)
    (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ)
    (hHT : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
    (hχ : ∀ᶠ n in (l : Filter ι), p.IsOrthonormalSolutionBasis (𝒟.metric (z n).time) (z n).configuration (χ n))
    (w : Fin (k + 1) → ThickenedBubbleSpace 𝒜 V p.numWords T.numVertices) (hw : ∀ j, w j ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble)
    (hon : ∀ i j, totalInner (T.bundle.metric 𝒟.metric T.configuration.time) (w i) (w j) = if i = j then 1 else 0) : False := by
  classical
  have hP := hSet.isAdmissible
  let ϖ' : Fin (k + 1) → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords := fun j =>
    (fun a x => orthogonalSumMk ((w j).1.1 a x) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)), (w j).1.2.1, 0)
  let ψ' : Fin (k + 1) → Fin T.numVertices → RealFourSpace → DeformationTargetFiber r s V := fun j v y => orthogonalSumMk ((w j).2 v y) (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s))
  have hϖ' : ∀ j, ϖ' j ∈ p.thickenedAdjointKernel (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration := fun j =>
    spinorLift_mem_thickenedAdjointKernel hP p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration (mem_limitCokernelSubmodule_iff.1 (hw j)).1
  have hψ' : ∀ j v, ψ' j v ∈ (T.bubble v).l2AdjointKernel P := fun j v => spinor_mem_l2AdjointKernel _ P ((mem_limitCokernelSubmodule_iff.1 (hw j)).2 v)
  set η : ℝ := 1 / (2 * ((k : ℝ) + 2)) with hηdef
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hη : 0 < η := by positivity
  have hK := (Fact.out : LimitKernelApproximatedByKernel) r s V X P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT
    (Fin (k + 1)) ϖ' ψ' hϖ' hψ' η hη
  obtain ⟨n, ⟨ϖ, hϖ, hgram⟩, hfr⟩ := (hK.and hχ).exists
  let u : Fin (k + 1) → ThickenedTargetSpace 𝒜 V p.numWords := fun j => ((fun a x => ((ϖ j).1 a x).fst), (ϖ j).2.1, (w j).1.2.2)
  have hu : ∀ j, u j ∈ p.chiralAdjointSolutionSet (𝒟.metric (z n).time) (z n).configuration := fun j => spinorProj_mem_chiralAdjointSolutionSet hP p _ _ (hϖ j) _
  have hG : ∀ i j, |ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (u i) (u j) - if i = j then 1 else 0| ≤ η := by
    intro i j
    have e1 : ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (u i) (u j) =
        (𝒟.metric (z n).time).spinorBlockInner (ϖ i) (ϖ j) + ⟪(w i).1.2.2, (w j).1.2.2⟫ := rfl
    have e2 : totalInner (T.bundle.metric 𝒟.metric T.configuration.time) (w i) (w j) = (T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j) +
        (∑ v, ∫ y, ⟪(ψ' i v y).fst, (ψ' j v y).fst⟫) + ⟪(w i).1.2.2, (w j).1.2.2⟫ := by
      simp only [totalInner, ThickeningChoice.spinorParameterInner, CompatibleMetric.spinorBlockInner, CompatibleMetric.l2Inner, ϖ', ψ', orthogonalSumMk_fst]; ring
    rw [← hon i j, e1, e2]
    have := (hgram i j).1
    calc _ = |(𝒟.metric (z n).time).spinorBlockInner (ϖ i) (ϖ j) - ((T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j) +
          ∑ v, ∫ y, ⟪(ψ' i v y).fst, (ψ' j v y).fst⟫)| := by ring_nf
      _ ≤ η := this
  have hbil : ∀ x ∈ spanningSubmodule p (𝒟.metric (z n).time) (z n).configuration, ∀ y ∈ spanningSubmodule p (𝒟.metric (z n).time) (z n).configuration,
      ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) x y = ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) y x ∧ ∀ w ∈ spanningSubmodule p (𝒟.metric (z n).time) (z n).configuration,
        ∀ c : ℝ, ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (x + c • y) w =
          ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) x w + c * ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) y w :=
    fun x hx y hy => ⟨spinorParameterInner_comm _ x y, fun w hw c => spinorParameterInner_add_smul_left hP _ hx.1 hy.1 hw.1 c⟩
  have hsmall : η * (Fintype.card (Fin (k + 1)) : ℝ) < 1 := by
    rw [Fintype.card_fin, hηdef]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hli : LinearIndependent ℝ u :=
    ((Fact.out : SymmetricFormOrthonormalFamilies) (ThickenedTargetSpace 𝒜 V p.numWords) (spanningSubmodule p (𝒟.metric (z n).time) (z n).configuration) (ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time)) hbil).1
      (Fin (k + 1)) u η hu hG hsmall
  have hsp : range u ≤ Submodule.span ℝ (range (χ n)) := by
    rintro _ ⟨j, rfl⟩
    exact hfr.2.2 (u j) (hu j)
  have h1 := linearIndependent_le_span_aux' u hli (range (χ n)) hsp
  have h2 := Fintype.card_range_le (χ n)
  simp only [Fintype.card_fin] at h1 h2
  omega

end ThickenedCokernelSpace

open ThickenedCokernelSpace in
theorem limitCokernel_spanned_by_limits [Fact LimitKernelApproximatedByKernel] [Fact SymmetricFormOrthonormalFamilies] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : LimitCokernelSpannedByFrame := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT χ hχ hmem hon
    ξ hξ ψ hψ
  have hP := hSet.isAdmissible
  let wv : Fin k → ThickenedBubbleSpace 𝒜 V p.numWords T.numVertices := fun i => (T.baseComponent i, T.bubbleComponent i)
  have hbil : ∀ x ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble,
      ∀ y ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble,
      totalInner (T.bundle.metric 𝒟.metric T.configuration.time) x y = totalInner (T.bundle.metric 𝒟.metric T.configuration.time) y x ∧
      ∀ w ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble, ∀ c : ℝ,
        totalInner (T.bundle.metric 𝒟.metric T.configuration.time) (x + c • y) w =
          totalInner (T.bundle.metric 𝒟.metric T.configuration.time) x w + c * totalInner (T.bundle.metric 𝒟.metric T.configuration.time) y w :=
    fun x hx y hy => ⟨totalInner_comm _ x y, fun w hw c => totalInner_add_smul_left hP _ (isAdmissible_of_mem_limitCokernelSubmodule hx) (isAdmissible_of_mem_limitCokernelSubmodule hy) (isAdmissible_of_mem_limitCokernelSubmodule hw) c⟩
  have hpos : ∀ x ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble,
      0 ≤ totalInner (T.bundle.metric 𝒟.metric T.configuration.time) x x ∧ (totalInner (T.bundle.metric 𝒟.metric T.configuration.time) x x = 0 → x = 0) :=
    fun x hx => totalInner_self_nonneg_and_eq_zero hP _ (isAdmissible_of_mem_limitCokernelSubmodule hx)
  have hL := ((Fact.out : SymmetricFormOrthonormalFamilies) (ThickenedBubbleSpace 𝒜 V p.numWords T.numVertices) (limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble)
    (totalInner (T.bundle.metric 𝒟.metric T.configuration.time)) hbil).2 hpos
  have hwK : ∀ i, wv i ∈ limitCokernelSubmodule (P := P) p (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration T.bubble := fun i =>
    mem_limitCokernelSubmodule_iff.2 ⟨(hmem i).1, (hmem i).2⟩
  rcases hL.2 k wv hwK (fun i j => hon i j) with hspan | ⟨w', hw'K, hw'on⟩
  · obtain ⟨c, hc⟩ := hspan (ξ, ψ) (mem_limitCokernelSubmodule_iff.2 ⟨hξ, hψ⟩)
    refine ⟨c, ?_, fun v => ?_⟩
    · have := congrArg Prod.fst hc
      simpa [prod_fst_sum, wv] using this
    · have := congrFun (congrArg Prod.snd hc) v
      simpa [Prod.snd_sum, Finset.sum_apply, wv] using this
  · exact (false_of_orthonormal_of_mem_limitCokernelSubmodule hB 𝒟 hSet p ι l k z T S g m zv lam gv κ hHT χ hχ w' hw'K hw'on).elim

instance instFactLimitCokernelSpannedByFrame
    [Fact LimitKernelApproximatedByKernel] [Fact SymmetricFormOrthonormalFamilies] [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] :
    Fact LimitCokernelSpannedByFrame := ⟨limitCokernel_spanned_by_limits⟩

end MonopoleEquations
