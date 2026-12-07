import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormChangeOfVariables
open scoped Topology ContDiff Manifold
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace JetNormChartComparison

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_jetNormSq_le_mul_jetNormSq_transition [Fact LocalJetEstimates] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a b : Fin 𝒜.numCharts) (hov : IsOpen (𝒜.overlap a b))
    (hψ : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)) (hmap : MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.chartTarget b))
    {Lb : Set RealFourSpace} (hLb : IsCompact Lb) (hsub : Lb ⊆ 𝒜.overlap a b) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, ∀ x ∈ Lb, jetNormSq k (u.1 a) x ≤ C * jetNormSq k (u.1 b) (𝒜.transition a b x) := by
  have hUb : IsOpen (𝒜.chartTarget b) := (𝒜.chart b).open_target
  obtain ⟨C1, hC1⟩ := ((Fact.out : LocalJetEstimates) W W W Lb (𝒜.overlap a b) k hLb hov hsub).1 (κ a b)
    (hκ.contDiffOn a b)
  obtain ⟨C2, hC2⟩ := ((Fact.out : LocalJetEstimates) W W W Lb (𝒜.overlap a b) k hLb hov hsub).2.2.2.1
    (𝒜.transition a b) (𝒜.chartTarget b) hUb hψ hmap
  refine ⟨max C1 0 * max C2 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), fun u x hx => ?_⟩
  have hub : ContDiffOn ℝ ∞ (u.1 b) (𝒜.chartTarget b) := u.2.1.1 b
  have hcomp : ContDiffOn ℝ ∞ (u.1 b ∘ 𝒜.transition a b) (𝒜.overlap a b) := hub.comp hψ hmap
  have heq : u.1 a =ᶠ[𝓝 x] fun y => κ a b y ((u.1 b ∘ 𝒜.transition a b) y) := by
    filter_upwards [hov.mem_nhds (hsub hx)] with y hy
    exact u.2.1.2 a b y hy
  rw [jetNormSq_congr heq]
  calc _ ≤ C1 * jetNormSq k (u.1 b ∘ 𝒜.transition a b) x := hC1 _ hcomp x hx
    _ ≤ max C1 0 * jetNormSq k (u.1 b ∘ 𝒜.transition a b) x :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNorm_nonneg _ _ _)
    _ ≤ max C1 0 * (max C2 0 * jetNormSq k (u.1 b) (𝒜.transition a b x)) :=
        mul_le_mul_of_nonneg_left ((hC2 _ hub x hx).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNorm_nonneg _ _ _))) (le_max_right _ _)
    _ = _ := by ring

theorem exists_setIntegral_jetNormSq_le_mul_integralJetNormSq [Fact LocalJetEstimates] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (K : CompactShrinking 𝒜) (a b : Fin 𝒜.numCharts)
    (hov : IsOpen (𝒜.overlap a b)) (hψ : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b))
    (hmap : MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a))
    (hinv : ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x)
    (hov' : IsOpen (𝒜.overlap b a)) (hψ' : ContDiffOn ℝ ∞ (𝒜.transition b a) (𝒜.overlap b a))
    {Lb : Set RealFourSpace} (hLb : IsCompact Lb) (hsub : Lb ⊆ 𝒜.overlap a b ∩ 𝒜.transition a b ⁻¹' interior (K.compactPiece b))
    (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, ∫ x in Lb, jetNormSq k (u.1 a) x ≤ C * integralJetNormSq (K.compactPiece b) k (u.1 b) := by
  have hmapU : MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.chartTarget b) := fun x hx => (hmap hx).1
  obtain ⟨C1, hC10, hC1⟩ := exists_jetNormSq_le_mul_jetNormSq_transition hκ a b hov hψ hmapU hLb (fun x hx => (hsub hx).1) k
  obtain ⟨M, hM0, hM⟩ := exists_setIntegral_comp_le_mul_setIntegral hov' hψ' hLb (hψ.continuousOn.mono fun x hx => (hsub hx).1)
    (K.isCompact b) (fun x hx => ⟨hmap (hsub hx).1, interior_subset (hsub hx).2⟩)
    (fun x hx => hinv x (hsub hx).1)
  refine ⟨C1 * M, mul_nonneg hC10 hM0, fun u => ?_⟩
  have hjb := continuousOn_jetNormSq (𝒜.chart b).open_target (u.2.1.1 b) k
  have hja := continuousOn_jetNormSq (𝒜.chart a).open_target (u.2.1.1 a) k
  have ia : IntegrableOn (jetNormSq k (u.1 a)) Lb :=
    (hja.mono fun x hx => (hsub hx).1.1).integrableOn_compact hLb
  have ib : IntegrableOn (fun x => C1 * jetNormSq k (u.1 b) (𝒜.transition a b x)) Lb :=
    (continuousOn_const.mul (hjb.comp (hψ.continuousOn.mono fun x hx => (hsub hx).1)
      fun x hx => hmapU (hsub hx).1)).integrableOn_compact hLb
  calc ∫ x in Lb, jetNormSq k (u.1 a) x ≤ ∫ x in Lb, C1 * jetNormSq k (u.1 b) (𝒜.transition a b x) :=
        setIntegral_mono_on ia ib hLb.measurableSet fun x hx => hC1 u x hx
    _ = C1 * ∫ x in Lb, jetNormSq k (u.1 b) (𝒜.transition a b x) := integral_const_mul _ _
    _ ≤ C1 * (M * integralJetNormSq (K.compactPiece b) k (u.1 b)) :=
        mul_le_mul_of_nonneg_left (hM _ (jetNorm_nonneg k _) (hjb.mono (K.subset_chartTarget b))) hC10
    _ = _ := by ring

end

theorem compactShrinking_jetNormSq_nonneg {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : CompactShrinking 𝒜) (k : ℕ)
    (u : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k u :=
  Finset.sum_nonneg fun _ _ => integralJetNormSq_nonneg _ _ _

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_integralJetNormSq_le_mul_jetNormSq [Fact AtlasShrinkingExists] [Fact LocalJetEstimates] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (K : CompactShrinking 𝒜)
    (a : Fin 𝒜.numCharts) (L : Set RealFourSpace) (k : ℕ) (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) :
    ∃ C, 0 ≤ C ∧ ∀ u : κ.smoothSections, integralJetNormSq L k (u.1 a) ≤ C * K.jetNormSq k u.1 := by
  have hSE := ((Fact.out : AtlasShrinkingExists) X 𝒜).2.2.2
  let O : Fin 𝒜.numCharts → Set RealFourSpace := fun b => 𝒜.overlap a b ∩ 𝒜.transition a b ⁻¹' interior (K.compactPiece b)
  have hO : ∀ b ∈ (Finset.univ : Finset (Fin 𝒜.numCharts)), IsOpen (O b) := fun b _ =>
    (hSE a b).2.1.continuousOn.isOpen_inter_preimage (hSE a b).1 isOpen_interior
  have hcov : L ⊆ ⋃ b ∈ (Finset.univ : Finset (Fin 𝒜.numCharts)), O b := by
    intro x hx
    obtain ⟨b, hb1, hb2⟩ := K.exists_mem_interior ((𝒜.chart a).symm x)
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨b, ⟨hLU hx, hb1⟩, hb2⟩
  obtain ⟨Lp, hLpc, hLpO, hLeq⟩ := hL.finite_compact_cover Finset.univ O hO hcov
  have hpc := fun b => exists_setIntegral_jetNormSq_le_mul_integralJetNormSq hκ K a b (hSE a b).1 (hSE a b).2.1 (hSE a b).2.2.1 (hSE a b).2.2.2
    (hSE b a).1 (hSE b a).2.1 (hLpc b) (hLpO b) k
  choose C hC0 hC using hpc
  refine ⟨∑ b, C b, Finset.sum_nonneg fun b _ => hC0 b, fun u => ?_⟩
  have hja := continuousOn_jetNormSq (𝒜.chart a).open_target (u.2.1.1 a) k
  have iL : ∀ b, IntegrableOn (jetNormSq k (u.1 a)) (Lp b) := fun b =>
    (hja.mono fun x hx => (hLpO b hx).1.1).integrableOn_compact (hLpc b)
  have step1 : integralJetNormSq L k (u.1 a) ≤ ∑ b, ∫ x in Lp b, jetNormSq k (u.1 a) x := by
    unfold integralJetNormSq
    rw [← integral_indicator hL.measurableSet]
    have iS : ∀ b, Integrable ((Lp b).indicator (jetNormSq k (u.1 a))) := fun b =>
      (integrable_indicator_iff (hLpc b).measurableSet).2 (iL b)
    have iL' : Integrable (L.indicator (jetNormSq k (u.1 a))) :=
      (integrable_indicator_iff hL.measurableSet).2
        ((hja.mono hLU).integrableOn_compact hL)
    calc ∫ x, L.indicator (jetNormSq k (u.1 a)) x
        ≤ ∫ x, ∑ b, (Lp b).indicator (jetNormSq k (u.1 a)) x := by
          refine integral_mono iL' (integrable_finsetSum _ fun b _ => iS b) fun x => ?_
          by_cases hx : x ∈ L
          · rw [indicator_of_mem hx]
            have hx' := hx
            rw [hLeq] at hx'
            simp only [Finset.mem_univ, iUnion_true, mem_iUnion] at hx'
            obtain ⟨b0, hb0⟩ := hx'
            calc jetNormSq k (u.1 a) x = (Lp b0).indicator (jetNormSq k (u.1 a)) x :=
                  (indicator_of_mem hb0 _).symm
              _ ≤ ∑ b, (Lp b).indicator (jetNormSq k (u.1 a)) x :=
                  Finset.single_le_sum (f := fun b => (Lp b).indicator (jetNormSq k (u.1 a)) x)
                    (fun b _ => indicator_nonneg (fun y _ => jetNorm_nonneg k _ y) x)
                    (Finset.mem_univ b0)
          · rw [indicator_of_notMem hx]
            exact Finset.sum_nonneg fun b _ => indicator_nonneg (fun y _ => jetNorm_nonneg k _ y) x
      _ = ∑ b, ∫ x, (Lp b).indicator (jetNormSq k (u.1 a)) x :=
          integral_finsetSum _ fun b _ => iS b
      _ = ∑ b, ∫ x in Lp b, jetNormSq k (u.1 a) x := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact integral_indicator (hLpc b).measurableSet
  refine step1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => (hC b u).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hC0 b)
  exact Finset.single_le_sum (f := fun b => integralJetNormSq (K.compactPiece b) k (u.1 b)) (fun b _ => integralJetNormSq_nonneg _ _ _)
    (Finset.mem_univ b)

end
end JetNormChartComparison
end MonopoleEquations
