import MonopoleEquations.BubbleTreeModels.BilinearDifferenceBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem norm_one_mul_fst_le (q : SpinGaugeMonoid r s) : ‖(1 : ℍ) * q.1‖ ≤ ‖q‖ := by rw [one_mul]; exact norm_fst_le q
theorem norm_one_mul_snd_fst_le (q : SpinGaugeMonoid r s) : ‖(1 : ℍ) * q.2.1‖ ≤ ‖q‖ := by
  rw [one_mul]; exact (norm_fst_le q.2).trans (norm_snd_le q)

theorem exists_dist_evalSampleFunctional_vertexPairing_le (hS : StandingHypotheses 𝒟) (hPC : SegmentParallelTransportProperties) (hPA : SegmentTransportProperties) (hH : ExistsInvariantMeasuresAndCutoffs) (p : ThickeningChoice 𝒜 r s V)
    {ε₀ : ℝ} {k : ℕ} (C : ChartCutoffs 𝒜) {d : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
    {n : ℕ} {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
    {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
    {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}
    (hF : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x₀ : StandardInnerSpace d} (hx₀ : x₀ ∈ D)
    (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin n)) (j : Fin k) (i : Fin σ.numNodes) (w0 : Fin n) (hi : as i = some w0)
    {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) :
    ∃ U ∈ 𝓝[D] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      |(treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v) -
        (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v)| ≤ L * dist x x' := by
  haveI := (hH.1 r s).2.1
  haveI := (hH.1 1 0).2.1
  set a := σ.chartIndex i
  have ecol : ∀ x θ, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).evalSampleFunctional 𝒟.metric C σ as θ j (.vertexPairing i φ v) =
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2
        (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
        (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).localSections j) φ v := fun x θ => by
    simp only [BubbleTree.evalSampleFunctional, hi]; rfl
  obtain ⟨Uq, hUq, Mq, Lq, hLq, hq⟩ := exists_liftedTransition_bound_and_dist_le p C hF hadm hx₀ a w0
  obtain ⟨Λm, hΛm0, hΛm⟩ := exists_nonneg_norm_le_of_isCompact hK (f := fun θ : σ.ParameterSpace r s => (θ.2 i).2.1)
    (continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd)))
  obtain ⟨Ry, hRy0, hRy⟩ := exists_nonneg_norm_le_of_isCompact hK (f := fun θ : σ.ParameterSpace r s => (θ.2 i).1)
    (continuous_fst.comp ((continuous_apply i).comp continuous_snd))
  have cT : Continuous fun q : GaugeGroup 1 0 × RealFourSpace => leftRightMulCLM ((q.1 : GaugeAmbientAlgebra 1 0).1 0) 1 q.2 :=
    continuous_leftRightMulCLM_one ((continuous_apply 0).comp (continuous_fst.comp (continuous_subtype_val.comp
      continuous_fst))) continuous_snd
  obtain ⟨Th, hTh0, hTh⟩ := exists_nonneg_norm_le_of_isCompact (isCompact_univ.prod hφ.2.isCompact) cT
  set Mq' := max Mq 0
  obtain ⟨CF, hCF0, hCFb, hCFl⟩ := exists_norm_le_and_norm_sub_le_of_contDiffOn_isCompact isOpen_univ (contDiff_leftRightMulCLM_uncurry.of_le (by simp)).contDiffOn
    ((isCompact_closedBall (0 : ℍ) Mq').prod ((isCompact_closedBall (0 : ℍ) Mq').prod
      (isCompact_closedBall (0 : RealFourSpace) Th))) (subset_univ _)
  set R0 := Ry + Λm * CF
  set K0 := closedBall (0 : RealFourSpace) R0
  have hK0c : IsCompact K0 := isCompact_closedBall _ _
  set H := segmentsBetween K0
  have hHc : IsCompact H := isCompact_segmentsBetween hK0c
  obtain ⟨MA, hA⟩ := exists_isBoundedDistControlledOn_ball_of_jets (hF.bubble_iteratedFDerivTwoDistBounded w0).2.1 isOpen_univ
    (fun x hx => ((((hadm x hx).bubble_isInstanton w0).contDiff_potential).of_le (by simp)).contDiffOn) hHc (subset_univ _) hx₀
  obtain ⟨Mχ, hχ⟩ := exists_isBoundedDistControlledOn_ball_of_jets ((hF.bubble_iteratedFDerivTwoDistBounded w0).2.2.2 j) isOpen_univ
    (fun x hx => (((((hadm x hx).component_mem j).2 w0).1).of_le (by simp)).contDiffOn) hHc (subset_univ _) hx₀
  obtain ⟨Ru, hRu0, hRu⟩ := exists_norm_le_of_mem_unitary (r := r) (s := s)
  obtain ⟨Ca, hCa0, hCab, hCal⟩ := exists_groupAction_norm_le_and_sub_le_on_closedBall P hS.isAdmissible Ru
  have hMq' : 0 ≤ Mq' := le_max_right _ _
  have hMA : 0 ≤ MA := hA.nonneg ⟨hx₀, mem_ball_self one_pos⟩ (mem_segmentsBetween_self (mem_closedBall_self
    (show 0 ≤ R0 by positivity)))
  have hMχ : 0 ≤ Mχ := hχ.nonneg ⟨hx₀, mem_ball_self one_pos⟩ (mem_segmentsBetween_self (mem_closedBall_self
    (show 0 ≤ R0 by positivity)))
  set Mu := ‖P.quaternionMul‖ * (Lq * Mχ + Mq' * Mχ) + ‖P.quaternionMul‖ * Mq' * Mχ
  have hMu : 0 ≤ Mu := by positivity
  set Lk := Λm * CF * Lq
  set Lpt := 2 * max 1 (‖v‖ * (Ca * Mu)) * ((0 : ℝ) * Lk + ‖v‖ * (Ca * (2 * (4 * (MA * Lk + 2 * R0 *
    (MA * (1 + Lk))))) * Ru * Mu + Ca * (Mu * (1 + Lk))))
  have hLpt : 0 ≤ Lpt := by positivity
  set U := Uq ∩ (D ∩ ball x₀ 1)
  refine ⟨U, inter_mem hUq (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ one_pos))),
    (∫ z, |φ z|) * Λm ^ 2 * Lpt, fun x hx x' hx' θ hθ hw hw' => ?_⟩
  have gate : ∀ y, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv y).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
      pt y w0 ∈ (𝒜.chart a).source ∧ C.innerCutoff a (𝒜.chart a (pt y w0)) ≠ 0 := fun y hwy => by
    classical
    have h1 := vertexCutoff_ne_zero_of_weightDensity_ne_zero hwy i
    rw [hi] at h1
    change (if pt y w0 ∈ (𝒜.chart a).source then C.innerCutoff a (𝒜.chart a (pt y w0)) else 0) ≠ 0 at h1
    split_ifs at h1 with hs
    · exact ⟨hs, h1⟩
    · exact absurd rfl h1
  obtain ⟨hqb, hql⟩ := hq x hx.1 x' hx'.1 (gate x hw) (gate x' hw')
  have hqb' := (hq x' hx'.1 x' hx'.1 (gate x' hw') (gate x' hw')).1
  set Q := fun y : StandardInnerSpace d => B₀.1.liftedTransition (ch w0) a (𝒜.chart (ch w0) (pt y w0))
  have hQ1 : ∀ y, ‖Q y‖ ≤ Mq → ‖(1 : ℍ) * (Q y).1‖ ≤ Mq' := fun y h => (norm_one_mul_fst_le _).trans (h.trans (le_max_left _ _))
  have hQ2 : ∀ y, ‖Q y‖ ≤ Mq → ‖(1 : ℍ) * (Q y).2.1‖ ≤ Mq' := fun y h => (norm_one_mul_snd_fst_le _).trans (h.trans (le_max_left _ _))
  rw [ecol, ecol]
  set y := (θ.2 i).1
  set gg := (θ.2 i).2.2.2
  have hyK : y ∈ K0 := mem_closedBall_zero_iff.2 ((hRy θ hθ).trans (by
    have : 0 ≤ Λm * CF := by positivity
    linarith))
  have eka : ∀ x u, ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u =
      y + (θ.2 i).2.1 • leftRightMulCLM ((1 : ℍ) * (Q x).1) ((1 : ℍ) * (Q x).2.1) (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u) := by
    intro x u
    simp only [ChartPotentialData.affineChart, ChartPotentialData.linearPart, BubbleTree.localModel, treeAt, BubbleTree.chartTransition, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
    rfl
  have box : ∀ x', ‖Q x'‖ ≤ Mq → ∀ u ∈ tsupport φ, ((1 : ℍ) * (Q x').1, (1 : ℍ) * (Q x').2.1,
      leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u) ∈ closedBall (0 : ℍ) Mq' ×ˢ (closedBall (0 : ℍ) Mq' ×ˢ closedBall (0 : RealFourSpace) Th) :=
    fun x' h u hu => ⟨mem_closedBall_zero_iff.2 (hQ1 x' h), mem_closedBall_zero_iff.2 (hQ2 x' h),
      mem_closedBall_zero_iff.2 (hTh ((θ.2 i).2.2.1, u) ⟨mem_univ _, hu⟩)⟩
  have hκK : ∀ x', ‖Q x'‖ ≤ Mq → ∀ u ∈ tsupport φ,
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u ∈ K0 := by
    intro x' h u hu
    rw [eka, mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have e1 := hCFb _ (box x' h u hu)
    have e2 : ‖(θ.2 i).2.1‖ ≤ Λm := hΛm θ hθ
    have e3 : ‖y‖ ≤ Ry := hRy θ hθ
    have e4 := mul_le_mul e2 e1 (norm_nonneg _) hΛm0
    linarith
  have hww : ∀ u ∈ tsupport φ, ‖((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u -
      ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u‖ ≤ Lk * dist x x' := by
    intro u hu
    rw [eka, eka, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    have e1 := hCFl _ (box x hqb u hu) _ (box x' hqb' u hu)
    have e2 : ‖((1 : ℍ) * (Q x).1, (1 : ℍ) * (Q x).2.1, leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u) -
        ((1 : ℍ) * (Q x').1, (1 : ℍ) * (Q x').2.1, leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u)‖ ≤ Lq * dist x x' := by
      refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
      · simp only [Prod.fst_sub, one_mul]
        rw [← Prod.fst_sub]; exact (norm_fst_le _).trans hql
      · simp only [Prod.snd_sub, Prod.fst_sub, one_mul]
        rw [← Prod.fst_sub, ← Prod.snd_sub]; exact (norm_fst_le _).trans ((norm_snd_le _).trans hql)
      · simp only [Prod.snd_sub, sub_self, norm_zero]; positivity
    calc ‖(θ.2 i).2.1‖ * ‖leftRightMulCLM ((1 : ℍ) * (Q x).1) ((1 : ℍ) * (Q x).2.1) (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u) -
          leftRightMulCLM ((1 : ℍ) * (Q x').1) ((1 : ℍ) * (Q x').2.1) (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 u)‖
        ≤ Λm * (CF * (Lq * dist x x')) :=
          mul_le_mul (hΛm θ hθ) (e1.trans (mul_le_mul_of_nonneg_left e2 hCF0)) (norm_nonneg _) hΛm0
      _ = Lk * dist x x' := by ring
  have kc : ∀ x, Continuous (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i)) :=
    fun x => continuous_const.add (ContinuousLinearMap.continuous _)
  have sm0 : ∀ x ∈ U, ContDiffOn ℝ ∞ (vx x w0).potential univ := fun x hx => ((hadm x hx.2.1).bubble_isInstanton w0).contDiff_potential.contDiffOn
  have uc : ∀ x ∈ U, ContinuousOn (fun w => P.quaternionMul (star ((1 : ℍ) * (Q x).2.1)) (χv x j w0 w)) univ :=
    fun x hx => ((P.quaternionMul _).continuous.comp (((hadm x hx.2.1).component_mem j).2 w0).1.continuous).continuousOn
  have hc : ∀ x ∈ U, Continuous fun u => (1 : ℝ) * ⟪v, P.groupAction (star (segmentParallelTransport (vx x w0).potential y
      (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u) * gg.1))
      (P.quaternionMul (star ((1 : ℍ) * (Q x).2.1)) (χv x j w0
        (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).affineChart (θ.2 i) u)))⟫ := fun x hx =>
    continuous_const.mul ((continuousOn_inner_groupAction_star_mul P hS.isAdmissible (continuousOn_segmentParallelTransport hPA isOpen_univ convex_univ (sm0 x hx) (mem_univ y)) gg
      (uc x hx) v).comp_continuous (kc x) (fun _ => mem_univ _))
  have key := sectionPairing_sub_le P ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0))
    ((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a (some w0)) y gg _ _ ((θ.2 i).2.1 ^ 2)
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).localModel 𝒟.metric C a (some w0)).localSections j)
    (((treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x').localModel 𝒟.metric C a (some w0)).localSections j) hφ v (B := Lpt * dist x x')
    (hc x hx) (hc x' hx') ?_
  · refine key.trans ?_
    have h1 : |(θ.2 i).2.1 ^ 2| ≤ Λm ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hΛm θ hθ) 2
    have h2 : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
    have h3 : 0 ≤ Lpt * dist x x' := mul_nonneg hLpt dist_nonneg
    calc (∫ z, |φ z|) * |(θ.2 i).2.1 ^ 2| * (Lpt * dist x x') ≤ (∫ z, |φ z|) * Λm ^ 2 * (Lpt * dist x x') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
      _ = _ := by ring
  intro u hu
  have hd := dist_nonneg (x := x) (y := x')
  have hstar : ‖star ((1 : ℍ) * (Q x).2.1) - star ((1 : ℍ) * (Q x').2.1)‖ ≤ Lq * dist x x' := by
    rw [← star_sub, norm_star, one_mul, one_mul, ← Prod.fst_sub, ← Prod.snd_sub]
    exact (norm_fst_le _).trans ((norm_snd_le _).trans hql)
  have hs' : ∀ x'', ‖Q x''‖ ≤ Mq → ‖star ((1 : ℍ) * (Q x'').2.1)‖ ≤ Mq' := fun x'' h => by
    rw [norm_star]; exact hQ2 x'' h
  have hupair : ∀ q ∈ H, ∀ q' ∈ H, ‖P.quaternionMul (star ((1 : ℍ) * (Q x).2.1)) (χv x j w0 q)‖ ≤ Mu ∧
      ‖P.quaternionMul (star ((1 : ℍ) * (Q x).2.1)) (χv x j w0 q) - P.quaternionMul (star ((1 : ℍ) * (Q x').2.1)) (χv x' j w0 q')‖ ≤
        Mu * (dist x x' + ‖q - q'‖) := fun q hq q' hq' => by
    have b1 := hχ x hx.2 x' hx'.2 q hq q' hq'
    have hPq := norm_nonneg P.quaternionMul
    constructor
    · refine (P.quaternionMul.le_opNorm₂ _ _).trans ?_
      have : ‖P.quaternionMul‖ * ‖star ((1 : ℍ) * (Q x).2.1)‖ * ‖χv x j w0 q‖ ≤ ‖P.quaternionMul‖ * Mq' * Mχ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hs' x hqb) hPq) b1.1 (norm_nonneg _) (by positivity)
      have : 0 ≤ ‖P.quaternionMul‖ * (Lq * Mχ + Mq' * Mχ) := by positivity
      linarith
    · refine (norm_bilinear_sub_le P.quaternionMul (hs' x' hqb') b1.1 hstar b1.2).trans ?_
      have hq0 : 0 ≤ ‖q - q'‖ := norm_nonneg _
      have : ‖P.quaternionMul‖ * (Lq * dist x x' * Mχ + Mq' * (Mχ * (dist x x' + ‖q - q'‖))) ≤
          ‖P.quaternionMul‖ * (Lq * Mχ + Mq' * Mχ) * (dist x x' + ‖q - q'‖) := by
        have : Lq * dist x x' * Mχ ≤ Lq * Mχ * (dist x x' + ‖q - q'‖) := by nlinarith [mul_nonneg hLq hMχ]
        nlinarith
      have : 0 ≤ ‖P.quaternionMul‖ * Mq' * Mχ * (dist x x' + ‖q - q'‖) := by positivity
      nlinarith
  have hu'b : ∀ q ∈ H, ‖P.quaternionMul (star ((1 : ℍ) * (Q x').2.1)) (χv x' j w0 q)‖ ≤ Mu := fun q hq => by
    have b1 := (hχ x' hx'.2 x' hx'.2 q hq q hq).1
    refine (P.quaternionMul.le_opNorm₂ _ _).trans ?_
    have : ‖P.quaternionMul‖ * ‖star ((1 : ℍ) * (Q x').2.1)‖ * ‖χv x' j w0 q‖ ≤ ‖P.quaternionMul‖ * Mq' * Mχ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hs' x' hqb') (norm_nonneg _)) b1 (norm_nonneg _) (by positivity)
    have : 0 ≤ ‖P.quaternionMul‖ * (Lq * Mχ + Mq' * Mχ) := by positivity
    linarith
  exact abs_cutoff_mul_inner_transport_sub_le P hPC (K0 := K0) (H := H) subset_rfl (rt := fun _ => (1 : ℝ)) (fun _ => by simp) (Lrt := 0) le_rfl
    (fun _ _ => by simp) hd (by positivity) (fun q hq q' hq' => hA x hx.2 x' hx'.2 q hq q' hq')
    ((sm0 x hx).continuousOn.mono (subset_univ _)) ((sm0 x' hx').continuousOn.mono (subset_univ _))
    hupair hu'b (RK := R0) (fun w hw => mem_closedBall_zero_iff.1 hw) hRu hCa0 hCab hCal hyK
    (fun _ => hκK x hqb u hu) (fun _ => hκK x' hqb' u hu) (hww u hu) gg v

end MonopoleEquations.MomentDistControlledDependence
