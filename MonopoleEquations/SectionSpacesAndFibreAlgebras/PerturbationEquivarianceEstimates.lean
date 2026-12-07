import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtendedGaugeAction
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationPerturbation

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isFib_comp_snd {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    B.configCocycle.IsSmoothFibreMapFamily B.equationCocycle (fun t a y w => N t a y w.snd) where
  contDiffOn a := by
    have h := hN.isSmoothFibreMapFamily.contDiffOn a
    have hs : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V => WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2) :=
      (WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.comp contDiff_snd.snd
    have hL : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace × ConfigurationFibre r s V =>
        (z.1, z.2.1, WithLp.sndL 2 ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V z.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk hs)
    exact h.comp hL.contDiffOn (fun z hz => ⟨mem_univ _, hz.2.1, mem_univ _⟩)
  apply_transition_eq t a b x hx v := by
    have : (B.configCocycle a b x v).snd = B.positiveActionCocycle a b x v.snd := rfl
    show N t a x (B.configCocycle a b x v).snd = B.equationCocycle a b x (N t b (𝒜.transition a b x) v.snd)
    rw [this]
    exact hN.isSmoothFibreMapFamily.apply_transition_eq t a b x hx v.snd

variable {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem configAction_snd_eq_positivePart (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : (w.actOnConfig u).snd = w.positivePart u.snd := rfl
theorem b_apply_snd (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) : (FibreAlgebra.negDerivMulStar τ w).snd = 0 := rfl
theorem gaugeAction_apply_snd (geo : 𝒟.IsGeometric 𝒮) (t : ℝ) (w : B.fibreAlgebraCocycle.smoothSections) (u : B.configCocycle.smoothSections) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : ((𝒮.gaugeAction t w u).1 a x).snd = (w.1 a x).positivePart (u.1 a x).snd := by
  unfold ScaledGaugeSystem.gaugeAction
  rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, WithLp.add_snd, geo.configRep_apply w u a x hx,
    geo.derivCoupling_apply _ w a x hx, configAction_snd_eq_positivePart, b_apply_snd, add_zero]

theorem composition_gaugeAction_equivariant (hNE : SmoothCompositionDifferentiable) (hNC : SmoothCompositionContinuous) (hK : BundleCocyclesOrthogonal) (hW : FibreAlgebraOperationsContinuousLinear) (hM : LocalOperatorsExist)
    (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) :
    ∀ t, ∀ w ∈ 𝒮.gaugeGroup, ∀ u, ∃ y0 y1 : B.equationCocycle.smoothSections,
      superpositionOperator 𝒮.configScale 𝒮.equationScale (7 + 1) (fun t a y w => N t a y w.snd) t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 𝒮.equationScale.toCompletedLevel (7 + 1) y0 ∧
      superpositionOperator 𝒮.configScale 𝒮.equationScale (7 + 1) (fun t a y w => N t a y w.snd) t (𝒮.configScale.toCompletedLevel (7 + 1) (𝒮.gaugeAction t w u)) =
        𝒮.equationScale.toCompletedLevel (7 + 1) y1 ∧ y1 = 𝒮.equationRep w y0 := by
  intro t w hw u
  obtain ⟨hκX, hκY, -⟩ := hK X 𝒜 r s V P hP B
  have hfib := isFib_comp_snd hN
  have hnem := (hNE X 𝒜 _ B.configCocycle hκX _ B.equationCocycle hκY 𝒮.configScale 𝒮.equationScale geo.configScale_isEquivalentToCoordinateNorm geo.equationScale_isEquivalentToCoordinateNorm _ hfib (7 + 1)
    (by norm_num)).1
  have hex := (hNC X 𝒜 _ B.configCocycle hκX _ B.equationCocycle hκY 𝒮.configScale 𝒮.equationScale geo.configScale_isEquivalentToCoordinateNorm geo.equationScale_isEquivalentToCoordinateNorm _ hfib).1
  choose Fn hFn using hex
  refine ⟨Fn t u, Fn t (𝒮.gaugeAction t w u), hnem.2 t u _ (hFn t u), hnem.2 t _ _ (hFn t _), ?_⟩
  obtain ⟨g, hg, hwg⟩ := (geo.mem_gaugeGroup_iff w).1 hw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := hW r s V P hP
  apply (hM X 𝒜 _ B.equationCocycle hκY _ B.equationCocycle hκY).1
  intro a x hx
  rw [hFn t _ a x hx, geo.equationRep_apply w _ a x hx, hFn t u a x hx]
  show N t a x ((𝒮.gaugeAction t w u).1 a x).snd = (w.1 a x).actOnEquation (N t a x (u.1 a x).snd)
  rw [gaugeAction_apply_snd geo t w u a x hx, hwg a x hx]
  have hp : (P.gaugeToFibreAlgebra (g a x)).positivePart = P.groupAction (g a x) := (h15 _ _ _ _).2.2.1
  rw [hp, hN.apply_groupAction_eq t a x hx (g a x) (hg.mem_unitary a x hx)]

theorem mem_of_gaugeAction_mem (hGD : GeometricSystemCorrespondence) (hGV : ScaledSystemValid) (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮)
    {O : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O) :
    ∀ t u w, w ∈ 𝒮.gaugeGroup → (t, 𝒮.gaugeAction t w u) ∈ O → (t, u) ∈ O := by
  intro t u w hw h
  have hV := hGV X 𝒜 r s V P hP B 𝒟 𝒮 geo
  obtain ⟨-, -, -, -, h5, -⟩ := hGD X 𝒜 r s V P hP B 𝒟 𝒮 geo t
  apply hO.mem_of_isGaugeEquivalent t _ u h
  rw [← h5]
  obtain ⟨hs, -, hsw⟩ := hV.star_mem_and_mul_star_eq_one w hw
  refine ⟨𝒮.star w, hs, ?_⟩
  rw [← hV.action_mul t _ hs _ hw, hsw]
  simp only [ScaledGaugeSystem.gaugeAction, hV.representation_one.1, hV.covariantDeriv_one, map_zero, LinearMap.zero_apply, add_zero]

theorem mul_sq_lt_of_mul_add_one_lt (M n ε : ℝ) (hM : 0 ≤ M) (h0 : 0 ≤ n) (h1 : n ≤ 1) (h2 : n * (M + 1) < ε) :
    M * n ^ 2 < ε := by
  have h3 : n ^ 2 ≤ n := by nlinarith
  calc M * n ^ 2 ≤ M * n := mul_le_mul_of_nonneg_left h3 hM
    _ ≤ n * (M + 1) := by nlinarith
    _ < ε := h2

theorem cn_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (K : CompactShrinking 𝒜) (k : ℕ)
    (f : 𝒜.LocalFamily W) : 0 ≤ K.jetNormSq k f :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exists_jet_le_mul_norm_sq (hjet : ChartJetNormBound) (hE : ContinuousExtensionProperties) (hK : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮)
    (K : CompactShrinking 𝒜) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v : B.configCocycle.smoothSections, ∀ a, ∀ x ∈ K.compactPiece a,
      jetNormSq 1 (v.1 a) x ≤ M * ‖𝒮.configScale.toCompletedLevel (7 + 1) v‖ ^ 2 := by
  obtain ⟨hκX, -⟩ := hK X 𝒜 r s V P hP B
  have hC : ∀ a, ∃ C, 0 ≤ C ∧ ∀ v : B.configCocycle.smoothSections, ∀ x ∈ K.compactPiece a, jetNormSq 1 (v.1 a) x ≤ C * K.jetNormSq 5 v.1 := by
    intro a
    obtain ⟨C, hC⟩ := hjet X 𝒜 _ B.configCocycle hκX K a (K.compactPiece a) 1 (K.isCompact a) (K.subset_chartTarget a)
    refine ⟨max C 0, le_max_right _ _, fun v x hx => ((hC v).2 x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (cn_nonneg K _ _)
  choose C hC0 hC using hC
  obtain ⟨D, hD0, hD⟩ := geo.configScale_isEquivalentToCoordinateNorm K 5
  refine ⟨(∑ a, C a) * D, mul_nonneg (Finset.sum_nonneg fun i _ => hC0 i) hD0.le, ?_⟩
  intro v a x hx
  have h1 := hC a v x hx
  have h2 := (hD v).2
  have h3 : 𝒮.configScale.innerForm 5 v v ≤ 𝒮.configScale.innerForm (7 + 1) v v := ip_apply_self_le_of_le _ (by norm_num) v
  have h0 : 0 ≤ 𝒮.configScale.innerForm (7 + 1) v v := (𝒮.configScale.inner_zero_self_nonneg v).trans (𝒮.configScale.inner_zero_le _ v)
  have h4 : ‖𝒮.configScale.toCompletedLevel (7 + 1) v‖ ^ 2 = 𝒮.configScale.innerForm (7 + 1) v v := by
    rw [norm_toCompletedLevel hE, InnerProductScale.levelNorm, Real.sq_sqrt h0]
  have h5 : C a ≤ ∑ a, C a := Finset.single_le_sum (fun i _ => hC0 i) (Finset.mem_univ a)
  rw [h4]
  calc jetNormSq 1 (v.1 a) x ≤ C a * K.jetNormSq 5 v.1 := h1
    _ ≤ C a * (D * 𝒮.configScale.innerForm 5 v v) := mul_le_mul_of_nonneg_left h2 (hC0 a)
    _ ≤ (∑ a, C a) * (D * 𝒮.configScale.innerForm (7 + 1) v v) :=
      mul_le_mul h5 (mul_le_mul_of_nonneg_left h3 hD0.le)
        (mul_nonneg hD0.le ((𝒮.configScale.inner_zero_self_nonneg v).trans (𝒮.configScale.inner_zero_le _ v))) ((hC0 a).trans h5)
    _ = (∑ a, C a) * D * 𝒮.configScale.innerForm (7 + 1) v v := by ring

theorem mem_completionInteriorDomain_of_mem (hjet : ChartJetNormBound) (hE : ContinuousExtensionProperties) (hK : BundleCocyclesOrthogonal) (hP : P.IsQuaternionicUnitary) (geo : 𝒟.IsGeometric 𝒮)
    {O : Set (ℝ × B.configCocycle.smoothSections)} (hO : 𝒟.IsAdmissibleDomain O) (t : ℝ) (u : B.configCocycle.smoothSections) (h : (t, u) ∈ O) :
    (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ completionInteriorDomain 𝒮.configScale (7 + 1) O := by
  obtain ⟨K, ε, hε, hK'⟩ := hO.exists_jetNormSq_ball_subset (t, u) h
  obtain ⟨M, hM0, hbound⟩ := exists_jet_le_mul_norm_sq hjet hE hK hP geo K
  have hM1 : 0 < M + 1 := by linarith
  have hδ0 : 0 < min 1 (ε / (M + 1)) := lt_min one_pos (div_pos hε hM1)
  refine ⟨min ε (min 1 (ε / (M + 1))), lt_min hε hδ0, fun z' hz' => hK' z' ?_ ?_⟩
  · rw [Prod.dist_eq] at hz'
    have := (le_max_left _ _).trans_lt hz'
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_left _ _)
  · intro a x hx
    rw [Prod.dist_eq] at hz'
    have hz2 := ((le_max_right _ _).trans_lt hz').trans_le (min_le_right _ _)
    rw [dist_eq_norm, ← map_sub] at hz2
    have hb := hbound (z'.2 - u) a x hx
    have hn0 : 0 ≤ ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ := norm_nonneg _
    have hn1 : ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ ≤ 1 := hz2.le.trans (min_le_left _ _)
    have hn2 : ‖𝒮.configScale.toCompletedLevel (7 + 1) (z'.2 - u)‖ < ε / (M + 1) := hz2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hM1] at hn2
    have e : (z'.2 - u).1 a = z'.2.1 a - u.1 a := rfl
    rw [e] at hb
    exact hb.trans_lt (mul_sq_lt_of_mul_add_one_lt _ _ _ hM0 hn0 hn1 hn2)
end

end RealizationPerturbation
end MonopoleEquations
