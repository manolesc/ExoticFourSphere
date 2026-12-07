import MonopoleEquations.SectionSpacesAndFibreAlgebras.JetNormSqBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeInvariantOpenDomain
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

structure ConvergingConfigurationSequence (M : ℝ → CompatibleMetric B) (K : CompactShrinking 𝒜) (t : ℝ) (c : Configuration 𝒜 r s V) (tn : ℕ → ℝ)
    (cn : ℕ → Configuration 𝒜 r s V) : Prop where
  limit_isSmoothConfiguration : (M t).IsSmoothConfiguration c
  seq_isSmoothConfiguration : ∀ n, (M (tn n)).IsSmoothConfiguration (cn n)
  abs_sub_param_lt : ∀ n, |tn n - t| < 1 / ((n : ℝ) + 1)
  jet_sub_lt : ∀ n a, ∀ x ∈ K.compactPiece a, jetNormSq 1 ((cn n).potential a - c.potential a) x < (1 / ((n : ℝ) + 1)) ^ 2 ∧
    jetNormSq 1 ((cn n).matterField a - c.matterField a) x < (1 / ((n : ℝ) + 1)) ^ 2

variable {M : ℝ → CompatibleMetric B} {K : CompactShrinking 𝒜} {t : ℝ} {c : Configuration 𝒜 r s V} {tn : ℕ → ℝ} {cn : ℕ → Configuration 𝒜 r s V}

theorem norm_matterField_sub_lt_inv_succ (hBP : B.positiveActionCocycle.IsOrthogonalCocycle) (h : ConvergingConfigurationSequence M K t c tn cn) (n : ℕ) {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) : ‖(cn n).matterField a x - c.matterField a x‖ < 1 / ((n : ℝ) + 1) := by
  obtain ⟨b, y, hy, he⟩ := exists_norm_eq_on_compactPiece K hBP (isSection_sub (h.seq_isSmoothConfiguration n).isSmoothSection.2 h.limit_isSmoothConfiguration.isSmoothSection.2) hx
  rw [show ‖(cn n).matterField a x - c.matterField a x‖ = ‖(cn n).matterField b y - c.matterField b y‖ from he]
  exact (norm_lt_and_norm_fderiv_lt_of_jetNormSq_lt (by positivity) (h.jet_sub_lt n b y hy).2).1

theorem eventually_norm_matterField_lt (hBP : B.positiveActionCocycle.IsOrthogonalCocycle) (h : ConvergingConfigurationSequence M K t c tn cn) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) (C : ℝ) (hC : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ < C) :
    ∀ᶠ n in (l : Filter ℕ), ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖(cn n).matterField a x‖ < C := by
  refine eventually_norm_lt_of_tendsto_ultrafilter K l (fun n => (cn n).matterField) c.matterField C
    (fun n a x hx => exists_norm_eq_on_compactPiece K hBP (h.seq_isSmoothConfiguration n).isSmoothSection.2 hx) ?_ (fun b y hy => hC b y (K.subset_chartTarget b hy))
  intro b y hy yn hK hyn
  have hg : Tendsto (fun n => c.matterField b (yn n)) l (𝓝 (c.matterField b y)) :=
    ((h.limit_isSmoothConfiguration.isSmoothSection.1 b).continuousOn.continuousAt (DegreeHomotopyInvariance.chartTarget_mem_nhds (K.subset_chartTarget b hy))).tendsto.comp hyn
  exact tendsto_of_norm_sub_le_inv_succ hl hg (hK.mono fun n hn => (norm_matterField_sub_lt_inv_succ hBP h n (K.subset_chartTarget b hn)).le)

theorem isContinuous_sq_norm_blockProjection (hBP : B.positiveActionCocycle.IsOrthogonalCocycle) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (β : Fin E.numBlocks) {Φ : 𝒜.LocalFamily V}
    (hΦ : B.positiveActionCocycle.IsSmoothSection Φ) : 𝒜.IsContinuous (fun a x => ‖E.blockProjection β (Φ a x)‖ ^ 2) := by
  refine ⟨fun a b x hx => ?_, fun a => ?_⟩
  · show ‖E.blockProjection β (Φ a x)‖ ^ 2 = ‖E.blockProjection β (Φ b (𝒜.transition a b x))‖ ^ 2
    have e1 : E.blockProjection β (B.positiveActionCocycle a b x (Φ b (𝒜.transition a b x))) = B.positiveActionCocycle a b x (E.blockProjection β (Φ b (𝒜.transition a b x))) :=
      map_liftAct_of_isBlock (hE.blocks.isEquivariantProjection β) _ _
    rw [hΦ.2 a b x hx, e1, hBP.norm_apply_eq a b x hx]
  · exact (((E.blockProjection β).continuous.comp_continuousOn (hΦ.1 a).continuousOn).norm).pow 2

theorem tendsto_blockNorms [MeasurableSpace X] [BorelSpace X] [Fact IntegralTendstoOfBoundedConvergence] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (hBP : B.positiveActionCocycle.IsOrthogonalCocycle) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (h : ConvergingConfigurationSequence M K t c tn cn) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) :
    Tendsto (fun n => E.blockSqNorms (M (tn n)) (cn n)) l (𝓝 (E.blockSqNorms (M t) c)) := by
  obtain ⟨C0, hC0, hb⟩ := exists_norm_le_of_continuousOn_compactPiece K hBP h.limit_isSmoothConfiguration.isSmoothSection.2
    fun b => (h.limit_isSmoothConfiguration.isSmoothSection.1 b).continuousOn.mono (K.subset_chartTarget b)
  refine tendsto_pi_nhds.2 fun β => ?_
  have hd : ∀ n a, ∀ x ∈ 𝒜.chartTarget a, ‖(cn n).matterField a x - c.matterField a x‖ ≤ 1 / ((n : ℝ) + 1) :=
    fun n a x hx => (norm_matterField_sub_lt_inv_succ hBP h n hx).le
  have h1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  exact (@Fact.out IntegralTendstoOfBoundedConvergence _) r s V X P 𝒜 B M hP hM ℕ l tn t ∅
    (fun n a x => ‖E.blockProjection β ((cn n).matterField a x)‖ ^ 2) (fun a x => ‖E.blockProjection β (c.matterField a x)‖ ^ 2)
    (‖E.blockProjection β‖ ^ 2 * (C0 + 1) ^ 2) (tendsto_of_abs_sub_lt_inv_succ hl h.abs_sub_param_lt) (isContinuous_sq_norm_blockProjection hBP hE β h.limit_isSmoothConfiguration.isSmoothSection)
    (Eventually.of_forall fun n => ⟨isContinuous_sq_norm_blockProjection hBP hE β (h.seq_isSmoothConfiguration n).isSmoothSection, fun a x hx => by
      have hq : ‖(cn n).matterField a x‖ ≤ C0 + 1 := by
        have := norm_le_norm_add_norm_sub' ((cn n).matterField a x) (c.matterField a x)
        linarith [hd n a x hx, h1 n, hb a x hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h2 : ‖E.blockProjection β ((cn n).matterField a x)‖ ≤ ‖E.blockProjection β‖ * (C0 + 1) :=
        ((E.blockProjection β).le_opNorm _).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
      calc ‖E.blockProjection β ((cn n).matterField a x)‖ ^ 2 ≤ (‖E.blockProjection β‖ * (C0 + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = ‖E.blockProjection β‖ ^ 2 * (C0 + 1) ^ 2 := by ring⟩)
    (fun a K' hK' _ => Metric.tendstoUniformlyOn_iff.2 fun ε hε => by
      filter_upwards [eventually_mul_inv_succ_lt hl (‖E.blockProjection β‖ ^ 2 * (2 * C0 + 1)) hε] with n hn x hx
      have hxU : x ∈ 𝒜.chartTarget a := (hK' hx).1
      rw [Real.dist_eq, abs_sub_comm]
      exact (abs_sq_norm_apply_sub_sq_norm_apply_le (E.blockProjection β) (hd n a x hxU) (h1 n) (hb a x hxU)).trans_lt hn)

theorem eventually_norm_selfDualFieldStrength_lt [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] (hP : P.IsQuaternionicUnitary) (hM : CompatibleMetric.IsSmoothFamily M)
    (h : ConvergingConfigurationSequence M K t c tn cn) (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop) (C : ℝ)
    (hC : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength ((M t).frame a) (c.potential a) x‖ < C) :
    ∀ᶠ n in (l : Filter ℕ), ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖selfDualFieldStrength ((M (tn n)).frame a) ((cn n).potential a) x‖ < C := by
  have hBA : B.HasOrthogonalAssociatedCocycles B.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B.adjointCocycle hP
  have hV : (B.selfDualCocycle B.adjointCocycle).IsOrthogonalCocycle := hBA.selfDualCocycle_isOrthogonalCocycle hBA.adjointCocycle_isOrthogonalCocycle
  refine eventually_norm_lt_of_tendsto_ultrafilter K l (fun n a => selfDualFieldStrength ((M (tn n)).frame a) ((cn n).potential a)) (fun a => selfDualFieldStrength ((M t).frame a) (c.potential a)) C
    (fun n a x hx => exists_norm_eq_on_compactPiece K hV
      (((@Fact.out HasSmoothOperations _) (M (tn n)) (fun _ => 0) hP).isSmoothSection_selfDualFieldStrength (h.seq_isSmoothConfiguration n).isConnection).2 hx) ?_
    (fun b y hy => hC b y (K.subset_chartTarget b hy))
  intro b y hy yn hK hyn
  have hyU := K.subset_chartTarget b hy
  have hA := h.limit_isSmoothConfiguration.isConnection.smooth b
  refine tendsto_selfDualFieldStrength_of_tendsto_fderiv (e := fun τ => (M τ).frame b) (DegreeHomotopyInvariance.isOpen_chartTarget b) (hM b)
    (fun τ x hx => ((M τ).frame_isSmoothOn b).isInvertible x hx) hyU (tendsto_of_abs_sub_lt_inv_succ hl h.abs_sub_param_lt) hyn ?_
    ((hA.contDiffAt (DegreeHomotopyInvariance.chartTarget_mem_nhds hyU)).differentiableAt (by simp)) ?_ ?_
  · exact hK.mono fun n hn =>
      (((h.seq_isSmoothConfiguration n).isConnection.smooth b).contDiffAt (DegreeHomotopyInvariance.chartTarget_mem_nhds (K.subset_chartTarget b hn))).differentiableAt (by simp)
  · have hg : Tendsto (fun n => c.potential b (yn n)) l (𝓝 (c.potential b y)) :=
      (hA.continuousOn.continuousAt (DegreeHomotopyInvariance.chartTarget_mem_nhds hyU)).tendsto.comp hyn
    exact tendsto_of_norm_sub_le_inv_succ hl hg (hK.mono fun n hn => (norm_lt_and_norm_fderiv_lt_of_jetNormSq_lt (by positivity) (h.jet_sub_lt n b (yn n) hn).1).1.le)
  · have hg : Tendsto (fun n => fderiv ℝ (c.potential b) (yn n)) l (𝓝 (fderiv ℝ (c.potential b) y)) :=
      ((hA.continuousOn_fderiv_of_isOpen (DegreeHomotopyInvariance.isOpen_chartTarget b) (by simp)).continuousAt
        (DegreeHomotopyInvariance.chartTarget_mem_nhds hyU)).tendsto.comp hyn
    refine tendsto_of_norm_sub_le_inv_succ hl hg (hK.mono fun n hn => ?_)
    have hU := DegreeHomotopyInvariance.chartTarget_mem_nhds (K.subset_chartTarget b hn)
    have d1 := (((h.seq_isSmoothConfiguration n).isConnection.smooth b).contDiffAt hU).differentiableAt (by simp)
    have d2 := (hA.contDiffAt hU).differentiableAt (by simp)
    have e : fderiv ℝ ((cn n).potential b - c.potential b) (yn n) =
        fderiv ℝ ((cn n).potential b) (yn n) - fderiv ℝ (c.potential b) (yn n) := fderiv_sub d1 d2
    rw [← e]
    exact (norm_lt_and_norm_fderiv_lt_of_jetNormSq_lt (by positivity) (h.jet_sub_lt n b (yn n) hn).1).2.le

end MonopoleEquations.GaugeInvariantOpenDomain
