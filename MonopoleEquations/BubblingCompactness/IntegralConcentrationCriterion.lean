import MonopoleEquations.BubblingCompactness.IsolatingBumpFamily
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem fieldStrengthNormSq_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem fieldStrengthNormSq_eq_norm_fieldStrength_sq (D : LocalConfiguration r s V) (x : RealFourSpace) : D.fieldStrengthNormSq x = ‖fieldStrength D.frame D.potential x‖ ^ 2 := by
  simp only [LocalConfiguration.fieldStrengthNormSq, LocalConfiguration.fieldStrengthComponent, PiLp.norm_sq_eq_of_L2]

theorem boundedEnergyOnBall_mono_radius [Fact TendstoSmoothLocallyProperties] {ι : Type} {l : Filter ι} {D : ι → LocalConfiguration r s V} {z : RealFourSpace}
    {R R' : ℝ} {e' : Frame} {κ E : ℝ} (h : BoundedEnergyOnBall l D z R e' κ E) (hR' : 0 < R') (hRR : R' ≤ R) :
    BoundedEnergyOnBall l D z R' e' κ E := by
  have hsub : Metric.ball z R' ⊆ Metric.ball z R := ball_subset_ball hRR
  refine ⟨hR', ⟨isOpen_ball, h.frame_isSmoothOn.contDiffOn.mono hsub, fun x hx => h.frame_isSmoothOn.isInvertible x (hsub hx)⟩,
    (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace _ _ _ _).1 l h.tendsto_frame).2.2.2.2 _ hsub isOpen_ball, ?_⟩
  filter_upwards [h.eventually_isSmooth_and_bounded] with n ⟨hok, hκ, hI, hE⟩
  refine ⟨⟨⟨isOpen_ball, hok.frame_isSmoothOn.contDiffOn.mono hsub, fun x hx => hok.frame_isSmoothOn.isInvertible x (hsub hx)⟩,
    hok.potential_contDiffOn.mono hsub, hok.spinor_contDiffOn.mono hsub⟩, fun y hy => hκ y (hsub hy), hI.mono_set hsub, ?_⟩
  refine le_trans ?_ hE
  exact setIntegral_mono_set hI (ae_of_all _ fun x => fieldStrengthNormSq_nonneg _ x)
    (Eventually.of_forall hsub)

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem not_mem_concentrationSet_chart_of_integral_ball_le [Fact FieldEquationTransitionCovariance] [Fact AtlasPropertiesHold] {ι : Type} {l : Ultrafilter ι}
    {Bn : ι → LiftedPrincipalBundle P 𝒜} {M : ∀ n, CompatibleMetric (Bn n)} {c : ι → Configuration 𝒜 r s V}
    (hcfg : ∀ᶠ n in (l : Filter ι), (M n).IsSmoothConfiguration (c n)) (a b : Fin 𝒜.numCharts) {p : X}
    (hpa : p ∈ (𝒜.chart a).source) (hpb : p ∈ (𝒜.chart b).source)
    (h : ∀ ε > 0, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι),
      IntegrableOn ((M n).localConfiguration (c n) a).fieldStrengthNormSq (Metric.ball (𝒜.chart a p) ρ) ∧
        (∫ y in Metric.ball (𝒜.chart a p) ρ, ((M n).localConfiguration (c n) a).fieldStrengthNormSq y) ≤ ε) :
    𝒜.chart b p ∉ concentrationSet (l : Filter ι) (fun n => ((M n).localConfiguration (c n) b).fieldStrengthNormSq) (𝒜.chartTarget b) := by
  have hadm : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  refine not_mem_concentrationSet_of_lintegral_ball_le (fun n x => fieldStrengthNormSq_nonneg _ x) fun ε hε => ?_
  have hz : 𝒜.chart a p ∈ 𝒜.overlap a b := ⟨(𝒜.chart a).map_source hpa, by
    rw [mem_preimage, (𝒜.chart a).left_inv hpa]; exact hpb⟩
  have hfz : 𝒜.transition a b (𝒜.chart a p) = 𝒜.chart b p := by
    simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart a).left_inv hpa]
  have hfg : ∀ y ∈ 𝒜.overlap b a, 𝒜.transition a b (𝒜.transition b a y) = y := fun y hy => by
    rw [hadm.transition_transition b a b y hy, hadm.transition_self b y (hadm.overlap_subset b a hy)]
  have hgf : ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x := fun x hx => by
    rw [hadm.transition_transition a b a x hx, hadm.transition_self a x (hadm.overlap_subset a b hx)]
  obtain ⟨ρ₀, hρ₀, C, hC, htr⟩ := exists_lintegral_ball_image_le_mul (hadm.isOpen_overlap a b) (hadm.isOpen_overlap b a)
    (hadm.contDiffOn_transition a b) (hadm.contDiffOn_transition b a).continuousOn hfg hgf hz (hadm.transition_mem_overlap a b _ hz)
  obtain ⟨ρ, hρ, hn⟩ := h (ε / (C + 1)) (by positivity)
  obtain ⟨ρ', hρ', hρ'b⟩ := htr (min ρ ρ₀) ⟨lt_min hρ hρ₀, min_le_right _ _⟩
  refine ⟨ρ', hρ', ?_⟩
  filter_upwards [hn, hcfg] with n ⟨hI, hle⟩ hc
  have hinv : ∀ x ∈ 𝒜.overlap a b, ((M n).localConfiguration (c n) b).fieldStrengthNormSq (𝒜.transition a b x) = ((M n).localConfiguration (c n) a).fieldStrengthNormSq x := by
    intro x hx
    rw [fieldStrengthNormSq_eq_norm_fieldStrength_sq, fieldStrengthNormSq_eq_norm_fieldStrength_sq]
    simp only [CompatibleMetric.localConfiguration]
    rw [((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition ((M n).isTransition a b) (hc.isConnection.smooth b) (hc.isConnection.eq_transitionPotential a b) x
      hx).2.2.2.2.2.2]
  have key := hρ'b (fun x => ((M n).localConfiguration (c n) a).fieldStrengthNormSq x) (fun y => ((M n).localConfiguration (c n) b).fieldStrengthNormSq y) hinv
  rw [hfz] at key
  refine key.trans ?_
  calc ENNReal.ofReal C * ∫⁻ x in Metric.ball (𝒜.chart a p) (min ρ ρ₀),
        ENNReal.ofReal (((M n).localConfiguration (c n) a).fieldStrengthNormSq x)
      ≤ ENNReal.ofReal C * ∫⁻ x in Metric.ball (𝒜.chart a p) ρ,
        ENNReal.ofReal (((M n).localConfiguration (c n) a).fieldStrengthNormSq x) := by
        gcongr
        exact min_le_left _ _
    _ = ENNReal.ofReal C * ENNReal.ofReal (∫ x in Metric.ball (𝒜.chart a p) ρ,
        ((M n).localConfiguration (c n) a).fieldStrengthNormSq x) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => fieldStrengthNormSq_nonneg _ x)]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / (C + 1)) := by gcongr
    _ = ENNReal.ofReal (C * (ε / (C + 1))) := (ENNReal.ofReal_mul hC).symm
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end PointMassDecomposition
end MonopoleEquations
