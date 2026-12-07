import MonopoleEquations.ThinTubeGluing.PushforwardConvexCombination
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PushforwardConvexCombination

theorem deckLattice_area_pos [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (hL L).1

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)

theorem exists_isPushforward_convex_combination [Fact TubeChartPushforwardExists] [Fact PushforwardIntegralSqBound] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartRadiusProperties] [Fact RightHandSideProperties] [Fact TubeChartPullbackViaAnyLift] [Fact FrameChangeActionProperties]
    [Fact BranchedCoverMetricProperties] [Fact CoverCoordinateDeckProperties] (hD : B.HasDiagonalTransitions)
    (R₁ R₂ ρ₁ θ θ₀ R : ℝ) (Ne w : ℂ → MatterSpace → EquationSpace) (h1 : 1 ≤ R₁) (h2 : R₂ ≤ R - 1) (h3 : R ≤ ρ₁) (h4 : R₁ ≤ ρ₁)
    (h5 : ρ₁ + 1 ≤ 1 / θ) (h6 : 1 / θ < ρ) (h7 : 0 ≤ θ₀) (h8 : θ₀ ≤ 1 / 2) (hNe : AnnularEquivariantPerturbation R₁ R₂ Ne)
    (hw : AnnularEquivariantPerturbation ρ₁ (ρ₁ + 1) w) (hbe : JetBoundedBy 12 (fun _ => θ₀) Ne) (hbw : JetBoundedBy 12 (fun _ => θ₀) w)
    (hvol : θ₀ ^ 2 * (∫ u in {u : ℂ | ‖threeHalvesPow u‖ ≤ R₂}, branchedCoverMetric.volumeDensity u) ≤ 1 / 4)
    (hom : ∃ om : ℂ → ℝ, Continuous om ∧ JetBoundedBy 0 om w ∧
      ∫ u in {u : ℂ | ρ₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ ρ₁ + 1}, om (threeHalvesPow u) ^ 2 * branchedCoverMetric.volumeDensity u ≤ 1 / 4)
    (Xe : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hXe : T.IsPushforward R₁ R₂ Ne Xe) : ∃ Xw, T.IsPushforward ρ₁ (ρ₁ + 1) w Xw ∧
    (∀ N₀, IsEquivariantPointwisePerturbation B (fun _ => N₀) → IsEquivariantPointwisePerturbation B fun t => N₀ + t • Xw) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.IsPushforward R₁ (ρ₁ + 1) (s • Ne + t • w) (s • Xe + t • Xw) ∧ JetBoundedBy 12 (fun _ => 2) (s • Ne + t • w) ∧
      T.IsAdmissiblePerturbation 4 θ (s • Xe + t • Xw) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, ∀ v, ‖fderiv ℝ ((s • Xe + t • Xw) a x) v‖ ≤ θ₀ := by
  have hρ1 : 1 ≤ ρ₁ := h1.trans h4
  have hρ2 : ρ₁ + 1 < ρ := h5.trans_lt h6
  obtain ⟨Xw, hXwN, hXwpt, hXwpull, hXw⟩ :=
    ((Fact.out : TubeChartPushforwardExists) X 𝒜 B S.metric Ω L ρ T hD).2.2.2 ρ₁ (ρ₁ + 1) w hρ1 hρ2 hw
  have hPw : T.IsPushforward ρ₁ (ρ₁ + 1) w Xw := ⟨⟨hρ1, hρ2⟩, hw, hXwpt, hXwpull, fun a y hy v => (hXw a y hy v).1⟩
  have hbw1 : JetBoundedBy 1 (fun _ => θ₀) w := fun z v j hj => hbw z v j (hj.trans (by norm_num))
  have hbe0 : JetBoundedBy 0 (fun _ => θ₀) Ne := fun z v j hj => hbe z v j (hj.trans (by norm_num))
  have hXwb : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖Xw a y v‖ ≤ θ₀ ∧ ‖fderiv ℝ (Xw a y) v‖ ≤ θ₀ :=
    fun a y hy v => (hXw a y hy v).2 (fun _ => θ₀) (fun _ => h7) hbw1
  have hXeb : ∀ a, ∀ y ∈ 𝒜.chartTarget a, ∀ v, ‖Xe a y v‖ ≤ θ₀ := norm_le_of_isPushforward_of_jetBoundedBy T hD hXe hbe0 h7
  have hQ := (Fact.out : RightHandSideProperties)
  have hNe' : AnnularEquivariantPerturbation R₁ (ρ₁ + 1) Ne := hQ.2.1 R₁ R₂ R₁ (ρ₁ + 1) Ne le_rfl (by linarith) hNe
  have hw' : AnnularEquivariantPerturbation R₁ (ρ₁ + 1) w := hQ.2.1 ρ₁ (ρ₁ + 1) R₁ (ρ₁ + 1) w h4 le_rfl hw
  have hO := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hD
  refine ⟨Xw, hPw, hXwN, fun s hs t ht => ⟨?_, ?_, ?_, ?_⟩⟩
  · have htw := (hQ.1 R₁ (ρ₁ + 1) w h1 hw').2.2.2.2.2.2.2 (t - 1) w hw'
    have hsw := (hQ.1 R₁ (ρ₁ + 1) Ne h1 hNe').2.2.2.2.2.2.2 s _ htw.1
    have ew : t • w = (t - 1) • w + w := by
      funext z v; simp [sub_smul]
    have eX : t • Xw = (t - 1) • Xw + Xw := by
      funext a y v; simp [sub_smul]
    refine ⟨⟨h1, hρ2⟩, ew ▸ hsw.1, isEquivariantPointwisePerturbation_smul_add_smul hXe.isEquivariantPointwise hPw.isEquivariantPointwise s t, fun x hx => ?_, fun a y hy v hv => ?_⟩
    · rw [ew, eX, hO.2.2.1, hO.2.2.1, hsw.2, htw.2]
      simp only [Pi.add_apply, Pi.smul_apply, hXe.pullback_eq x hx, hPw.pullback_eq x hx]
    · simp only [Pi.add_apply, Pi.smul_apply]
      have z1 : Xe a y v = 0 := by
        apply hXe.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v
        rcases hv with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (by linarith))
      have z2 : Xw a y v = 0 := by
        apply hPw.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v
        rcases hv with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr h)
      rw [z1, z2, smul_zero, smul_zero, add_zero]
  · intro z v j hj
    have hj' : ((j : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hfj : ContDiffAt ℝ j (fun p : ℂ × MatterSpace => Ne p.1 p.2) (z, v) := (hNe.contDiff.of_le hj').contDiffAt
    have hgj : ContDiffAt ℝ j (fun p : ℂ × MatterSpace => w p.1 p.2) (z, v) := (hw.contDiff.of_le hj').contDiffAt
    have hfj' : ContDiffAt ℝ j (s • fun p : ℂ × MatterSpace => Ne p.1 p.2) (z, v) := hfj.const_smul s
    have hgj' : ContDiffAt ℝ j (t • fun p : ℂ × MatterSpace => w p.1 p.2) (z, v) := hgj.const_smul t
    have e : (fun p : ℂ × MatterSpace => (s • Ne + t • w) p.1 p.2) =
        (s • fun p : ℂ × MatterSpace => Ne p.1 p.2) + (t • fun p : ℂ × MatterSpace => w p.1 p.2) := rfl
    rw [e, iteratedFDeriv_add_apply hfj' hgj', iteratedFDeriv_const_smul_apply hfj,
      iteratedFDeriv_const_smul_apply hgj]
    have b1 : ‖iteratedFDeriv ℝ j (fun p : ℂ × MatterSpace => Ne p.1 p.2) (z, v)‖ ≤ θ₀ := hbe z v j hj
    have b2 : ‖iteratedFDeriv ℝ j (fun p : ℂ × MatterSpace => w p.1 p.2) (z, v)‖ ≤ θ₀ := hbw z v j hj
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
    have := mul_le_mul hs.2 b1 (norm_nonneg _) zero_le_one
    have := mul_le_mul ht.2 b2 (norm_nonneg _) zero_le_one
    show _ ≤ (2 : ℝ)
    linarith
  · refine ⟨fun a y hy v hv => ?_, fun a y hy v => ?_, ?_⟩
    · have z1 : Xe a y v = 0 := by
        apply hXe.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v
        rcases hv with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
      have z2 : Xw a y v = 0 := by
        apply hPw.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a y hy v
        rcases hv with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (by linarith))
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [z1, z2, smul_zero, smul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
      have := mul_le_mul hs.2 (hXeb a y hy v) (norm_nonneg _) zero_le_one
      have := mul_le_mul ht.2 (hXwb a y hy v).1 (norm_nonneg _) zero_le_one
      linarith
    · obtain ⟨oe, hoe, hoeb, hoei⟩ :=
        (Fact.out : PushforwardIntegralSqBound) X 𝒜 B S Ω L ρ T hD R₁ R₂ Ne Xe hXe (fun _ => θ₀) continuous_const hbe0
      obtain ⟨om, homc, homZ, homI⟩ := hom
      obtain ⟨ow, how, howb, howi⟩ := (Fact.out : PushforwardIntegralSqBound) X 𝒜 B S Ω L ρ T hD ρ₁ (ρ₁ + 1) w Xw hPw om homc homZ
      refine ⟨fun p => |oe p| + |ow p|, hoe.abs.add how.abs, ?_, fun a y hy v _ => ?_⟩
      · show ∫ p, (|oe p| + |ow p|) ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure ≤ L.area
        have hA := deckLattice_area_pos L
        have hIe : ∫ u in {u : ℂ | R₁ ≤ ‖threeHalvesPow u‖ ∧ ‖threeHalvesPow u‖ ≤ R₂}, θ₀ ^ 2 * branchedCoverMetric.volumeDensity u ≤ 1 / 4 := by
          rw [integral_const_mul]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg θ₀)) hvol
          exact setIntegral_mono_set (integrableOn_volumeDensity_norm_threeHalvesPow_le R₂) (ae_of_all _ fun u => volumeDensity_nonneg u)
            (ae_of_all _ fun u hu => hu.2)
        have hEe : ∫ p, oe p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure ≤ L.area * (1 / 4) :=
          hoei.trans (mul_le_mul_of_nonneg_left hIe hA.le)
        have hEw : ∫ p, ow p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure ≤ L.area * (1 / 4) :=
          howi.trans (mul_le_mul_of_nonneg_left homI hA.le)
        by_cases hint : Integrable (fun p => (|oe p| + |ow p|) ^ 2) S.metric.frameGeometry.frameVolumeMeasure
        · have mE : Integrable (fun p => oe p ^ 2) S.metric.frameGeometry.frameVolumeMeasure :=
            hint.mono (hoe.pow 2).aestronglyMeasurable (ae_of_all _ fun p => by
              simp only [Real.norm_eq_abs]
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
              nlinarith [abs_nonneg (oe p), abs_nonneg (ow p), sq_abs (oe p)])
          have mW : Integrable (fun p => ow p ^ 2) S.metric.frameGeometry.frameVolumeMeasure :=
            hint.mono (how.pow 2).aestronglyMeasurable (ae_of_all _ fun p => by
              simp only [Real.norm_eq_abs]
              rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
              nlinarith [abs_nonneg (oe p), abs_nonneg (ow p), sq_abs (ow p)])
          calc ∫ p, (|oe p| + |ow p|) ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure ≤ ∫ p, (2 * oe p ^ 2 + 2 * ow p ^ 2) ∂S.metric.frameGeometry.frameVolumeMeasure :=
                integral_mono hint ((mE.const_mul 2).add (mW.const_mul 2)) (fun p => abs_add_abs_sq_le _ _)
            _ = 2 * ∫ p, oe p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure + 2 * ∫ p, ow p ^ 2 ∂S.metric.frameGeometry.frameVolumeMeasure := by
                rw [integral_add (mE.const_mul 2) (mW.const_mul 2), integral_const_mul, integral_const_mul]
            _ ≤ L.area := by linarith
        · rw [integral_undef hint]; exact hA.le
      · simp only [Pi.add_apply, Pi.smul_apply]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
        have e1 := hoeb a y hy v
        have e2 := howb a y hy v
        have := le_abs_self (oe ((𝒜.chart a).symm y))
        have := le_abs_self (ow ((𝒜.chart a).symm y))
        nlinarith [norm_nonneg (Xe a y v), norm_nonneg (Xw a y v), hs.2, ht.2, hs.1, ht.1]
  · intro a x hx v
    have hx2 : R - 1 < T.radius ((𝒜.chart a).symm x) := hx.2
    have z1 : ∀ v', Xe a x v' = 0 := fun v' => hXe.eq_zero_of_ten_le_norm_or_radius_not_mem_Ioo a x hx.1 v' (Or.inr (Or.inr (by linarith)))
    have e : (s • Xe + t • Xw) a x = t • Xw a x := by funext v'; simp [z1 v']
    rw [e, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.1]
    have := (hXwb a x hx.1 v).2
    nlinarith [norm_nonneg (fderiv ℝ (Xw a x) v), ht.2]
end
end PushforwardConvexCombination

theorem pushforwardExtension_holds [Fact TubeChartPushforwardExists] [Fact PushforwardIntegralSqBound] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartRadiusProperties] [Fact RightHandSideProperties] [Fact TubeChartPullbackViaAnyLift]
    [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] [Fact CoverCoordinateDeckProperties] : ExistsPushforwardPerturbation := by
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hD
  exact PushforwardConvexCombination.exists_isPushforward_convex_combination T hD

instance instFactExistsPushforwardPerturbation
    [Fact TubeChartPushforwardExists] [Fact PushforwardIntegralSqBound] [Fact TubeChartPullbackOperatorProperties] [Fact TubeChartRadiusProperties] [Fact RightHandSideProperties] [Fact TubeChartPullbackViaAnyLift]
    [Fact FrameChangeActionProperties] [Fact BranchedCoverMetricProperties] [Fact CoverCoordinateDeckProperties] : Fact ExistsPushforwardPerturbation := ⟨pushforwardExtension_holds⟩

end MonopoleEquations
