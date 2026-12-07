import MonopoleEquations.NeckSplicingLimits.InsideChartConcentration
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration

section
variable {ι J : Type} [Fintype J] [DecidableEq J] {l : Ultrafilter ι} {par : J → Option J}
  {att base : J → RealFourSpace} {z : J → ι → RealFourSpace} {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace}
  {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ} {v₀ : J} {y : ι → RealFourSpace}
  {μ : ι → ℝ} {M : ι → RealFourSpace →L[ℝ] RealFourSpace} {M₀ : RealFourSpace →L[ℝ] RealFourSpace}
  (hT : AffineChartForest (l : Filter ι) par att base z lam L L₀)
  (hA : ForestDensityProfiles (l : Filter ι) par att base z lam L u u')
  (hS : ShrinkingAffineChart (l : Filter ι) y μ M (base v₀) M₀)
include hT hA hS

lemma concentratesNear_of_forall_child (hB : SubtreeMassConcentration)
    (hfar : ∀ v, IsDescendant par v v₀ →
      Tendsto (fun n => |Real.log (μ n / lam v n)| + ‖y n - z v n‖ / lam v n) l atTop)
    (v : J) (hv : IsDescendant par v v₀)
    (h1 : Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0))
    (h2 : Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0))
    (IH : ∀ c, par c = some v → Tendsto (fun n => μ n / parentScale par lam c n) l (𝓝 0) →
      Tendsto (fun n => ‖y n - z c n‖ / parentScale par lam c n) l (𝓝 0) → ConcentratesNear l (u v₀) y μ) :
    ConcentratesNear l (u v₀) y μ := by
  have hl := (hT.shrinkingAffineChart v).scale_pos
  have hμ := hS.scale_pos
  have hsw : ∀ n, ‖y n - z v n‖ / lam v n = ‖y n - z v n‖ / μ n * (μ n / lam v n) := fun n => by
    field_simp [(hl n).ne', (hμ n).ne']
  by_cases hin : Tendsto (fun n => μ n / lam v n) l (𝓝 0)
  · rcases eventually_le_or_tendsto_atTop l (fun n => ‖y n - z v n‖ / lam v n) with ⟨C, hC⟩ | hs
    · exact concentratesNear_of_inside_chart hT hA hS v hv hin C hC IH
    · rcases eventually_le_or_tendsto_atTop l (fun n => ‖y n - z v n‖ / μ n) with ⟨C', hC'⟩ | hw
      · refine concentratesNear_of_bounded_dist_small_scale hT hA hS hB v hv h1 h2 ?_ C' hC'
        have hup : Tendsto (fun n => C' / (‖y n - z v n‖ / lam v n)) l (𝓝 0) :=
          tendsto_const_nhds.div_atTop hs
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun n => div_nonneg (hl n).le (hμ n).le) ?_
        filter_upwards [hC', hs.eventually_gt_atTop 0] with n hn hpos
        rw [le_div_iff₀ hpos]
        calc lam v n / μ n * (‖y n - z v n‖ / lam v n) = ‖y n - z v n‖ / μ n := by
              field_simp [(hl n).ne', (hμ n).ne']
          _ ≤ C' := hn
      · exact concentratesNear_of_neck_region hT hA hS v hv h1 h2 hs hw
  · rcases tendsto_zero_or_eventually_le_abs l (fun n => μ n / lam v n) with h0 | ⟨κ, hκ, hκt⟩
    · exact absurd h0 hin
    · have hκt' : ∀ᶠ n in (l : Filter ι), κ ≤ μ n / lam v n := hκt.mono fun n hn => by
        rwa [abs_of_pos (div_pos (hμ n) (hl n))] at hn
      rcases eventually_le_or_tendsto_atTop l (fun n => ‖y n - z v n‖ / μ n) with ⟨C', hC'⟩ | hw
      · refine concentratesNear_of_bounded_dist_small_scale hT hA hS hB v hv h1 h2 ?_ C' hC'
        rcases tendsto_zero_or_eventually_le_abs l (fun n => lam v n / μ n) with hq | ⟨κ', hκ', hq⟩
        · exact hq
        · exfalso
          have hq' : ∀ᶠ n in (l : Filter ι), μ n / lam v n ≤ 1 / κ' := hq.mono fun n hn => by
            rw [abs_of_pos (div_pos (hl n) (hμ n))] at hn
            rw [div_le_div_iff₀ (hl n) hκ', one_mul]
            rw [le_div_iff₀ (hμ n)] at hn
            linarith
          set Bd : ℝ := |Real.log κ| + |Real.log κ'| + max C' 0 * (1 / κ') with hBd
          have hbig := (tendsto_atTop.1 (hfar v hv)) (Bd + 1)
          obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hbig.and (hκt'.and (hq'.and hC'))).exists
          have ht0 : 0 < μ n / lam v n := div_pos (hμ n) (hl n)
          have lg1 : Real.log κ ≤ Real.log (μ n / lam v n) := Real.log_le_log hκ hn2
          have lg2 : Real.log (μ n / lam v n) ≤ Real.log (1 / κ') := Real.log_le_log ht0 hn3
          rw [one_div, Real.log_inv] at lg2
          have habs : |Real.log (μ n / lam v n)| ≤ |Real.log κ| + |Real.log κ'| := by
            rw [abs_le]; constructor
            · linarith [neg_abs_le (Real.log κ), abs_nonneg (Real.log κ')]
            · linarith [neg_abs_le (Real.log κ'), abs_nonneg (Real.log κ)]
          have hs' : ‖y n - z v n‖ / lam v n ≤ max C' 0 * (1 / κ') := by
            rw [hsw]
            exact mul_le_mul (hn4.trans (le_max_left _ _)) hn3 ht0.le (le_max_right _ _)
          linarith
      · have hs : Tendsto (fun n => ‖y n - z v n‖ / lam v n) l atTop := by
          refine tendsto_atTop_mono' _ ?_ (hw.const_mul_atTop hκ)
          filter_upwards [hκt'] with n hn
          rw [hsw, mul_comm κ]
          exact mul_le_mul_of_nonneg_left hn (div_nonneg (norm_nonneg _) (hμ n).le)
        exact concentratesNear_of_neck_region hT hA hS v hv h1 h2 hs hw

lemma concentratesNear_of_isDescendant (hB : SubtreeMassConcentration)
    (hfar : ∀ v, IsDescendant par v v₀ →
      Tendsto (fun n => |Real.log (μ n / lam v n)| + ‖y n - z v n‖ / lam v n) l atTop) :
    ∀ v, IsDescendant par v v₀ → Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0) →
      Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0) → ConcentratesNear l (u v₀) y μ := by
  obtain ⟨d, hd⟩ := hT.exists_depth_lt_of_parent
  set D := Finset.univ.sup d
  have hD : ∀ v, d v ≤ D := fun v => Finset.le_sup (Finset.mem_univ v)
  suffices H : ∀ k : ℕ, ∀ v, D - d v ≤ k → IsDescendant par v v₀ →
      Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0) →
      Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0) → ConcentratesNear l (u v₀) y μ from
    fun v => H _ v le_rfl
  intro k
  induction k with
  | zero =>
    intro v hk hv h1 h2
    refine concentratesNear_of_forall_child hT hA hS hB hfar v hv h1 h2 fun c hc _ _ => ?_
    have := hd c v hc
    have := hD c
    omega
  | succ k ih =>
    intro v hk hv h1 h2
    refine concentratesNear_of_forall_child hT hA hS hB hfar v hv h1 h2 fun c hc h1' h2' => ?_
    have := hd c v hc
    have := hD c
    exact ih c (by omega) (Relation.ReflTransGen.head hc hv) h1' h2'

end

end BubbleTreeConcentration

theorem farChartSingleAtom_holds [Fact SubtreeMassConcentration] : FarChartSingleAtom := by
  intro ι J _ _ l par att base z lam L L₀ hT u u' hA v₀ hv₀ y μ M M₀ hS hfar
  apply BubbleTreeConcentration.exists_tendsto_integral_affineRescale (l : Filter ι) (u v₀) y μ M (base v₀) M₀ hS
  refine BubbleTreeConcentration.concentratesNear_of_isDescendant hT hA hS (Fact.out : SubtreeMassConcentration) hfar v₀ Relation.ReflTransGen.refl ?_ ?_
  · simpa [parentScale, hv₀] using hS.tendsto_scale_zero
  · have := (hS.tendsto_center.sub (hT.shrinkingAffineChart v₀).tendsto_center).norm
    simpa [parentScale, hv₀] using this

instance instFactFarChartSingleAtom [Fact SubtreeMassConcentration] : Fact FarChartSingleAtom := ⟨farChartSingleAtom_holds⟩

end MonopoleEquations
