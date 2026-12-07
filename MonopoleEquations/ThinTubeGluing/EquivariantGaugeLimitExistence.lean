import MonopoleEquations.ThinTubeGluing.GeometricDecaySequence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquivariantGaugeLimit

theorem norm_fst_le_norm_field (w : FieldSpace) : ‖w.fst‖ ≤ ‖w‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 w
  nlinarith [norm_nonneg w.fst, norm_nonneg w.snd, norm_nonneg w, sq_nonneg ‖w.snd‖]

theorem exists_gauge_eq_of_tendsto_mixedIntegralJetNormSq_zero [Fact GaugeTransformLimitRegularity] [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [Fact EquivariantJetBoxComparison] [Fact CoverCoordinateDeckProperties] [Fact FlatPointwiseJetBound]
    [Fact LocalJetEstimates] {y : Fin 4 → ℝ} {δ R θ : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {ρ : ℝ}
    {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace}
    (hR : 0 ≤ R) (hθ : θ ≤ 1 / 10) (hyY : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) (hRef : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c)
    (hPP : IsUnitaryPerturbedZero y δ R L ρ e N c v) (G : ℕ → RealFourSpace → GaugeAmbientAlgebra 2 2) (hG : ∀ n, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) (G n))
    (hGt : Tendsto (fun n => mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e (G n) (c + v) - c)) atTop (𝓝 0)) :
    ∃ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g ∧ ∀ x ∈ tube (R + 3), fieldGaugeTransform e g (c + v) x = c x := by
  obtain ⟨-, -, -, hsRc, -, -, -, -, -, -, hTT, -, -, -, -, hLatt, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  set vn : ℕ → RealFourSpace → FieldSpace := fun n => fieldGaugeTransform e (G n) (c + v) - c with hvn
  set Nf : ℕ → ℝ := fun n => mixedIntegralJetNormSq (box 1 (R + 3)) 8 (vn n) with hNf
  have hGP := fun n => fieldGaugeTransform_sub_perturbation_properties hR hyY hRef hPP (G n) (hG n)
  have hTTρ : ∀ r, r ≤ R + 6 → tube r ⊆ tube ρ := fun r hr x hx => show threeHalvesRadius x < ρ by
    have : threeHalvesRadius x < r := hx
    linarith [hRef.add_six_lt_radius]
  have hv0 : ∀ x ∈ tube ρ, R + 2 ≤ threeHalvesRadius x → threeHalvesRadius x < R + 3 → v x = 0 := by
    intro x hx hx1 hx2
    obtain ⟨C, -, hC⟩ := exists_norm_sq_le_mul_mixedIntegralJetNormSq hθ hyY hRef ((threeHalvesRadius x + (R + 3)) / 2) (by linarith)
    have hb : ∀ n, ‖v x‖ ^ 2 ≤ C * Nf n := by
      intro n
      obtain ⟨hsm, hEX, hjet, -⟩ := hGP n
      have := congrArg (fun m => m (fun _ => (0:RealFourSpace))) (hjet x hx hx1 0)
      simp only [iteratedFDeriv_zero_apply] at this
      rw [← this]
      exact hC _ hsm hEX x (show threeHalvesRadius x < (threeHalvesRadius x + (R + 3)) / 2 by linarith)
    have hlim : Tendsto (fun n => C * Nf n) atTop (𝓝 0) := by simpa using hGt.const_mul C
    have h0 : ‖v x‖ ^ 2 ≤ 0 := ge_of_tendsto' hlim hb
    have : ‖v x‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h0 (sq_nonneg _))
    exact norm_eq_zero.mp this
  have hUo : IsOpen (tube (R + 5 / 2)) := (hTT _).1
  have hUT : tube (R + 5 / 2) ⊆ tube ρ := hTTρ _ (by linarith)
  obtain ⟨C, -, hC⟩ := exists_norm_sq_le_mul_mixedIntegralJetNormSq hθ hyY hRef (R + 5 / 2) (by linarith)
  have hsmall := eventually_norm_lt_of_tendsto_zero vn Nf atTop (tube (R + 5 / 2)) C
    (fun n x hx => hC _ (hGP n).1 (hGP n).2.1 x hx) hGt
  have hga : ∀ n x, fieldGaugeTransform e (G n) (c + v) x = c x + vn n x := fun n x => by simp [hvn]
  have hunif : TendstoUniformlyOn (fun n => gaugeTransform e (G n) (potentialPart (c + v))) (potentialPart c) atTop (tube (R + 5 / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hsmall ε hε] with n hn x hx
    have e1 : gaugeTransform e (G n) (potentialPart (c + v)) x = potentialPart c x + (vn n x).fst := by
      have := congrArg (fun w : FieldSpace => w.fst) (hga n x)
      simpa [fieldGaugeTransform, potentialPart] using this
    rw [dist_eq_norm, e1]
    have h3 : ‖(vn n x).fst‖ < ε := (norm_fst_le_norm_field _).trans_lt (hn x hx)
    simpa using h3
  have heU : e.IsSmoothOn (tube (R + 5 / 2)) :=
    ⟨hUo, hRef.frame_isSmoothOn.contDiffOn.mono hUT, fun x hx => hRef.frame_isSmoothOn.isInvertible x (hUT hx)⟩
  have hcv : ContDiffOn ℝ ∞ (c + v) (tube ρ) := hPP.solvesOn_add.1
  obtain ⟨φ, hh, hφ, hhU, hhA, hconv⟩ := (Fact.out : GaugeTransformLimitRegularity) 2 2 (tube (R + 5 / 2)) e (potentialPart (c + v)) (potentialPart c) G
    heU ((contDiffOn_potentialPart hcv).mono hUT) ((contDiffOn_potentialPart hRef.solvesOn.1).mono hUT)
    (fun n => ⟨(hG n).isSmoothUnitaryOn.contDiffOn.mono hUT, fun x hx => (hG n).isSmoothUnitaryOn.mem_unitary x (hUT hx)⟩) hunif
  have hT : ∀ x ∈ tube (R + 5 / 2), Tendsto (fun n => G (φ n) x) atTop (𝓝 (hh x)) :=
    fun x hx => hconv.tendsto_at hx
  have hsR : ∀ x, threeHalvesRadius (L.screwMotion x) = threeHalvesRadius x ∧ threeHalvesRadius (L.translation x) = threeHalvesRadius x := by
    obtain ⟨-, -, -, -, hs, -⟩ := hLatt L
    exact fun x => ⟨(hs 1 0 x).1, (hs 0 1 x).1⟩
  have hh1 : ∀ x ∈ tube (R + 5 / 2), R + 2 ≤ threeHalvesRadius x → hh x = 1 := fun x hx hxR =>
    tendsto_nhds_unique (hT x hx)
      (tendsto_const_nhds.congr fun n => ((hG (φ n)).eq_one_of_le_threeHalvesRadius x (hUT hx) hxR).symm)
  have hheq : ∀ x ∈ tube (R + 5 / 2), hh x * typeIsotropy y = typeIsotropy y * hh (L.screwMotion x) ∧ hh x = hh (L.translation x) := by
    intro x hx
    have hz : L.screwMotion x ∈ tube (R + 5 / 2) := show threeHalvesRadius (L.screwMotion x) < R + 5 / 2 by rw [(hsR x).1]; exact hx
    have hm : L.translation x ∈ tube (R + 5 / 2) := show threeHalvesRadius (L.translation x) < R + 5 / 2 by rw [(hsR x).2]; exact hx
    refine ⟨tendsto_nhds_unique ((hT x hx).mul_const _)
        (((hT _ hz).const_mul (typeIsotropy y)).congr fun n => ((hG (φ n)).equivariant x (hUT hx)).1.symm),
      tendsto_nhds_unique (hT x hx) ((hT _ hm).congr fun n => ((hG (φ n)).equivariant x (hUT hx)).2.symm)⟩
  have hvn0 : ∀ x ∈ tube (R + 5 / 2), Tendsto (fun n => vn n x) atTop (𝓝 0) := fun x hx =>
    Metric.tendsto_nhds.mpr fun ε hε => (hsmall ε hε).mono fun n hn => by
      simpa [dist_eq_norm] using hn x hx
  have hhsp : ∀ x ∈ tube (R + 5 / 2), bifundamentalDoubletFirstRep.groupAction (hh x) ((c + v) x).snd = (c x).snd := by
    intro x hx
    have t1 : Tendsto (fun n => bifundamentalDoubletFirstRep.groupAction (G (φ n) x) ((c + v) x).snd) atTop
        (𝓝 (bifundamentalDoubletFirstRep.groupAction (hh x) ((c + v) x).snd)) :=
      ((ContinuousLinearMap.apply ℝ MatterSpace ((c + v) x).snd).continuous.tendsto _).comp
        ((hV.contDiff_groupAction.continuous.tendsto _).comp (hT x hx))
    have t3 := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (c x).snd) atTop (𝓝 (c x).snd)).add
      (((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).continuous.tendsto 0).comp ((hvn0 x hx).comp hφ.tendsto_atTop))
    rw [map_zero, add_zero] at t3
    refine tendsto_nhds_unique t1 (t3.congr fun n => ?_)
    have := congrArg (fun w : FieldSpace => w.snd) (hga (φ n) x)
    simp only [Function.comp_apply]
    simpa [fieldGaugeTransform, orthogonalSumSnd] using this.symm
  let gf : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun x => if threeHalvesRadius x < R + 9 / 4 then hh x else 1
  have hO1 : IsOpen {w : RealFourSpace | R + 2 < threeHalvesRadius w} := isOpen_lt continuous_const hsRc
  have hO2 : IsOpen (tube (R + 9 / 4)) := (hTT _).1
  have hO2U : tube (R + 9 / 4) ⊆ tube (R + 5 / 2) := fun w hw =>
    show threeHalvesRadius w < R + 5 / 2 from lt_trans hw (by linarith)
  have hgfh : ∀ w, threeHalvesRadius w < R + 9 / 4 → gf w = hh w := fun w hw => if_pos hw
  have hgf1 : ∀ w, R + 2 < threeHalvesRadius w → gf w = 1 := by
    intro w hw
    by_cases hw' : threeHalvesRadius w < R + 9 / 4
    · rw [hgfh w hw']; exact hh1 w (hO2U hw') hw.le
    · exact if_neg hw'
  have hGEq : IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) gf := by
    refine ⟨⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_,
      fun x hx hxR => ?_⟩
    · by_cases hx' : threeHalvesRadius x < R + 9 / 4
      · exact ⟨_, hO2, hx', ((hhU.contDiffOn.mono hO2U).mono inter_subset_right).congr
          fun w hw => hgfh w hw.2⟩
      · exact ⟨_, hO1, show R + 2 < threeHalvesRadius x by linarith [not_lt.mp hx'],
          (contDiffOn_const (c := (1 : GaugeAmbientAlgebra 2 2))).congr fun w hw => hgf1 w hw.2⟩
    · by_cases hx' : threeHalvesRadius x < R + 9 / 4
      · rw [hgfh x hx']; exact hhU.mem_unitary x (hO2U hx')
      · rw [show gf x = 1 from if_neg hx']; exact one_mem _
    · by_cases hx' : threeHalvesRadius x < R + 9 / 4
      · have hz : threeHalvesRadius (L.screwMotion x) < R + 9 / 4 := by rw [(hsR x).1]; exact hx'
        have hm : threeHalvesRadius (L.translation x) < R + 9 / 4 := by rw [(hsR x).2]; exact hx'
        rw [hgfh x hx', hgfh _ hz, hgfh _ hm]
        exact hheq x (hO2U hx')
      · have hz : ¬ threeHalvesRadius (L.screwMotion x) < R + 9 / 4 := by rw [(hsR x).1]; exact hx'
        have hm : ¬ threeHalvesRadius (L.translation x) < R + 9 / 4 := by rw [(hsR x).2]; exact hx'
        rw [show gf x = 1 from if_neg hx', show gf (L.screwMotion x) = 1 from if_neg hz,
          show gf (L.translation x) = 1 from if_neg hm]
        simp
    · by_cases hx' : threeHalvesRadius x < R + 9 / 4
      · rw [hgfh x hx']; exact hh1 x (hO2U hx') hxR
      · exact if_neg hx'
  refine ⟨gf, hGEq, fun x hx => ?_⟩
  have hx3 : threeHalvesRadius x < R + 3 := hx
  have hxρ : x ∈ tube ρ := hTTρ _ (by linarith) hx
  by_cases hx' : threeHalvesRadius x < R + 9 / 4
  · have hev : gf =ᶠ[𝓝 x] hh := by
      filter_upwards [hO2.mem_nhds hx'] with w hw using hgfh w hw
    rw [fieldGaugeTransform_congr_of_eventuallyEq e gf hh _ x hev]
    have hxU := hO2U hx'
    have e1 : gaugeTransform e hh (potentialPart (c + v)) x = potentialPart c x := hhA hxU
    show WithLp.toLp 2 (gaugeTransform e hh (potentialPart (c + v)) x, bifundamentalDoubletFirstRep.groupAction (hh x) ((c + v) x).snd) = c x
    rw [e1, hhsp x hxU]
    rfl
  · have hxR : R + 2 < threeHalvesRadius x := by linarith [not_lt.mp hx']
    have hev : gf =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hO1.mem_nhds hxR] with w hw using hgf1 w hw
    rw [fieldGaugeTransform_congr_of_eventuallyEq e gf _ _ x hev, (hGP 0).2.2.2.2.2 hxρ]
    simp [hv0 x hxρ hxR.le hx3]

end EquivariantGaugeLimit
end MonopoleEquations
