import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace UltralimitMonotonicity

theorem eventually_hyperfilter_of_eventually_atTop {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ n in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), P n :=
  hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact h)

theorem mem_box_of_le {a J J' : ℝ} (hJ : J' ≤ J) {x : RealFourSpace} (hx : x ∈ box a J') : x ∈ box a J :=
  ⟨hx.1, hx.2.1, hx.2.2.trans hJ⟩

theorem close_of_le {k k' : ℕ} {θ θ' J J' : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame}
    {N : RealFourSpace → MatterSpace → EquationSpace} (h : IsCloseToModel k θ J N₀ L e N) (hk : k' ≤ k) (hθ : θ ≤ θ') (hJ : J' ≤ J) :
    IsCloseToModel k' θ' J' N₀ L e N :=
  ⟨h.mesh_le.trans hθ, fun x hx j hj => (h.norm_iteratedFDeriv_frame_sub_le x (mem_box_of_le hJ hx) j (hj.trans hk)).trans hθ,
    fun x hx v j hj => (h.norm_iteratedFDeriv_rhs_sub_le x (mem_box_of_le hJ hx) v j (hj.trans hk)).trans hθ⟩

end UltralimitMonotonicity
open UltralimitMonotonicity

theorem limitExistence_holds [Fact UniformJetsOfEnergyBound] [Fact LimitInNormalFormExists] [Fact LimitIsWindingOneSolution] [Fact GaugeEquivalentLimitIntertwiner] [Fact RightHandSideProperties]
    [Fact CoverCoordinateDeckProperties] : ZeroNearModelSolution := by
  obtain ⟨δS, hδS, hLS⟩ := (Fact.out : LimitInNormalFormExists)
  obtain ⟨δQ, hδQ, hQI⟩ := (Fact.out : GaugeEquivalentLimitIntertwiner)
  have hCJ := (Fact.out : UniformJetsOfEnergyBound)
  have hLU := (Fact.out : LimitIsWindingOneSolution)
  obtain ⟨-, -, hcut, -, hdSg, -⟩ := (Fact.out : RightHandSideProperties)
  obtain ⟨-, -, -, -, -, hsR, hpt, hpt0, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨δ₁, hδ₁p, hδ₁a, hδ₁S, hδ₁Q⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧ δ₁ ≤ δS ∧ δ₁ ≤ δQ :=
    ⟨min (1 / 4) (min δS δQ), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ₁, hδ₁p, ?_⟩
  intro R₁ R₂ δ₂ e I h z hR₁ hδ₂ hPe hUS hcomp K R₃ J θ' k hθ'
  by_contra H
  have H' : ∀ n : ℕ, ∃ (L : DeckLattice) (ρ : ℝ) (N' : RealFourSpace → MatterSpace → EquationSpace) (h' : GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace),
      (n : ℝ) ≤ ρ ∧ IsCloseToModel n (1 / ((n : ℝ) + 1)) n (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N' ∧
      IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ L ρ N' h' c ∧
      ∀ i G, IsDeckGaugeIntertwiner L J h' (h i) G → ¬ JetNormLeOn (box 4 (J - 1)) k θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G c - pullback (z i)) := by
    intro n
    by_contra hn
    apply H
    refine ⟨1 / ((n : ℝ) + 1), by positivity, n, n, fun L ρ N' h' c h1 h2 h3 => ?_⟩
    by_contra hx
    exact hn ⟨L, ρ, N', h', c, h1, h2, h3, fun i G hG hJ => hx ⟨i, G, hG, hJ⟩⟩
  choose L ρ N' hh c hρ hC hZ hno using H'
  let F : TubeFieldFamily ℕ := ⟨L, ρ, N', hh, c⟩
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hρt : Tendsto ρ atTop atTop := tendsto_atTop_mono hρ tendsto_natCast_atTop_atTop
  have hadm : F.IsAdmissible (l : Filter ℕ) (rhsFromZetaFrame (fibreCutoffPolynomial e)) := by
    refine ⟨hρt.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le), ?_, ?_,
      ⟨R₁, R₂, fibreCutoffPolynomial e, by linarith, (hcut R₁ R₂ e hR₁ hPe).1, rfl⟩⟩
    · exact Eventually.of_forall fun n => ⟨(hZ n).isTubeBackground, (hZ n).mem_unitary, (hZ n).isDeckEquivariantField, (hZ n).solvesOn⟩
    · intro k₀ θ J₀ hθ
      apply eventually_hyperfilter_of_eventually_atTop
      have h2 : ∀ᶠ n : ℕ in atTop, J₀ ≤ (n : ℝ) :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop J₀
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hθ
      filter_upwards [eventually_ge_atTop k₀, h2, eventually_ge_atTop m] with n a b d
      have hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast d
        linarith
      exact close_of_le (hC n) a
        ((one_div_le_one_div_of_le (by positivity) hmn).trans hm.le) b
  have hJets : F.HasUniformJetBounds (l : Filter ℕ) :=
    hCJ ℕ l F _ K hadm (Eventually.of_forall fun n => ⟨(hZ n).norm_spinor_le, (hZ n).normalizedIntegral_sq_fieldStrength_le⟩)
  obtain ⟨u₀, hu₀, hzu⟩ : ∃ u₀ : ℂ, u₀ ≠ 0 ∧ R₁ ≤ ‖threeHalvesPow u₀‖ := by
    refine ⟨(R₁ : ℂ), by exact_mod_cast (show R₁ ≠ 0 by linarith), ?_⟩
    have e2 : planeComplexCoord (complexEmbedding (R₁ : ℂ)) = (R₁ : ℂ) := by rw [← hpt0]; exact (hpt _ 0 0).1
    have e3 : threeHalvesRadius (complexEmbedding (R₁ : ℂ)) = ‖threeHalvesPow (R₁ : ℂ)‖ := by unfold threeHalvesRadius; rw [e2]
    have e4 : ‖(R₁ : ℂ)‖ = R₁ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [← e3, (hsR _).1, e2, e4]
    calc R₁ = R₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ R₁ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsRpt : ∀ δ μ, threeHalvesRadius (ofCoords u₀ δ μ) = ‖threeHalvesPow u₀‖ := fun δ μ => by unfold threeHalvesRadius; rw [(hpt u₀ δ μ).1]
  have hnear : ∀ᶠ n in (l : Filter ℕ), ∀ δ' μ, framedDistSeedOrbit (ofCoords u₀ δ' μ) (F.field n (ofCoords u₀ δ' μ)).snd ≤ δS := by
    apply eventually_hyperfilter_of_eventually_atTop
    filter_upwards [hρt.eventually_gt_atTop ‖threeHalvesPow u₀‖] with n hn δ' μ
    have hx : ofCoords u₀ δ' μ ∈ tube (ρ n) := by show threeHalvesRadius _ < _; rw [hsRpt]; exact hn
    exact ((hZ n).framedDistSeedOrbit_le_of_le_radius _ hx (by rw [hsRpt]; exact hzu)).trans hδ₁S
  obtain ⟨zl, hl, G, a, hzs, hhl, hE3, heqn, hNF, hconv, haconv⟩ :=
    hLS ℕ l F _ u₀ hadm hJets hu₀ hnear
  obtain ⟨hUS', hCls, hdSl⟩ := hLU ℕ l F R₁ R₂ R₃ K δ₁ δ₂ e zl hl G hR₁ hPe hδ₁a hδ₂ hadm
    (hNF.mono fun n hn => ⟨hZ n, hn.isSmoothUnitaryOn⟩) hzs hhl hE3 heqn hconv
  obtain ⟨i, hi⟩ := hcomp hl zl hUS' hCls
  have hdSi : framedDistSeedOrbit (complexEmbedding u₀) (z i u₀).snd ≤ δQ := by
    obtain ⟨g, hg, hzl⟩ := hi
    have h1 := hdSl u₀ hzu
    rw [hzl] at h1
    have e : (planarGaugeAction branchedCoverMetric g (z i) u₀).snd = bifundamentalDoubletFirstRep.groupAction (g u₀) (z i u₀).snd := rfl
    rw [e, hdSg _ _ _ (hg.mem_unitary u₀ (mem_univ _))] at h1
    exact h1.trans hδ₁Q
  obtain ⟨G', hG'eq, hG'jet⟩ := hQI ℕ l F _ zl (z i) hl (h i) G a u₀ hadm hzs hhl hE3 hNF hconv
    haconv (hUS i).contDiff (hUS i).unitary_mem (hUS i).isThreefoldEquivariant hi hdSi J
  obtain ⟨n, hn1, hn2⟩ := (hG'eq.and (hG'jet k θ' hθ' (J - 1) (by linarith))).exists
  exact hno n i (G' n) hn1 hn2

instance instFactZeroNearModelSolution
    [Fact UniformJetsOfEnergyBound] [Fact LimitInNormalFormExists] [Fact LimitIsWindingOneSolution] [Fact GaugeEquivalentLimitIntertwiner] [Fact RightHandSideProperties] [Fact CoverCoordinateDeckProperties] :
    Fact ZeroNearModelSolution := ⟨limitExistence_holds⟩

end MonopoleEquations
