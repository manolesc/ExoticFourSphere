import MonopoleEquations.BubbleTreeModels.FrameEnergyConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
open BubbleTreeContinuity MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k d n : ℕ} {D : Set (StandardInnerSpace d)} {B₀ : B.EquivalentOffFinite}
  {par : Fin n → Option (Fin n)} {ch : Fin n → Fin 𝒜.numCharts} {g : Fin n → RealFourSpace → GaugeAmbientAlgebra r s}
  {z : StandardInnerSpace d → StabilizedConfiguration 𝒜 r s V p.numWords} {pt : StandardInnerSpace d → Fin n → X} {att : StandardInnerSpace d → Fin n → RealFourSpace} {vx : StandardInnerSpace d → Fin n → TwoChartConnection r s}
  {χ0 : StandardInnerSpace d → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {χv : StandardInnerSpace d → Fin k → Fin n → RealFourSpace → V}

theorem tendsto_bubble_energyDensity (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D)
    (v : Fin n) (u : RealFourSpace) :
    Tendsto (fun w : StandardInnerSpace d × RealFourSpace => (vx w.1 v).energyDensity w.2) (𝓝[D] x0 ×ˢ 𝓝 u) (𝓝 ((vx x0 v).energyDensity u)) := by
  have hs0 : ContDiff ℝ ∞ (vx x0 v).potential := ((hadm x0 hx0).bubble_isInstanton v).contDiff_potential
  obtain ⟨hA, hdA⟩ := tendsto_and_fderiv_of_iteratedFDerivTwoDistBoundedOnCompacts (hL.bubble_iteratedFDerivTwoDistBounded v).2.1 isOpen_univ hx0 (mem_univ u) (hs0.of_le (by simp)).contDiffOn
  obtain ⟨hv, hc⟩ := tendsto_frame_flat_prod_nhds (l := 𝓝[D] x0) u
  have hd : ∀ᶠ w : StandardInnerSpace d × RealFourSpace in 𝓝[D] x0 ×ˢ 𝓝 u, DifferentiableAt ℝ (vx w.1 v).potential w.2 := by
    filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with w hw
    exact (((hadm w.1 hw.1).bubble_isInstanton v).contDiff_potential.differentiable (by simp)) w.2
  exact tendsto_antiSelfDualEnergyDensity_of_tendsto_fieldStrength (tendsto_fieldStrength (e := fun _ => Frame.flat) (A := fun w : StandardInnerSpace d × RealFourSpace => (vx w.1 v).potential)
    (u := Prod.snd) hd (hs0.differentiable (by simp) u) hv hc hA hdA)

theorem eventually_le_add_one_of_tendsto {ι : Type} {l : Filter ι} {f : ι → ℝ} {y : ℝ} (h : Tendsto f l (𝓝 y)) :
    ∀ᶠ x in l, f x ≤ y + 1 :=
  h.eventually (Iic_mem_nhds (lt_add_one y))

theorem exists_setIntegral_compl_closedBall_lt {f : RealFourSpace → ℝ} (hi : Integrable f) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∫ u in (closedBall (0 : RealFourSpace) N)ᶜ, f u < η := by
  have h := tendsto_setIntegral_of_antitone (μ := (volume : Measure RealFourSpace)) (f := f)
    (s := fun N : ℕ => (closedBall (0 : RealFourSpace) N)ᶜ) (fun N => measurableSet_closedBall.compl)
    (fun a b hab => compl_subset_compl.2 (closedBall_subset_closedBall (Nat.cast_le.2 hab)))
    ⟨0, hi.integrableOn⟩
  have he : (⋂ N : ℕ, (closedBall (0 : RealFourSpace) N)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖u‖
    exact mem_iInter.1 hu N (mem_closedBall_zero_iff.2 hN)
  rw [he, Measure.restrict_empty, integral_zero_measure] at h
  exact (h.eventually (gt_mem_nhds hη)).exists

theorem isDensityAtomFamily_bubble [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hL : DistControlledTreeFamily D B₀ n par ch g z pt att vx χ0 χv)
    (hadm : ∀ x ∈ D, (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).IsAdmissible 𝒟 ε₀) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D)
    (v : Fin n) :
    IsDensityAtomFamily (𝓝[D] x0) n (fun x φ => (∫ u, φ u * (vx x v).energyDensity u) +
        ∑ c, if par c = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c * φ (att x c) else 0)
      (fun x => (vx x v).energyDensity)
      (fun x c => if par c = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c else 0) att := by
  obtain ⟨-, hatt, hmass⟩ := tendsto_time_and_attachment_and_energy hL hx0
  have hbasic : ∀ x ∈ D, (∃ C, ∀ y, (vx x v).energyDensity y ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 4) ∧ Continuous (vx x v).energyDensity :=
    fun x hx => by
      obtain ⟨h1, h2, -⟩ := (Fact.out : TwoChartConnectionProperties) r s V P (fun _ => 0) hP (vx x v) ((hadm x hx).bubble_isInstanton v)
      exact ⟨h1, h2⟩
  have h0 : ∀ x u, 0 ≤ (vx x v).energyDensity u := fun x u => sq_nonneg _
  have hint : ∀ x ∈ D, Integrable (vx x v).energyDensity := fun x hx => by
    obtain ⟨⟨Dc, hD⟩, hc⟩ := hbasic x hx
    exact (integrable_inv_one_add_norm_sq_pow_four.const_mul Dc).mono' hc.aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (h0 x u)]; exact hD u)
  have hmt : ∀ c, Tendsto (fun x => if par c = some v then
      (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c else 0) (𝓝[D] x0)
      (𝓝 (if par c = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x0).descendantEnergy c else 0)) := fun c => by
    by_cases hc : par c = some v
    · simp only [hc, if_true]; exact tendsto_subtreeEnergy_of_tendsto_energy hmass c
    · simp only [hc, if_false]; exact tendsto_const_nhds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ⟨(hbasic x hx).2, hint x hx, h0 x, fun c => ?_, fun φ _ => ?_⟩
    · split_ifs
      exacts [subtreeEnergy_nonneg (T := treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x) c, le_rfl]
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
  · exact ⟨_, eventually_le_add_one_of_tendsto ((hmass v).add (tendsto_finsetSum _ fun c _ => hmt c))⟩
  · have HJ : ∀ j : Fin n × Fin n, ∃ sp > 0, ∀ᶠ x in 𝓝[D] x0,
        (if par j.1 = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy j.1 else 0) ≠ 0 →
        (if par j.2 = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy j.2 else 0) ≠ 0 →
        att x j.1 ≠ att x j.2 → sp ≤ dist (att x j.1) (att x j.2) := fun j => by
      by_cases hj : j.1 ≠ j.2 ∧ par j.1 = some v ∧ par j.2 = some v
      · obtain ⟨hne, h1, h2⟩ := hj
        have hd : att x0 j.1 ≠ att x0 j.2 :=
          ((hadm x0 hx0).siblings_separated j.1 j.2 hne (h1.trans h2.symm)).2 (by simp [treeAt, h1])
        have hpos : 0 < dist (att x0 j.1) (att x0 j.2) := dist_pos.2 hd
        refine ⟨dist (att x0 j.1) (att x0 j.2) / 2, half_pos hpos, ?_⟩
        have ht := (hatt j.1).dist (hatt j.2)
        filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hpos))] with x hx _ _ _ using hx.le
      · refine ⟨1, one_pos, Eventually.of_forall fun x h1 h2 h3 => ?_⟩
        exfalso
        refine hj ⟨fun e => h3 (by rw [e]), ?_, ?_⟩
        · by_contra h; exact h1 (if_neg h)
        · by_contra h; exact h2 (if_neg h)
    obtain ⟨sp, hsp, H⟩ := exists_pos_forall_of_finite_of_antitone (fun j a b _ hab (h : ∀ᶠ x in 𝓝[D] x0, _) =>
      h.mono fun x hx h1 h2 h3 => hab.trans (hx h1 h2 h3)) HJ
    refine ⟨sp, hsp, ?_⟩
    filter_upwards [eventually_all.2 H] with x hx c c'
    exact hx (c, c')
  · obtain ⟨R, hR⟩ := exists_forall_of_finite_of_monotone (J := Fin n) (P := fun c R => ∀ᶠ x in 𝓝[D] x0,
        (if par c = some v then (treeAt p.numWords k B₀ par ch z pt att vx χ0 χv x).descendantEnergy c else 0) ≠ 0 →
        ‖att x c‖ ≤ R) (fun j a b hab h => h.mono fun x hx h1 => (hx h1).trans hab)
      fun c => ⟨_, (eventually_le_add_one_of_tendsto ((hatt c).norm)).mono fun x hx _ => hx⟩
    exact ⟨R, eventually_all.2 hR⟩
  · intro ρ
    exact exists_eventually_le_of_tendsto_prod_nhds (isCompact_closedBall 0 ρ) (fun u _ => tendsto_bubble_energyDensity hL hadm hx0 v u)
      (hbasic x0 hx0).2.continuousOn
  · intro η hη
    obtain ⟨N, hN⟩ := exists_setIntegral_compl_closedBall_lt (hint x0 hx0) (show 0 < η / 3 by positivity)
    set K := closedBall (0 : RealFourSpace) N
    have hK : IsCompact K := isCompact_closedBall _ _
    have hv0 : 0 ≤ (volume : Measure RealFourSpace).real K := measureReal_nonneg
    have hε : 0 < η / (3 * ((volume : Measure RealFourSpace).real K + 1)) := by positivity
    have hc1 := eventually_abs_setIntegral_sub_le hK (fun u _ => tendsto_bubble_energyDensity hL hadm hx0 v u)
      (fun u _ => (hbasic x0 hx0).2.continuousAt)
      (eventually_mem_nhdsWithin.mono fun x hx => (hint x hx).integrableOn) (hint x0 hx0).integrableOn _ hε
    have hc2 := (hmass v).eventually (Metric.ball_mem_nhds _ (show 0 < η / 3 by positivity))
    refine ⟨N, ?_⟩
    filter_upwards [hc1, hc2, self_mem_nhdsWithin] with x h1 h2 hx
    have e1 := integral_add_compl (μ := (volume : Measure RealFourSpace)) measurableSet_closedBall (hint x hx)
      (s := closedBall (0 : RealFourSpace) N)
    have e0 := integral_add_compl (μ := (volume : Measure RealFourSpace)) measurableSet_closedBall (hint x0 hx0)
      (s := closedBall (0 : RealFourSpace) N)
    have hm1 : (vx x v).energy = ∫ u, (vx x v).energyDensity u := rfl
    have hm0 : (vx x0 v).energy = ∫ u, (vx x0 v).energyDensity u := rfl
    rw [Real.dist_eq] at h2
    have h3 : η / (3 * ((volume : Measure RealFourSpace).real K + 1)) * (volume : Measure RealFourSpace).real K ≤ η / 3 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := abs_sub_lt_iff.1 h2
    have := abs_le.1 (h1.trans h3)
    linarith

end DensityAtomFamilyConvergence
end MonopoleEquations
