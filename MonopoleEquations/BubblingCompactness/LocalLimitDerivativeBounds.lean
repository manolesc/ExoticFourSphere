import MonopoleEquations.BubblingCompactness.LocalConfigurationSequences
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

section
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ}
  {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
  {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => W) →L[ℝ] PiLp 2 fun _ : Fin n => W}
  {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {ψ : RealFourSpace → PiLp 2 fun _ : Fin n => W}

theorem norm_iteratedCovariantDerivAlong_le (hD : IsDiagonalOnCovariantJets ρ ρN) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    (hψ : ContDiffOn ℝ ∞ ψ U) {y : RealFourSpace} (hy : y ∈ U) {κ' : ℝ} (hψb : ‖ψ y‖ ≤ κ') (I : List (Fin 4))
    (b : Fin n) : ‖iteratedCovariantDerivAlong e (associatedConnection ρ A) I (fun y => ψ y b) y‖ ≤
      if I = [] then κ' else √(fieldSpinorJetNormSq ρN e A ψ (I.length - 1) y) := by
  split_ifs with hI
  · subst hI; exact (PiLp.norm_apply_le _ _).trans hψb
  · exact Real.le_sqrt_of_sq_le (sq_norm_iteratedCovariantDerivAlong_le_fieldSpinorJetNormSq hD he hA hψ hy I hI b)

theorem contDiffOn_component (hψ : ContDiffOn ℝ ∞ ψ U) (b : Fin n) : ContDiffOn ℝ ∞ (fun y => ψ y b) U :=
  (piLpProj W b).contDiff.comp_contDiffOn hψ

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
  {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {κ : ℝ} {n : ℕ}
  {wd : Fin n → OperatorWord 𝒜 r s V}
  {ρN : InfinitesimalGaugeAlgebra r s →L[ℝ] PiLp 2 (fun _ : Fin n => DeformationDomainFiber r s V) →L[ℝ] PiLp 2 fun _ : Fin n => DeformationDomainFiber r s V}
  {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}

theorem exists_ball_eventually_smooth_bounded (hTL : HasLocalCurvatureEstimates 𝒟 p κ wd ρN) (hz : ∀ᶠ i in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn i) (z i))
    (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ∃ R > 0, ball x R ⊆ 𝒜.chartTarget a ∧ ∃ κ' : ℝ,
      ∀ᶠ i in (l : Filter ι), (localConfigurationSeq 𝒟 p z a i).frame.IsSmoothOn (ball x R) ∧
        ContDiffOn ℝ ∞ (localConfigurationSeq 𝒟 p z a i).potential (ball x R) ∧ ContDiffOn ℝ ∞ (wordValuesSeq 𝒟 p wd Bn z a i) (ball x R) ∧
        ∀ y ∈ ball x R, ‖wordValuesSeq 𝒟 p wd Bn z a i y‖ ≤ κ' := by
  obtain ⟨R, hR, -, hsub, C, K, κ', -, H⟩ := hTL a x hx
  have hbs : ball x R ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hsub
  refine ⟨R, hR, hbs, κ', hz.mono fun i hi => ?_⟩
  obtain ⟨-, hψs, hboch, -, -, hpt⟩ := H (Bn i) (z i) hi
  exact ⟨(hboch 0).frame_isSmoothOn, (hi.1.isSmoothConfiguration.isConnection.smooth a).mono hbs, hψs, fun y hy => (hpt y hy).1⟩

variable {Lp : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V}

theorem exists_ball_eventually_bound_iteratedCovariantDerivAlong (hD : IsDiagonalOnCovariantJets Lp ρN) (hTL : HasLocalCurvatureEstimates 𝒟 p κ wd ρN)
    (hz : ∀ᶠ i in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn i) (z i)) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hPL : ∃ R > 0, ∀ k, ∃ M, ∀ᶠ i in (l : Filter ι), ∀ y ∈ ball x R,
      fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) k y ≤ M) (b : Fin n) :
    ∃ ρ > 0, ∀ k, ∃ C : ℝ, ∀ᶠ i in (l : Filter ι),
      ContDiffOn ℝ ∞ (fun y => wordValuesSeq 𝒟 p wd Bn z a i y b) (ball x ρ) ∧ ∀ I : List (Fin 4), I.length ≤ k →
        ∀ y ∈ ball x ρ, ‖iteratedCovariantDerivAlong (localConfigurationSeq 𝒟 p z a i).frame (associatedConnection Lp (localConfigurationSeq 𝒟 p z a i).potential) I
          (fun y => wordValuesSeq 𝒟 p wd Bn z a i y b) y‖ ≤ C := by
  obtain ⟨R1, hR1, -, κ', h1⟩ := exists_ball_eventually_smooth_bounded hTL hz a hx
  obtain ⟨R2, hR2, h2⟩ := hPL
  choose M hM using h2
  refine ⟨min R1 R2, lt_min hR1 hR2, fun k => ⟨|κ'| + ∑ j ∈ Finset.range k, √(M j), ?_⟩⟩
  have hall : ∀ᶠ i in (l : Filter ι), ∀ j ∈ Finset.range k, ∀ y ∈ ball x R2,
      fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) j y ≤ M j :=
    (Filter.eventually_all_finset _).2 fun j _ => hM j
  filter_upwards [h1, hall] with i ⟨he, hA, hψ, hb⟩ hj
  have hs1 : ball x (min R1 R2) ⊆ ball x R1 := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x (min R1 R2) ⊆ ball x R2 := ball_subset_ball (min_le_right _ _)
  refine ⟨(contDiffOn_component hψ b).mono hs1, fun I hI y hy => ?_⟩
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, √(M j) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine (norm_iteratedCovariantDerivAlong_le hD he hA hψ (hs1 hy) (hb y (hs1 hy)) I b).trans ?_
  split_ifs with hI0
  · linarith [le_abs_self κ']
  · have hlen : I.length - 1 ∈ Finset.range k := by
      have := List.length_pos_iff.2 hI0; rw [Finset.mem_range]; omega
    have e1 : √(fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) (I.length - 1) y) ≤
        √(M (I.length - 1)) := Real.sqrt_le_sqrt (hj _ hlen y (hs2 hy))
    have e2 := Finset.single_le_sum (f := fun j => √(M j)) (fun _ _ => Real.sqrt_nonneg _) hlen
    linarith [abs_nonneg κ']

theorem exists_punctured_ball_bound_iteratedCovariantDerivAlong (hD : IsDiagonalOnCovariantJets Lp ρN) (hTL : HasLocalCurvatureEstimates 𝒟 p κ wd ρN)
    (hz : ∀ᶠ i in (l : Filter ι), BoundedStabilizedSolution 𝒟 p κ (Bn i) (z i)) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a)
    (hPL : ∃ R > 0, ∀ k, ∃ M, ∀ y ∈ ball x R \ {x}, ∀ᶠ i in (l : Filter ι),
      fieldSpinorJetNormSq ρN (localConfigurationSeq 𝒟 p z a i).frame (localConfigurationSeq 𝒟 p z a i).potential (wordValuesSeq 𝒟 p wd Bn z a i) k y ≤ M) (b : Fin n) :
    ∃ ρ > 0, ∀ I : List (Fin 4), ∃ C : ℝ, ∀ y ∈ ball x ρ \ {x}, ∀ᶠ i in (l : Filter ι),
      ‖iteratedCovariantDerivAlong (localConfigurationSeq 𝒟 p z a i).frame (associatedConnection Lp (localConfigurationSeq 𝒟 p z a i).potential) I (fun y => wordValuesSeq 𝒟 p wd Bn z a i y b) y‖ ≤ C := by
  obtain ⟨R1, hR1, -, κ', h1⟩ := exists_ball_eventually_smooth_bounded hTL hz a hx
  obtain ⟨R2, hR2, h2⟩ := hPL
  choose M hM using h2
  refine ⟨min R1 R2, lt_min hR1 hR2, fun I => ⟨if I = [] then κ' else √(M (I.length - 1)), ?_⟩⟩
  intro y hy
  have hs1 : ball x (min R1 R2) ⊆ ball x R1 := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x (min R1 R2) ⊆ ball x R2 := ball_subset_ball (min_le_right _ _)
  filter_upwards [h1, hM (I.length - 1) y ⟨hs2 hy.1, hy.2⟩] with i ⟨he, hA, hψ, hb⟩ hj
  refine (norm_iteratedCovariantDerivAlong_le hD he hA hψ (hs1 hy.1) (hb y (hs1 hy.1)) I b).trans ?_
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_le_sqrt hj

end

end LocalConfigurationLimit
end MonopoleEquations
