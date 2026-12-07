import MonopoleEquations.BubblingCompactness.SmoothConvergenceAwayFromConcentration
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorConcentration
open SmoothLocalConvergenceGaugeFields LocalSolutionJetBounds

private theorem smoothOn_mono {e : Frame} {U T : Set RealFourSpace} (h : e.IsSmoothOn U) (hT : IsOpen T)
    (hTU : T ⊆ U) : e.IsSmoothOn T :=
  ⟨hT, h.contDiffOn.mono hTU, fun x hx => h.isInvertible x (hTU hx)⟩

private theorem smoothConvergesOn_mono [Fact TendstoSmoothLocallyProperties] {ι : Type} {l : Filter ι} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {U T : Set RealFourSpace}
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) (hT : IsOpen T) (hTU : T ⊆ U) :
    TendstoSmoothLocally l T f g :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.2 T hTU hT

private theorem concentratingFamily_mono_of_isOpen [Fact TendstoSmoothLocallyProperties] {ι : Type} {l : Filter ι} {C : ℕ → ℝ → ℝ}
    {e : ι → Frame} {j : ι → ℕ → RealFourSpace → ℝ} {U T : Set RealFourSpace} {e' : Frame}
    (h : JetDensityFamily C l e j U e') (hT : IsOpen T) (hTU : T ⊆ U) : JetDensityFamily C l e j T e' :=
  ⟨smoothOn_mono h.limitFrame_isSmoothOn hT hTU, smoothConvergesOn_mono h.frame_tendstoSmoothLocally hT hTU, fun x hx => h.locally_jetDensityInequalities_energy_bounded x (hTU hx)⟩

private theorem finite_inter_of_isCompact_of_isolated {U Z K : Set RealFourSpace}
    (h1 : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ball x ρ ∩ Z ⊆ {x})
    (hKU : K ⊆ U) (hK : IsCompact K) : (K ∩ Z).Finite := by
  classical
  choose! ρ hρ _ hZ using h1
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x (hKU hx)))
  refine t.finite_toSet.subset ?_
  rintro y ⟨hyK, hyZ⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hyK)
  have hxy := hZ x (hKU (htK x hxt)) ⟨hyx, hyZ⟩
  rw [mem_singleton_iff] at hxy
  subst hxy
  exact hxt

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
  {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {ψ : ι → RealFourSpace → W} {U : Set RealFourSpace} {e' : Frame}

theorem exists_ball_jetBounds_of_mem [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact CoupledSystemHoleFilling] [Fact ConcentrationSetLocallyFinite]
    [Fact JetBoundedNearIsolatedPoint] [Fact JetNormSqLimitExists] [Fact AssociatedSectionJetsConverge] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hP : P.IsQuaternionicUnitary) (τ : GaugeFactor r s → ℝ) {act : GaugeAmbientAlgebra r s → W →L[ℝ] W} (hact : IsSmoothOrthogonalAction act ρ)
    (hρ : IsSkewAdjointRepresentation ρ) (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {z : RealFourSpace} (hz : z ∈ U) :
    ∃ R > 0, ball z R ⊆ U ∧
      (∀ k, ∃ M, ∀ y ∈ ball z R \ {z}, ∀ᶠ n in (l : Filter ι), fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
      (∃ κ E, BoundedEnergyOnBall (l : Filter ι) D z R e' κ E) ∧
      ∃ (C : ℕ → ℝ → ℝ) (κ : ℝ), ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball z R) C κ := by
  obtain ⟨R0, hR0, hbU, C, hB, κ, hL⟩ := exists_ball_jetDensityFamily hρ hH he' hcv hz
  have hCS := (Fact.out : ConcentrationSetLocallyFinite) ι l C _ _ (ball z R0) e' hB
  obtain ⟨ρc, hρc, hsubc, hiso⟩ := hCS.1 z (mem_ball_self hR0)
  obtain ⟨ρh, hρh, ε₁, C₁, hε₁, hhole⟩ := exists_holeFillingInequality hρ hH he' hcv hz
  set R := min ρc ρh with hRdef
  have hR : 0 < R := lt_min hρc hρh
  have hRR0 : ball z R ⊆ ball z R0 := (ball_subset_ball (min_le_left _ _)).trans hsubc
  have hbRU : ball z R ⊆ U := hRR0.trans hbU
  have hopen : IsOpen (ball z R \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hOU : ball z R \ {z} ⊆ U := sdiff_subset.trans hbRU
  have hbd : ∀ x ∈ ball z R \ {z}, ∃ R' > 0, ∃ (C' : ℕ → ℝ → ℝ) (κ' : ℝ),
      (∀ k, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball x R', fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
      ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball x R') C' κ' := by
    intro x hx
    have hnc : ¬ IsConcentrationPoint (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) x := fun hc =>
      hx.2 (hiso ⟨ball_subset_ball (min_le_left _ _) hx.1, hRR0 hx.1,
        (isConcentrationPoint_fieldStrengthNormSq_iff hρ hH he' hcv (hOU hx)).1 hc⟩)
    obtain ⟨R', hR', -, C', κ', hM, hL'⟩ := exists_ball_jet_bounded_of_not_isConcentrationPoint hρ hH he' hcv (hOU hx) hnc
    exact ⟨R', hR', C', κ', hM, hL'⟩
  obtain ⟨j', hj'⟩ := exists_tendstoSmoothLocally_fieldSpinorJetNormSq hP τ hact (smoothOn_mono he' hopen hOU) (smoothConvergesOn_mono hcv hopen hOU) hbd
  have hPS := (Fact.out : JetBoundedNearIsolatedPoint) ι l C (fun n => (D n).frame) (fun n => fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n)) j'
    z R e' ε₁ C₁ 1 hR hε₁ one_pos (concentratingFamily_mono_of_isOpen hB isOpen_ball hRR0) hj'
    ⟨ρh, hρh, hhole⟩ (R / 2) (by linarith)
  have hsub : ball z (R / 2) ⊆ ball z R := ball_subset_ball (by linarith)
  have hsU : ball z (R / 2) ⊆ U := hsub.trans hbRU
  have hL2 : ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball z (R / 2)) C κ :=
    hL.mono fun n hn => hn.mono isOpen_ball (hsub.trans hRR0)
  refine ⟨R / 2, by positivity, hsU, hPS, ⟨κ, κ, ⟨by positivity, smoothOn_mono he' isOpen_ball hsU,
    smoothConvergesOn_mono hcv isOpen_ball hsU, hL2.mono fun n hn => ⟨hn.restrict_isSmooth, hn.norm_selfDualFieldStrength_le, hn.integrableOn_fieldStrengthNormSq, hn.integral_fieldStrengthNormSq_le⟩⟩⟩, C, κ, hL2⟩

theorem fieldSpinorLocalCompactness_of_properties [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact CoupledSystemHoleFilling] [Fact ConcentrationSetLocallyFinite]
    [Fact JetBoundedNearIsolatedPoint] [Fact JetNormSqLimitExists] [Fact AssociatedSectionJetsConverge] : FieldSpinorLocalCompactness := by
  intro r s V _ _ _ P τ hP ι l D U e' W _ _ _ act ρ ψ hact hρ he' hcv hH0
  have hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U := fun x hx => by
    obtain ⟨R, hR, C, κ, h⟩ := hH0 x hx
    exact ⟨R, hR, C, κ, h.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1,
      fun y hy => (hn.2.2.2.2.2 y hy).1, fun y hy => (hn.2.2.2.2.2 y hy).2.1,
      fun y hy => (hn.2.2.2.2.2 y hy).2.2.1, fun y hy => (hn.2.2.2.2.2 y hy).2.2.2.1,
      fun y hy => (hn.2.2.2.2.2 y hy).2.2.2.2⟩⟩
  have hnc : ∀ x ∈ U \ concentrationSet (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) U,
      ¬ IsConcentrationPoint (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) x := fun x hx hc => hx.2 ⟨hx.1, hc⟩
  refine ⟨fun K hKU hK => finite_inter_of_isCompact_of_isolated (fun x hx => exists_ball_inter_concentrationSet_subset_singleton hρ hH he' hcv hx) hKU hK,
    fun x hx => ?_, fun x hx => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨R, hR, -, C, κ, hM, hL⟩ := exists_ball_jet_bounded_of_not_isConcentrationPoint hρ hH he' hcv hx.1 (hnc x hx)
    exact ⟨R, hR, eventually_fieldJetBound_of_bounded hL hM⟩
  · obtain ⟨R, hR, -, C, κ, hM, -⟩ := exists_ball_jet_bounded_of_not_isConcentrationPoint hρ hH he' hcv hx.1 (hnc x hx)
    exact ⟨R, hR, hM⟩
  · obtain ⟨R, hR, -, hM, -, C, κ, hL⟩ := exists_ball_jetBounds_of_mem hP τ hact hρ hH he' hcv hz
    refine ⟨R, hR, fun d => ?_⟩
    choose M hM' using hM
    refine ⟨1 + κ + √(∑ k ∈ Finset.range (d + 1), |M k|), fun y hy => ?_⟩
    have hall : ∀ᶠ n in (l : Filter ι), ∀ k ∈ Finset.range (d + 1),
        fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M k :=
      (Filter.eventually_all_finset _).2 fun k _ => hM' k y hy
    filter_upwards [hall, hL] with n hn hLn
    exact fieldJetBound_of_localJetBounds hLn hy.1 d M fun k hk => hn k (Finset.mem_range.2 (by omega))
  · obtain ⟨R, hR, hU, hM, hBF, -⟩ := exists_ball_jetBounds_of_mem hP τ hact hρ hH he' hcv hz
    exact ⟨R, hR, hU, hM, hBF⟩

end FieldSpinorConcentration

theorem fieldSpinorLocalCompactness_holds [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact CoupledSystemHoleFilling] [Fact ConcentrationSetLocallyFinite]
    [Fact JetBoundedNearIsolatedPoint] [Fact JetNormSqLimitExists] [Fact AssociatedSectionJetsConverge] : FieldSpinorLocalCompactness :=
  FieldSpinorConcentration.fieldSpinorLocalCompactness_of_properties

instance instFactPolynomialEnergyLocalization
    [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] [Fact CoupledSystemHoleFilling] [Fact ConcentrationSetLocallyFinite]
    [Fact JetBoundedNearIsolatedPoint] [Fact JetNormSqLimitExists] [Fact AssociatedSectionJetsConverge] : Fact FieldSpinorLocalCompactness :=
  ⟨fieldSpinorLocalCompactness_holds⟩

end MonopoleEquations
