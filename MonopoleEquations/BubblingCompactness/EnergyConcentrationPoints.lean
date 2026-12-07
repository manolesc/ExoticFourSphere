import MonopoleEquations.BubblingCompactness.LocalJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldSpinorConcentration
open SmoothLocalConvergenceGaugeFields LocalSolutionJetBounds

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W}
  {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V} {ψ : ι → RealFourSpace → W} {U : Set RealFourSpace} {e' : Frame}

private theorem iteratedCovDerivNormSq_nonneg (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) :
    0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem fieldStrengthNormSq_apply_nonneg (D : LocalConfiguration r s V) (x : RealFourSpace) : 0 ≤ D.fieldStrengthNormSq x := by
  unfold LocalConfiguration.fieldStrengthNormSq; positivity

private theorem smoothOn_mono {e : Frame} {S T : Set RealFourSpace} (h : e.IsSmoothOn S) (hT : IsOpen T)
    (hTS : T ⊆ S) : e.IsSmoothOn T :=
  ⟨hT, h.contDiffOn.mono hTS, fun x hx => h.isInvertible x (hTS hx)⟩

private theorem frameDerivBound_mono {e : Frame} {S T : Set RealFourSpace} {k : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hT : T ⊆ S) : FrameBoundedOn e T k K := fun x hx => h x (hT hx)

private theorem smoothConvergesOn_mono [Fact TendstoSmoothLocallyProperties] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S T : Set RealFourSpace} {f : ι → RealFourSpace → X} {g : RealFourSpace → X}
    (h : TendstoSmoothLocally (l : Filter ι) S f g) (hT : IsOpen T) (hTS : T ⊆ S) : TendstoSmoothLocally (l : Filter ι) T f g :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace X S f g).1 l h).2.2.2.2 T hTS hT

theorem exists_radius_integral_energy_bounds [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {x : RealFourSpace} (hx : x ∈ U) :
    ∃ b0 > 0, ∃ Cs E0 : ℝ, ∀ᶠ n in (l : Filter ι), ∀ b, 0 < b → b ≤ b0 →
      IntegrableOn (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) (ball x b) ∧
      (∫ y in ball x b, (D n).fieldStrengthNormSq y) ≤ ∫ y in ball x b, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y ∧
      (∫ y in ball x b, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y) ≤ (∫ y in ball x b, (D n).fieldStrengthNormSq y) + Cs * b ∧
      (∫ y in ball x b, (D n).fieldStrengthNormSq y) ≤ E0 := by
  obtain ⟨R, hR, hR1, hsub, C, κ, K, hev⟩ := exists_ball_localJetBounds_frameBoundedOn hH he' hcv hx
  obtain ⟨Cs, hCs, hPS⟩ := (Fact.out : SmallBallGradientEnergyBound) K κ κ
  refine ⟨R / 2, by positivity, Cs, κ, hev.mono fun n hn b hb hbR => ?_⟩
  obtain ⟨hL, hK⟩ := hn
  have h2b : ball x (2 * b) ⊆ ball x R := ball_subset_ball (by linarith)
  have hbb : ball x b ⊆ ball x R := ball_subset_ball (by linarith)
  have hcl : closedBall x b ⊆ ball x R := closedBall_subset_ball (by linarith)
  have hjc : ContinuousOn (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) (ball x R) :=
    ((hL.jetDensityInequalities 0).contDiffOn 0).continuousOn
  have hjI : IntegrableOn (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) (ball x b) :=
    ((hjc.mono hcl).integrableOn_compact (isCompact_closedBall x b)).mono_set ball_subset_closedBall
  have hFI : IntegrableOn (D n).fieldStrengthNormSq (ball x b) := hL.integrableOn_fieldStrengthNormSq.mono_set hbb
  have hsI : IntegrableOn (fun y => iteratedCovariantDerivNormSq (D n).frame (associatedConnection ρ (D n).potential) 1 (ψ n) y) (ball x b) :=
    (hjI.sub hFI).congr_fun (fun y _ => by simp only [Pi.sub_apply, fieldSpinorJetNormSq_zero_eq]; ring) measurableSet_ball
  have hsplit : (∫ y in ball x b, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y) =
      (∫ y in ball x b, (D n).fieldStrengthNormSq y) + ∫ y in ball x b, iteratedCovariantDerivNormSq (D n).frame (associatedConnection ρ (D n).potential) 1 (ψ n) y := by
    rw [← integral_add hFI hsI]
    simp only [fieldSpinorJetNormSq_zero_eq]
  have hs0 : 0 ≤ ∫ y in ball x b, iteratedCovariantDerivNormSq (D n).frame (associatedConnection ρ (D n).potential) 1 (ψ n) y :=
    setIntegral_nonneg measurableSet_ball fun y _ => iteratedCovDerivNormSq_nonneg _ _ _ _ _
  have hFle : (∫ y in ball x b, (D n).fieldStrengthNormSq y) ≤ κ :=
    le_trans (setIntegral_mono_set hL.integrableOn_fieldStrengthNormSq (ae_of_all _ fun y => fieldStrengthNormSq_apply_nonneg (D n) y)
      hbb.eventuallyLE) hL.integral_fieldStrengthNormSq_le
  have hF2 : (∫ y in ball x (2 * b), (D n).fieldStrengthNormSq y) ≤ κ :=
    le_trans (setIntegral_mono_set hL.integrableOn_fieldStrengthNormSq (ae_of_all _ fun y => fieldStrengthNormSq_apply_nonneg (D n) y)
      h2b.eventuallyLE) hL.integral_fieldStrengthNormSq_le
  have hps := hPS W (D n).frame (associatedConnection ρ (D n).potential) (ψ n) (D n).fieldStrengthNormSq x b hb (by linarith)
    (smoothOn_mono hL.restrict_isSmooth.frame_isSmoothOn isOpen_ball h2b) (frameDerivBound_mono hK h2b)
    (associatedConnection_isMetricOn hρ (hL.restrict_isSmooth.potential_contDiffOn.mono h2b)) (hL.contDiffOn_section.mono h2b) (hL.integrableOn_fieldStrengthNormSq.mono_set h2b) hF2
    (fun y hy => ⟨fieldStrengthNormSq_apply_nonneg (D n) y, hL.norm_section_le y (h2b hy), by rw [← fieldSpinorJetNormSq_zero_eq]; exact hL.norm_sumCovariantDerivSq_le y (h2b hy)⟩)
  exact ⟨hjI, by linarith, by linarith, hFle⟩

def IsConcentrationPoint (l : Filter ι) (u : ι → RealFourSpace → ℝ) (x : RealFourSpace) : Prop :=
  ∃ ε > 0, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ n in l, ε < ∫ y in ball x b, u n y

theorem isConcentrationPoint_fieldStrengthNormSq_iff [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {x : RealFourSpace} (hx : x ∈ U) :
    IsConcentrationPoint (l : Filter ι) (fun n => (D n).fieldStrengthNormSq) x ↔
      IsConcentrationPoint (l : Filter ι) (fun n => fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) x := by
  obtain ⟨b0, hb0, Cs, E0, hev⟩ := exists_radius_integral_energy_bounds hρ hH he' hcv hx
  have hsmall : ∀ c > 0, ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b ∧ b ≤ b0 ∧ b ≤ c := fun c hc => by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hb0 hc)] with b hb
    exact ⟨hb.1, hb.2.le.trans (min_le_left _ _), hb.2.le.trans (min_le_right _ _)⟩
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε, hε, ?_⟩
    filter_upwards [h, hsmall 1 one_pos] with b hb hb'
    filter_upwards [hb, hev] with n hn hn'
    exact hn.trans_le (hn' b hb'.1 hb'.2.1).2.1
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / 2, by positivity, ?_⟩
    have hc : 0 < ε / (2 * (|Cs| + 1)) := by positivity
    filter_upwards [h, hsmall _ hc] with b hb hb'
    filter_upwards [hb, hev] with n hn hn'
    have h3 := (hn' b hb'.1 hb'.2.1).2.2.1
    have hcb : Cs * b ≤ ε / 2 := by
      calc Cs * b ≤ (|Cs| + 1) * b :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cs]) hb'.1.le
        _ ≤ (|Cs| + 1) * (ε / (2 * (|Cs| + 1))) :=
            mul_le_mul_of_nonneg_left hb'.2.2 (by positivity)
        _ = ε / 2 := by field_simp
    linarith

theorem exists_holeFillingInequality [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact CoupledSystemHoleFilling] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {z : RealFourSpace} (hz : z ∈ U) :
    ∃ ρh > 0, ∃ ε₁ C₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ n in (l : Filter ι), ∀ a b, 0 < a → b ≤ ρh →
      (∫ y in annulus z a b, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y) ≤ ε₁ →
      HoleFillingInequality (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) z a b C₁ 1 := by
  obtain ⟨R, hR, hR1, hsub, C, κ, K, hev⟩ := exists_ball_localJetBounds_frameBoundedOn hH he' hcv hz
  obtain ⟨ε, b₀, C₁, hε, hb₀, HS⟩ := (Fact.out : CoupledSystemHoleFilling) r s K κ C
  refine ⟨min (R / 2) b₀, lt_min (by positivity) hb₀, ε, C₁, hε,
    hev.mono fun n hn a b ha hb hE => ?_⟩
  obtain ⟨hL, hK⟩ := hn
  have hbR2 : b ≤ R / 2 := hb.trans (min_le_left _ _)
  have hbR : ball z b ⊆ ball z R := ball_subset_ball (by linarith)
  have hann0 : annulus z a b ⊆ ball z b := fun y hy => hy.1
  have hann : annulus z a b ⊆ ball z R := hann0.trans hbR
  have hannO : IsOpen (annulus z a b) := by
    show IsOpen (ball z b \ closedBall z a)
    exact isOpen_ball.sdiff isClosed_closedBall
  have hcl : closedBall z (R / 2) ⊆ ball z R := closedBall_subset_ball (by linarith)
  have hjI : IntegrableOn (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0) (annulus z a b) := by
    have := (((hL.jetDensityInequalities 0).contDiffOn 0).continuousOn.mono hcl).integrableOn_compact
      (isCompact_closedBall z (R / 2)) (μ := volume)
    exact this.mono_set (hann0.trans ((ball_subset_ball hbR2).trans ball_subset_closedBall))
  exact HS W TrivialFieldSpace TrivialFieldSpace (fun _ => 0) (D n).frame (D n).potential (associatedConnection ρ (D n).potential) (ψ n) 0 0 _ z a b isAnticommutingSymbol_zero ha
    (hb.trans (min_le_right _ _)) (smoothOn_mono hL.restrict_isSmooth.frame_isSmoothOn isOpen_ball hbR) (frameDerivBound_mono hK hbR)
    (hL.coupledFieldSystemOn_of_subset hρ hannO hann) hjI hE

theorem exists_ball_jetDensityFamily [Fact TendstoSmoothLocallyProperties] [Fact JetInequalitiesRestrictLocalLimit] [Fact SmallBallGradientEnergyBound] (hρ : IsSkewAdjointRepresentation ρ)
    (hH : LocallyEventuallyJetBounds P ρ (l : Filter ι) D ψ U) (he' : e'.IsSmoothOn U)
    (hcv : TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e') {z : RealFourSpace} (hz : z ∈ U) :
    ∃ R > 0, ball z R ⊆ U ∧ ∃ C : ℕ → ℝ → ℝ,
      JetDensityFamily C (l : Filter ι) (fun n => (D n).frame) (fun n => fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n)) (ball z R) e' ∧
      ∃ κ, ∀ᶠ n in (l : Filter ι), LocalJetBounds P ρ (D n) (ψ n) (ball z R) C κ := by
  obtain ⟨R, hR, hR1, hsub, C, κ, K, hev⟩ := exists_ball_localJetBounds_frameBoundedOn hH he' hcv hz
  have hbU : ball z R ⊆ U := ball_subset_closedBall.trans hsub
  refine ⟨R, hR, hbU, C, ⟨smoothOn_mono he' isOpen_ball hbU, smoothConvergesOn_mono hcv isOpen_ball hbU,
    fun x hx => ?_⟩, κ, hev.mono fun n hn => hn.1⟩
  obtain ⟨b0, hb0, Cs, E0, hE⟩ := exists_radius_integral_energy_bounds hρ hH he' hcv (hbU hx)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
  have hsb : ball x (min b0 δ) ⊆ ball z R := (ball_subset_ball (min_le_right _ _)).trans hδs
  refine ⟨min b0 δ, lt_min hb0 hδ, fun N => ⟨κ, hev.mono fun n hn =>
    jetDensityInequalities_of_subset (hn.1.jetDensityInequalities N) isOpen_ball hsb⟩, E0 + Cs * min b0 δ, hE.mono fun n hn => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := hn (min b0 δ) (lt_min hb0 hδ) (min_le_left _ _)
  exact ⟨h1, by linarith⟩

end FieldSpinorConcentration
end MonopoleEquations
