import MonopoleEquations.BubblingCompactness.BallIntegralUniformApproximation
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

variable {r s : ℕ}

theorem tendstoSmoothLocally_volumeDensity_and_coframe [Fact EquationsPassToSmoothLimit] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {ι : Type} (l : Ultrafilter ι)
    (U : Set RealFourSpace) (e : ι → Frame) (e' : Frame) (he' : e'.IsSmoothOn U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).volumeDensity) e'.volumeDensity ∧
      TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).coframe) e'.coframe := by
  have h0 : TendstoSmoothLocally (l : Filter ι) U (fun _ => (0 : GaugePotential r s)) 0 :=
    tendstoSmoothLocally_const _ he'.isOpen _ contDiffOn_const
  have h1 : TendstoSmoothLocally (l : Filter ι) U (fun _ => (0 : RealFourSpace → V)) 0 :=
    tendstoSmoothLocally_const _ he'.isOpen _ contDiffOn_const
  have := (Fact.out : EquationsPassToSmoothLimit) r s V P (fun _ => 0) hP ι l
    (fun n => (⟨U, e n, 0, 0⟩ : LocalConfiguration r s V)) ⟨U, e', 0, 0⟩ he' hc h0 h1
  exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩

theorem tendstoUniformlyOn_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter ι} {U K : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally l U f g) (hKU : K ⊆ U) (hK : IsCompact K) : TendstoUniformlyOn f g l K :=
  ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.1 K hKU hK).1

theorem exists_abs_le_of_continuousOn_isCompact {K : Set RealFourSpace} (hK : IsCompact K) {f : RealFourSpace → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨|C|, abs_nonneg _, fun x hx => by
    rw [← Real.norm_eq_abs]; exact (hC x hx).trans (le_abs_self C)⟩

theorem eventually_abs_le_add_one_of_tendstoUniformlyOn {ι : Type} {l : Filter ι} {K : Set RealFourSpace} {f : ι → RealFourSpace → ℝ} {g : RealFourSpace → ℝ}
    (h : TendstoUniformlyOn f g l K) {C : ℝ} (hC : ∀ x ∈ K, |g x| ≤ C) :
    ∀ᶠ n in l, ∀ x ∈ K, |f n x| ≤ C + 1 := by
  filter_upwards [eventually_norm_sub_lt_of_tendstoUniformlyOn h one_pos] with n hn x hx
  have := hn x hx
  rw [Real.norm_eq_abs] at this
  have e : f n x = (f n x - g x) + g x := by ring
  rw [e]; exact (abs_add_le _ _).trans (by linarith [hC x hx])

theorem exists_atom_tendsto_integral_mul [Fact LimitMeasureSingleAtom] [Fact TendstoSmoothLocallyProperties] {ι : Type} (l : Ultrafilter ι) {z : RealFourSpace} {R : ℝ}
    (hR : 0 < R) (w G vl : ι → RealFourSpace → ℝ) (w' vl' : RealFourSpace → ℝ) (E : ℝ)
    (hw' : ContinuousOn w' (ball z R)) (hv' : ContinuousOn vl' (ball z R))
    (hw : TendstoSmoothLocally (l : Filter ι) (ball z R \ {z}) w w')
    (hv : TendstoSmoothLocally (l : Filter ι) (ball z R) vl vl')
    (hn : ∀ᶠ n in (l : Filter ι), ContinuousOn (w n) (ball z R) ∧ ContinuousOn (vl n) (ball z R) ∧
      (∀ y ∈ ball z R, 0 ≤ w n y ∧ w n y ≤ G n y) ∧ IntegrableOn (G n) (ball z R) ∧
      (∫ y in ball z R, G n y) ≤ E) :
    ∃ m : ℝ, (∀ ρ ∈ Ioo 0 R, Tendsto (fun n => ∫ y in ball z ρ, w n y * vl n y) l
      (𝓝 ((∫ y in ball z ρ, w' y * vl' y) + m))) ∧
    ∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z R) → ∀ K ⊆ ball z R, IsCompact K →
      (∀ y ∈ ball z R \ K, φ y = 0) → Tendsto (fun n => ∫ y in ball z R, φ y * (w n y * vl n y)) l
        (𝓝 ((∫ y in ball z R, φ y * (w' y * vl' y)) + m * φ z)) := by
  refine (Fact.out : LimitMeasureSingleAtom) ι l (fun n y => w n y * vl n y) (fun y => w' y * vl' y) z R hR
    (hw'.mul hv') (fun K hK hKc => ?_) (fun ρ hρ => ?_)
  · have hK' : K ⊆ ball z R := hK.trans diff_subset
    obtain ⟨Cw, -, hCw⟩ := exists_abs_le_of_continuousOn_isCompact hKc (hw'.mono hK')
    obtain ⟨Cv, -, hCv⟩ := exists_abs_le_of_continuousOn_isCompact hKc (hv'.mono hK')
    exact tendstoUniformlyOn_mul_of_abs_le (tendstoUniformlyOn_of_tendstoSmoothLocally hw hK hKc) (tendstoUniformlyOn_of_tendstoSmoothLocally hv hK' hKc) hCw hCv
  · have hsub : closedBall z ρ ⊆ ball z R := closedBall_subset_ball hρ
    have hcK := isCompact_closedBall z ρ
    obtain ⟨Cv, hCv0, hCv⟩ := exists_abs_le_of_continuousOn_isCompact hcK (hv'.mono hsub)
    refine ⟨(Cv + 1) * E, ?_⟩
    filter_upwards [hn, eventually_abs_le_add_one_of_tendstoUniformlyOn (tendstoUniformlyOn_of_tendstoSmoothLocally hv hsub hcK) hCv] with n hn hb
    obtain ⟨hwc, hvc, hwG, hGi, hGE⟩ := hn
    have hc : ContinuousOn (fun y => w n y * vl n y) (closedBall z ρ) := (hwc.mul hvc).mono hsub
    refine ⟨hc, ?_⟩
    have hbs : ball z ρ ⊆ closedBall z ρ := ball_subset_closedBall
    have hbR : ball z ρ ⊆ ball z R := hbs.trans hsub
    have hi1 : IntegrableOn (fun y => |w n y * vl n y|) (ball z ρ) :=
      (hc.abs.integrableOn_compact hcK).mono_set hbs
    have hi2 : IntegrableOn (fun y => (Cv + 1) * G n y) (ball z ρ) := (hGi.mono_set hbR).const_mul _
    calc (∫ y in ball z ρ, |w n y * vl n y|) ≤ ∫ y in ball z ρ, (Cv + 1) * G n y := by
          refine setIntegral_mono_on hi1 hi2 measurableSet_ball fun y hy => ?_
          rw [abs_mul, abs_of_nonneg (hwG y (hbR hy)).1, mul_comm]
          exact mul_le_mul (hb y (hbs hy)) (hwG y (hbR hy)).2 (hwG y (hbR hy)).1 (by linarith)
      _ = (Cv + 1) * ∫ y in ball z ρ, G n y := integral_const_mul _ _
      _ ≤ (Cv + 1) * E := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hGE) (by linarith)
          refine setIntegral_mono_set hGi ?_ hbR.eventuallyLE
          exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy =>
            (hwG y hy).1.trans (hwG y hy).2)

end EnergyAtomQuantization
end MonopoleEquations
