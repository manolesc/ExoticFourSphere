import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitMeasureAtom

theorem tendsto_setIntegral_of_uniform_approx {ι : Type} {l : Filter ι} {S : Set RealFourSpace} (hS : volume S < ⊤)
    {F : ι → RealFourSpace → ℝ} {G : RealFourSpace → ℝ}
    (hF : ∀ᶠ n in l, IntegrableOn (F n) S) (hG : IntegrableOn G S)
    (hu : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ S, |F n x - G x| ≤ ε) :
    Tendsto (fun n => ∫ x in S, F n x) l (𝓝 (∫ x in S, G x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 ≤ volume.real S := measureReal_nonneg
  have hη : 0 < ε / (2 * (volume.real S + 1)) := by positivity
  filter_upwards [hF, hu _ hη] with n hn hn'
  rw [Real.dist_eq, ← integral_sub hn hG]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) hS (f := fun x => F n x - G x)
    (C := ε / (2 * (volume.real S + 1))) (fun x hx => by rw [Real.norm_eq_abs]; exact hn' x hx)
  rw [Real.norm_eq_abs] at this
  calc _ ≤ ε / (2 * (volume.real S + 1)) * volume.real S := this
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

variable {ι : Type} {u : ι → RealFourSpace → ℝ} {v : RealFourSpace → ℝ} {z : RealFourSpace} {R : ℝ}

theorem integrableOn_ball_mul_of_continuousOn {ψ w : RealFourSpace → ℝ} {ρ : ℝ} (hρ : ρ < R) (hψ : ContinuousOn ψ (ball z R))
    (hw : ContinuousOn w (closedBall z ρ)) : IntegrableOn (fun y => ψ y * w y) (ball z ρ) :=
  (((hψ.mono (closedBall_subset_ball hρ)).mul hw).integrableOn_compact
    (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall

theorem integrableOn_ball_of_continuousOn_closedBall {w : RealFourSpace → ℝ} {ρ : ℝ} (hw : ContinuousOn w (closedBall z ρ)) :
    IntegrableOn w (ball z ρ) :=
  (hw.integrableOn_compact (isCompact_closedBall z ρ)).mono_set ball_subset_closedBall

theorem tendsto_integral_annulus_sub {l : Filter ι} (hv : ContinuousOn v (ball z R))
    (hu : ∀ K ⊆ ball z R \ {z}, IsCompact K → TendstoUniformlyOn u v l K)
    (hc : ∀ ρ < R, ∀ᶠ n in l, ContinuousOn (u n) (closedBall z ρ))
    {ψ : RealFourSpace → ℝ} (hψ : ContinuousOn ψ (ball z R)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < R) :
    Tendsto (fun n => (∫ y in ball z b, ψ y * u n y) - ∫ y in ball z a, ψ y * u n y) l
      (𝓝 ((∫ y in ball z b, ψ y * v y) - ∫ y in ball z a, ψ y * v y)) := by
  have hvb : ContinuousOn v (closedBall z b) := hv.mono (closedBall_subset_ball hb)
  have hIv := integrableOn_ball_mul_of_continuousOn hb hψ hvb
  rw [← setIntegral_sdiff measurableSet_ball hIv (ball_subset_ball hab)]
  have hK : IsCompact (closedBall z b \ ball z a) := (isCompact_closedBall z b).diff isOpen_ball
  have hKs : closedBall z b \ ball z a ⊆ ball z R \ {z} := by
    rintro y ⟨h1, h2⟩
    refine ⟨closedBall_subset_ball hb h1, ?_⟩
    rintro rfl; exact h2 (mem_ball_self ha)
  obtain ⟨C, hC, hC0⟩ : ∃ C, (∀ y ∈ closedBall z b \ ball z a, |ψ y| ≤ C) ∧ 0 ≤ C := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hψ.mono (hKs.trans sdiff_subset))
    exact ⟨max C 0, fun y hy => by
      have := hC y hy; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _),
      le_max_right _ _⟩
  have hU := hu _ hKs hK
  refine Tendsto.congr' ?_ (tendsto_setIntegral_of_uniform_approx (F := fun n y => ψ y * u n y)
    ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top) ?_ (hIv.mono_set sdiff_subset) ?_)
  · filter_upwards [hc b hb] with n hn
    exact setIntegral_sdiff measurableSet_ball (integrableOn_ball_mul_of_continuousOn hb hψ hn) (ball_subset_ball hab)
  · filter_upwards [hc b hb] with n hn
    exact (integrableOn_ball_mul_of_continuousOn hb hψ hn).mono_set sdiff_subset
  · intro ε hε
    rw [Metric.tendstoUniformlyOn_iff] at hU
    filter_upwards [hU (ε / (C + 1)) (by positivity)] with n hn y hy
    have hy' : y ∈ closedBall z b \ ball z a := ⟨ball_subset_closedBall hy.1, hy.2⟩
    have h1 := hn y hy'
    rw [Real.dist_eq] at h1
    rw [← mul_sub, abs_mul]
    calc |ψ y| * |u n y - v y| ≤ C * (ε / (C + 1)) :=
          mul_le_mul (hC y hy') (by rw [abs_sub_comm]; exact h1.le) (abs_nonneg _) hC0
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

theorem exists_atom_tendsto_integral_ball (l : Ultrafilter ι) (hR : 0 < R) (hv : ContinuousOn v (ball z R))
    (hu : ∀ K ⊆ ball z R \ {z}, IsCompact K → TendstoUniformlyOn u v l K)
    (hc : ∀ ρ < R, ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) (closedBall z ρ))
    (hE : ∀ ρ < R, ∃ E, ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) (closedBall z ρ) ∧
      (∫ y in ball z ρ, |u n y|) ≤ E) :
    ∃ m : ℝ, ∀ ρ ∈ Ioo 0 R, Tendsto (fun n => ∫ y in ball z ρ, u n y) l
      (𝓝 ((∫ y in ball z ρ, v y) + m)) := by
  have hρ0 : R / 2 < R := by linarith
  have hρ0' : 0 < R / 2 := by linarith
  obtain ⟨E0, hE0⟩ := hE _ hρ0
  have hev : ∀ᶠ n in (l : Filter ι), (∫ y in ball z (R / 2), u n y) ∈ Icc (-E0) E0 := by
    filter_upwards [hE0] with n hn
    have := abs_integral_le_integral_abs (μ := volume.restrict (ball z (R / 2))) (f := u n)
    exact abs_le.mp (this.trans hn.2)
  obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds
    (l.map (fun n => ∫ y in ball z (R / 2), u n y))
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hev)
  rw [Ultrafilter.coe_map] at hL
  replace hL : Tendsto (fun n => ∫ y in ball z (R / 2), u n y) (l : Filter ι) (𝓝 L) := hL
  refine ⟨L - ∫ y in ball z (R / 2), v y, fun ρ hρ => ?_⟩
  have one : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < R →
      Tendsto (fun n => (∫ y in ball z b, u n y) - ∫ y in ball z a, u n y) (l : Filter ι)
        (𝓝 ((∫ y in ball z b, v y) - ∫ y in ball z a, v y)) := fun ha hab hb => by
    simpa using tendsto_integral_annulus_sub hv hu hc (ψ := fun _ => 1) continuousOn_const ha hab hb
  rcases le_total (R / 2) ρ with h | h
  · have := (one hρ0' h hρ.2).add hL
    simp only [sub_add_cancel] at this
    convert this using 2; ring
  · have := hL.sub (one hρ.1 h hρ0)
    simp only [sub_sub_cancel] at this
    convert this using 2; ring

theorem tendsto_integral_ball_mul_of_apply_center_eq_zero {l : Filter ι} (hv : ContinuousOn v (ball z R))
    (hu : ∀ K ⊆ ball z R \ {z}, IsCompact K → TendstoUniformlyOn u v l K)
    (hc : ∀ ρ < R, ∀ᶠ n in l, ContinuousOn (u n) (closedBall z ρ))
    (hE : ∀ ρ < R, ∃ E, ∀ᶠ n in l, ContinuousOn (u n) (closedBall z ρ) ∧
      (∫ y in ball z ρ, |u n y|) ≤ E)
    {ψ : RealFourSpace → ℝ} (hψ : ContinuousOn ψ (ball z R)) (hψz : ψ z = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) :
    Tendsto (fun n => ∫ y in ball z ρ, ψ y * u n y) l (𝓝 (∫ y in ball z ρ, ψ y * v y)) := by
  obtain ⟨E, hEv⟩ := hE ρ hρR
  have hR : 0 < R := hρ.trans hρR
  have hvρ : ContinuousOn v (closedBall z ρ) := hv.mono (closedBall_subset_ball hρR)
  set C := ∫ y in ball z ρ, |v y|
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (4 * (|E| + |C| + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.mp (hψ.continuousAt (ball_mem_nhds z hR)) η hη
  set a := min δ ρ
  have ha : 0 < a := lt_min hδ hρ
  have haρ : a ≤ ρ := min_le_right _ _
  have hψa : ∀ y ∈ ball z a, |ψ y| ≤ η := fun y hy => by
    have := hδψ (lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _))
    rw [Real.dist_eq, hψz, sub_zero] at this; exact this.le
  have hD := Metric.tendsto_nhds.mp (tendsto_integral_annulus_sub hv hu hc hψ ha haρ hρR) (ε / 2) (by positivity)
  have small : ∀ w : RealFourSpace → ℝ, ContinuousOn w (closedBall z ρ) →
      |∫ y in ball z a, ψ y * w y| ≤ η * ∫ y in ball z ρ, |w y| := by
    intro w hw
    have hwa : IntegrableOn (fun y => |w y|) (ball z ρ) :=
      integrableOn_ball_of_continuousOn_closedBall (continuous_abs.comp_continuousOn hw)
    have h1 : ‖∫ y in ball z a, ψ y * w y‖ ≤ ∫ y in ball z a, η * |w y| := by
      refine norm_integral_le_of_norm_le ((hwa.mono_set (ball_subset_ball haρ)).const_mul η) ?_
      refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψa y hy) (abs_nonneg _)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    exact setIntegral_mono_set hwa (Eventually.of_forall fun _ => abs_nonneg _)
      (ball_subset_ball haρ).eventuallyLE
  filter_upwards [hD, hEv] with n h1 h2
  have hsu := small (u n) h2.1
  have hsv := small v hvρ
  rw [Real.dist_eq] at h1 ⊢
  have hEa : η * (∫ y in ball z ρ, |u n y|) ≤ η * |E| :=
    mul_le_mul_of_nonneg_left (h2.2.trans (le_abs_self _)) hη.le
  have hCa : η * C ≤ η * |C| := mul_le_mul_of_nonneg_left (le_abs_self _) hη.le
  have hηb : η * (|E| + |C|) ≤ ε / 4 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg E, abs_nonneg C]
  have key : (∫ y in ball z ρ, ψ y * u n y) - ∫ y in ball z ρ, ψ y * v y =
      (((∫ y in ball z ρ, ψ y * u n y) - ∫ y in ball z a, ψ y * u n y) -
        ((∫ y in ball z ρ, ψ y * v y) - ∫ y in ball z a, ψ y * v y)) +
      (∫ y in ball z a, ψ y * u n y) - ∫ y in ball z a, ψ y * v y := by ring
  rw [key]
  calc _ ≤ |((∫ y in ball z ρ, ψ y * u n y) - ∫ y in ball z a, ψ y * u n y) -
        ((∫ y in ball z ρ, ψ y * v y) - ∫ y in ball z a, ψ y * v y)| +
        |∫ y in ball z a, ψ y * u n y| + |∫ y in ball z a, ψ y * v y| := by
        refine (abs_sub _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ < ε := by nlinarith

theorem limitMeasureSingleAtom_holds : LimitMeasureSingleAtom := by
  intro ι l u v z R hR hv hu hE
  have hc : ∀ ρ < R, ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) (closedBall z ρ) := fun ρ hρ => by
    obtain ⟨E, hE'⟩ := hE ρ hρ; exact hE'.mono fun n h => h.1
  obtain ⟨m, hm⟩ := exists_atom_tendsto_integral_ball l hR hv hu hc hE
  refine ⟨m, hm, ?_⟩
  intro φ hφ K hKs hK hφ0
  obtain ⟨r', hr'R, hKr'⟩ := exists_lt_subset_ball hK.isClosed hKs
  set ρ := max r' (R / 2)
  have hρ : 0 < ρ := lt_max_of_lt_right (by linarith)
  have hρR : ρ < R := max_lt hr'R (by linarith)
  have hKρ : K ⊆ ball z ρ := hKr'.trans (ball_subset_ball (le_max_left _ _))
  have eqR : ∀ w : RealFourSpace → ℝ, (∫ y in ball z R, φ y * w y) = ∫ y in ball z ρ, φ y * w y :=
    fun w => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
      (ball_subset_ball hρR.le) fun y hy => by
        rw [hφ0 y ⟨hy.1, fun hyK => hy.2 (hKρ hyK)⟩, zero_mul]
  simp only [eqR]
  set ψ : RealFourSpace → ℝ := fun y => φ y - φ z with hψdef
  have hψ : ContinuousOn ψ (ball z R) := hφ.sub continuousOn_const
  have h1 := tendsto_integral_ball_mul_of_apply_center_eq_zero hv hu hc hE hψ (by simp [ψ]) hρ hρR
  have h2 := hm ρ ⟨hρ, hρR⟩
  have hsplit : ∀ w : RealFourSpace → ℝ, ContinuousOn w (closedBall z ρ) →
      (∫ y in ball z ρ, φ y * w y) =
        (∫ y in ball z ρ, ψ y * w y) + φ z * ∫ y in ball z ρ, w y := by
    intro w hw
    rw [← integral_const_mul, ← integral_add (integrableOn_ball_mul_of_continuousOn hρR hψ hw)
      ((integrableOn_ball_of_continuousOn_closedBall hw).const_mul (φ z))]
    congr 1; ext y; simp only [ψ]; ring
  have hvρ : ContinuousOn v (closedBall z ρ) := hv.mono (closedBall_subset_ball hρR)
  rw [hsplit v hvρ]
  have h3 := h1.add (h2.const_mul (φ z))
  have h4 : Tendsto (fun n => ∫ y in ball z ρ, φ y * u n y) (l : Filter ι)
      (𝓝 ((∫ y in ball z ρ, ψ y * v y) + φ z * ((∫ y in ball z ρ, v y) + m))) :=
    h3.congr' (by filter_upwards [hc ρ hρR] with n hn; exact (hsplit _ hn).symm)
  convert h4 using 2; ring

end LimitMeasureAtom

theorem limitMeasureSingleAtom_holds : LimitMeasureSingleAtom := LimitMeasureAtom.limitMeasureSingleAtom_holds
instance instFactLimitMeasureSingleAtom : Fact LimitMeasureSingleAtom := ⟨limitMeasureSingleAtom_holds⟩

end MonopoleEquations
