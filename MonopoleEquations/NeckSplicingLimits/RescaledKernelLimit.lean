import MonopoleEquations.NeckSplicingLimits.RescaledSection
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaledLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def gammaContraction (P : QuaternionicRepresentation r s V) : (Fin 4 → (V →L[ℝ] V)) →L[ℝ] (V →L[ℝ] V) :=
  ∑ i, (ContinuousLinearMap.compL ℝ V V V (P.adjointSymbol i)) ∘L ContinuousLinearMap.proj i

theorem zerothOrderAdjointPart_eq (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) : zerothOrderAdjointPart P e A = fun x => gammaContraction P (P.negativeSpinorConnection e A x) := by
  funext x; simp [zerothOrderAdjointPart, gammaContraction, ContinuousLinearMap.sum_apply]

theorem exists_tendstoSmoothLocally_rescaled_kernel_limit [Fact LocalLimitOffFinite] [Fact RescalingNaturality] [Fact CoordinatePotentialComparison] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] {P : QuaternionicRepresentation r s V} [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hCl : IsAnticommutingSymbol P.adjointSymbol)
    {ι : Type} (l : Ultrafilter ι) (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (U : Set RealFourSpace) (x₀ : RealFourSpace)
    (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (K : Set RealFourSpace) (A0 : GaugePotential r s)
    (χ h : ι → RealFourSpace → V) (hK : K.Finite) (hA0 : ContDiff ℝ ∞ A0) (hx₀ : x₀ ∈ U) (he' : e'.IsSmoothOn U)
    (hconv : TendstoSmoothLocally (l : Filter ι) U e e')
    (hev : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn U ∧ ContDiffOn ℝ ∞ (A n) U ∧ ContDiffOn ℝ ∞ (χ n) U ∧
      (∀ x ∈ U, P.chiralOperatorAdjoint (e n) (A n) (χ n) x = h n x) ∧ ∀ Kc : Set RealFourSpace, IsCompact Kc → Kc ⊆ U →
        ∫⁻ x in Kc, ENNReal.ofReal (‖χ n x‖ ^ 2 * (e n).volumeDensity x) ≤ ENNReal.ofReal 1)
    (hscl : IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀) (hvc : TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A0)
    (hword : TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n y => lam n ^ 3 • P.positiveAction (pq.1, pq.2, g n y)
      (h n (rescalingMap (e n) (z n) (lam n) pq y))) fun _ => 0) :
    ∃ ψ : RealFourSpace → V, (ContDiff ℝ ∞ ψ ∧ (∀ y, P.chiralOperatorAdjoint Frame.flat A0 ψ y = 0) ∧
      Integrable fun y => ‖ψ y‖ ^ 2) ∧ TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n y => lam n ^ 2 •
        P.groupAction (g n y) (P.quaternionMul pq.2 (χ n (rescalingMap (e n) (z n) (lam n) pq y)))) ψ := by
  have hU : IsOpen U := he'.isOpen
  obtain ⟨-, -, hrfr, hmaps, -⟩ := (Fact.out : CoordinatePotentialComparison).2 r s V P (fun _ => 0) hP ι l U e e' A z lam pq x₀
    he' hx₀ hconv (hev.mono fun n hn => hn.2.1) hscl
  obtain ⟨ρU, hρU, hballU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hKc : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hdiff : univ \ K = Kᶜ := (compl_eq_univ_diff K).symm
  have hloc : ∀ x ∈ Kᶜ, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι),
      ContDiffOn ℝ ∞ (rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n)) (ball x ρ) ∧
      EqOn (fun y => firstOrderOperatorWithPotential (rescaledFrame (e n) (z n) (lam n) pq) P.adjointSymbol
          (zerothOrderAdjointPart P (rescaledFrame (e n) (z n) (lam n) pq) (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n)
            (rescaledPotential (e n) (A n) (z n) (lam n) pq))) (rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n)) y)
        (fun y => -(lam n ^ 3 • P.positiveAction (pq.1, pq.2, g n y) (h n (rescalingMap (e n) (z n) (lam n) pq y))))
        (ball x ρ) := by
    intro x hx
    obtain ⟨ρ1, hρ1, hev1⟩ := hvc.eventuallyUnitaryLocally_gauge x hx
    refine ⟨min ρ1 1, lt_min hρ1 one_pos, ?_⟩
    filter_upwards [hev1, hev, hmaps ρU hρU (‖x‖ + 1)] with n hn1 hn hm
    obtain ⟨heS, hAS, hχS, hadj, -⟩ := hn
    have hsub : ball x (min ρ1 1) ⊆ ball (0 : RealFourSpace) (‖x‖ + 1) := by
      intro y hy
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_sub_norm_le y x
      linarith [min_le_right ρ1 1]
    have hmO : MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball x (min ρ1 1)) U :=
      fun y hy => hballU (hm.2 (hsub hy))
    have hgO : IsSmoothUnitaryOn (g n) (ball x (min ρ1 1)) := IsUnitaryOn.mono hn1 (ball_subset_ball (min_le_left _ _))
    obtain ⟨-, -, hpt⟩ := chiralOperatorAdjoint_rescaledSection_eq_smul hP heS hAS hχS hadj hm.1 (hscl.scale_pos n) hscl.norm_rotation_eq_one isOpen_ball hmO hgO
    refine ⟨?_, fun y hy => ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (fun y => P.groupAction (g n y)) (ball x (min ρ1 1)) :=
        hP.contDiff_groupAction.comp_contDiffOn hgO.contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun y => χ n (rescalingMap (e n) (z n) (lam n) pq y)) (ball x (min ρ1 1)) :=
        hχS.comp (contDiff_rescalingMap _ _ _ _).contDiffOn hmO
      exact (h1.clm_apply ((P.quaternionMul pq.2).contDiff.comp_contDiffOn h2)).const_smul (lam n ^ 2)
    · simp only []
      rw [firstOrderOperator_eq_neg_chiralOperatorAdjoint, (hpt y hy).2]
  have hL2 : ∀ Q ⊆ univ \ K, IsCompact Q → ∀ η > 0, ∀ᶠ n in (l : Filter ι),
      (∫ y in Q, ‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * (fun _ => (1 : ℝ)) y) ≤ 1 + η := by
    intro Q hQK hQ η hη
    rw [hdiff] at hQK
    obtain ⟨R, hR⟩ := hQ.isBounded.subset_ball (0 : RealFourSpace)
    have hcov := eventually_forall_mem_exists_ball_of_isCompact hQ (fun n O => IsSmoothUnitaryOn (g n) O) (fun x hx => hvc.eventuallyUnitaryLocally_gauge x (hQK hx))
    have hunif : TendstoUniformlyOn (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat (l : Filter ι) Q :=
      ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ _ Frame.flat).1 l hrfr).2.2.2.1 Q
        (subset_univ _) hQ).1
    filter_upwards [hcov, eventually_one_le_mul_volumeDensity _ hunif hη, hev, hmaps ρU hρU R] with n hcn hvn hn hm
    obtain ⟨heS, hAS, hχS, hadj, hL2n⟩ := hn
    obtain ⟨hLi, -, -⟩ := chiralOperatorAdjoint_rescaledSection_eq_smul (O := ∅) (g := g n) hP heS hAS hχS hadj hm.1 (hscl.scale_pos n) hscl.norm_rotation_eq_one isOpen_empty
      (mapsTo_empty _ _) ⟨contDiffOn_empty, fun _ h => h.elim⟩
    have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
    have hψQ : IsCompact (rescalingMap (e n) (z n) (lam n) pq '' Q) := hQ.image (contDiff_rescalingMap _ _ _ _).continuous
    have hψQU : rescalingMap (e n) (z n) (lam n) pq '' Q ⊆ U := by
      rintro _ ⟨y, hy, rfl⟩; exact hballU (hm.2 (hR hy))
    have hpw : ∀ y ∈ Q, ENNReal.ofReal (‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1) ≤
        ENNReal.ofReal (1 + η) * (ENNReal.ofReal (lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) pq).det|) *
          ENNReal.ofReal (‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ ^ 2 *
            (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y))) := by
      intro y hy
      obtain ⟨x, ρ, hyx, hUn⟩ := hcn y hy
      have hO : IsOpen (ball x ρ ∩ ball 0 R) := isOpen_ball.inter isOpen_ball
      have hmO : MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball x ρ ∩ ball 0 R) U :=
        fun w hw => hballU (hm.2 hw.2)
      obtain ⟨-, -, hpt⟩ := chiralOperatorAdjoint_rescaledSection_eq_smul hP heS hAS hχS hadj hm.1 (hscl.scale_pos n) hscl.norm_rotation_eq_one hO hmO
        (IsUnitaryOn.mono hUn inter_subset_left)
      have hvol := (hpt y ⟨hyx, hR hy⟩).1
      have hvg := hvn y hy
      have hnorm : ‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ =
          lam n ^ 2 * ‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ := by
        simp only [rescaledSection]
        rw [norm_smul, norm_groupAction_of_mem_unitary hP (hUn.mem_unitary y hyx), norm_quaternionMul_of_norm_eq_one hP hscl.norm_rotation_eq_one.2, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      have hv0 : 0 ≤ (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y) := inv_nonneg.2 (abs_nonneg _)
      have hA4 : (0 : ℝ) ≤ lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) pq).det| := by positivity
      have hB4 : (0 : ℝ) ≤ ‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ ^ 2 *
          (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y) := by positivity
      rw [← ENNReal.ofReal_mul hA4, ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 + η)]
      apply ENNReal.ofReal_le_ofReal
      rw [hnorm]
      rw [hvol] at hvg
      have ha : 0 ≤ lam n ^ 4 * ‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hvg ha
      nlinarith [this]
    have hlint : ∫⁻ y in Q, ENNReal.ofReal (‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1) ≤
        ENNReal.ofReal (1 + η) := by
      calc ∫⁻ y in Q, ENNReal.ofReal (‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1)
          ≤ ∫⁻ y in Q, ENNReal.ofReal (1 + η) * (ENNReal.ofReal (lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) pq).det|) *
              ENNReal.ofReal (‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ ^ 2 *
                (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y))) := setLIntegral_mono' hQm hpw
        _ = ENNReal.ofReal (1 + η) * ∫⁻ y in Q, ENNReal.ofReal (lam n ^ 4 * |(frameLeftRightMulConj (e n) (z n) pq).det|) *
              ENNReal.ofReal (‖χ n (rescalingMap (e n) (z n) (lam n) pq y)‖ ^ 2 *
                (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (1 + η) * ∫⁻ x in rescalingMap (e n) (z n) (lam n) pq '' Q,
              ENNReal.ofReal (‖χ n x‖ ^ 2 * (e n).volumeDensity x) := by
            congr 1
            exact (lintegral_image_affine_eq (z n) (lam n) (frameLeftRightMulConj (e n) (z n) pq) hLi (hscl.scale_pos n) hQm
              (fun x => ENNReal.ofReal (‖χ n x‖ ^ 2 * (e n).volumeDensity x))).symm
        _ ≤ ENNReal.ofReal (1 + η) * ENNReal.ofReal 1 := by gcongr; exact hL2n _ hψQ hψQU
        _ = ENNReal.ofReal (1 + η) := by rw [ENNReal.ofReal_one, mul_one]
    show (∫ y in Q, ‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1) ≤ 1 + η
    by_cases hi : IntegrableOn (fun y => ‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1) Q
    · have h0 : 0 ≤ᵐ[volume.restrict Q] fun y => ‖rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n) y‖ ^ 2 * 1 :=
        ae_of_all _ fun y => by positivity
      rw [← ENNReal.ofReal_le_ofReal_iff (by linarith), ofReal_integral_eq_lintegral_ofReal hi h0]
      exact hlint
    · rw [integral_undef hi]; linarith
  have hSe' : TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat :=
    (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) univ _ Frame.flat).1 l hrfr).2.2.2.2 Kᶜ (subset_univ _) hKc
  obtain ⟨hcM, -⟩ := (Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l Kᶜ
    (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat
    (fun n => gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)) A0
    (isSmoothOn_flat _ hKc) hSe' hvc.tendstoSmoothLocally_gaugeTransform
  have hΦ : TendstoSmoothLocally (l : Filter ι) univ (fun _ => ⇑(gammaContraction P)) ⇑(gammaContraction P) :=
    ((Fact.out : TendstoSmoothLocallyClosureProperties) ι (Fin 4 → (V →L[ℝ] V)) (V →L[ℝ] V) ℝ ℝ l univ).2.1 _ isOpen_univ
      (gammaContraction P).contDiff.contDiffOn
  obtain ⟨c1, -, -, -, -, c6, -⟩ := (Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (Fin 4 → (V →L[ℝ] V)) (V →L[ℝ] V) ℝ l Kᶜ
  have hSb : TendstoSmoothLocally (l : Filter ι) (univ \ K)
      (fun n => zerothOrderAdjointPart P (rescaledFrame (e n) (z n) (lam n) pq)
        (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)))
      (zerothOrderAdjointPart P Frame.flat A0) := by
    rw [hdiff]; simp only [zerothOrderAdjointPart_eq]
    exact c6 _ _ univ _ _ hcM hΦ (mapsTo_univ _ _)
  have hb' : ContDiffOn ℝ ∞ (zerothOrderAdjointPart P Frame.flat A0) univ := by
    have hc0 := ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) ℝ ℝ l univ).2.1 Frame.flat isOpen_univ
      contDiffOn_const
    have hcA := ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ℝ ℝ l univ).2.1 A0 isOpen_univ hA0.contDiffOn
    obtain ⟨hcM0, -⟩ := (Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l univ (fun _ => Frame.flat)
      Frame.flat (fun _ => A0) A0 (isSmoothOn_flat _ isOpen_univ) hc0 hcA
    rw [zerothOrderAdjointPart_eq]; exact (gammaContraction P).contDiff.comp_contDiffOn hcM0.contDiffOn
  have hneg : TendstoSmoothLocally (l : Filter ι) univ (fun _ => fun w : V => -w) fun w : V => -w :=
    ((Fact.out : TendstoSmoothLocallyClosureProperties) ι V V ℝ ℝ l univ).2.1 _ isOpen_univ contDiff_neg.contDiffOn
  obtain ⟨d1, -, -, -, -, d6, -⟩ := (Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace V V ℝ l Kᶜ
  have hSh : TendstoSmoothLocally (l : Filter ι) (univ \ K) (fun n => firstOrderOperatorWithPotential (rescaledFrame (e n) (z n) (lam n) pq) P.adjointSymbol
      (zerothOrderAdjointPart P (rescaledFrame (e n) (z n) (lam n) pq)
        (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)))
      (rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n))) 0 := by
    rw [hdiff]
    have h1 := d6 _ _ univ _ _ hword hneg (mapsTo_univ _ _)
    refine d1 _ _ _ _ h1 (fun x _ => by simp) fun x hx => ?_
    obtain ⟨ρ, hρ, hev'⟩ := hloc x hx
    exact ⟨ρ, hρ, hev'.mono fun n hn => hn.2⟩
  have hsm : ∀ x ∈ univ \ K, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι),
      ContDiffOn ℝ ∞ (rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n)) (ball x ρ) := by
    intro x hx
    rw [hdiff] at hx
    obtain ⟨ρ, hρ, hev'⟩ := hloc x hx
    exact ⟨ρ, hρ, hev'.mono fun n hn => hn.1⟩
  obtain ⟨u', hu'sm, hu'conv, hu'eq, hu'int, -⟩ := (Fact.out : LocalLimitOffFinite) V V P.adjointSymbol ι l univ K
    (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat
    (fun n => zerothOrderAdjointPart P (rescaledFrame (e n) (z n) (lam n) pq)
        (gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)))
    (zerothOrderAdjointPart P Frame.flat A0) 0 (fun n => rescaledSection P (e n) (z n) (lam n) pq (g n) (χ n)) (fun _ => 1) 1 hCl hK
    (isSmoothOn_flat _ isOpen_univ) (hdiff ▸ hSe') hSb hb' hSh contDiffOn_const hsm continuousOn_const
    (fun _ _ => one_pos) hL2
  refine ⟨u', ⟨contDiffOn_univ.1 hu'sm, fun y => ?_, ?_⟩, ?_⟩
  · have := hu'eq y (mem_univ _)
    rw [firstOrderOperator_eq_neg_chiralOperatorAdjoint] at this
    simpa using this
  · simpa using integrableOn_univ.1 hu'int
  · rw [← hdiff]; exact hu'conv

end BubbleRescaledLimit
end MonopoleEquations
