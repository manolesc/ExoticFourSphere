import MonopoleEquations.NeckSplicingLimits.AnnulusDecayBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open NeckDecayBound

theorem adjointSolutionNeckDecay_holds [Fact AnnulusDecayEstimate] [Fact SpinorSecondOrderCurvatureIdentities] [Fact GaugeConnectionIdentities] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact NeckEstimates]
    [Fact TwoFormDecomposition] [Fact UniformContDiffBoundClosure] [Fact CovariantDerivCommutatorIdentities] [Fact CovariantCoordinateBounds] : AdjointSolutionNeckDecay := by
  intro r s V _ _ _ P τ hP ι l C K e A j x₀ R₀ e' hLF z lam ρ χ h K' hz hev hneck hin hout
  have hWS : SpinorSecondOrderCurvatureIdentities := Fact.out
  have hGC : GaugeConnectionIdentities := Fact.out
  have hFA : TwoFormDecomposition := Fact.out
  have hCl : IsAnticommutingSymbol P.adjointSymbol := ((Fact.out : DeformationOperatorIsCovariantFirstOrder) r s V P τ hP).2.2.1
  obtain ⟨ε, b₀, Cc, hε, hb₀, hCc, hCD⟩ := (Fact.out : AnnulusDecayEstimate) (K 1)
  have hR₀ := hLF.radius_pos_and_le_one.1
  have hFUB : UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x₀ R₀) e := fun k =>
    ⟨K k, hLF.eventually_controlled.mono fun n hc => ⟨(hc.jetDensityInequalities 0).frame_isSmoothOn, hc.frameBoundedOn k⟩⟩
  obtain ⟨S, hS0, hSev⟩ := exists_bound_scalarCurvature_connectionCoeff (l := (l : Filter ι)) (ball x₀ R₀) isOpen_ball hFUB
  have hpos : ∀ᶠ n in (l : Filter ι), 0 < lam n ∧ 0 < ρ n := hev.mono fun n h => ⟨h.1, h.2.1⟩
  obtain ⟨θ₀, hθ₀, hNC⟩ := ((Fact.out : NeckEstimates) ι l (fun n x => √(j n 0 x)) z lam ρ hpos hneck).1
  refine ⟨1/4, by norm_num, fun η hη => ?_⟩
  set c0 := (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set η' := ε / (4 * (c0 + 1)) with hη'
  have hη'pos : 0 < η' := by positivity
  have hη'c : c0 * (2 * η') ≤ ε / 2 := by
    rw [hη']
    have : c0 * (2 * (ε / (4 * (c0 + 1)))) = ε / 2 * (c0 / (c0 + 1)) := by field_simp; ring
    rw [this]
    have : c0 / (c0 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  obtain ⟨Rn, hRn, δn, hδn, hNb⟩ := hNC θ₀ ⟨hθ₀, le_rfl⟩ η' hη'pos
  obtain ⟨R₁, hR₁⟩ := hin
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := hout
  set B := max K' 0 + (∑ i, ‖P.symbol i‖) * √(max K' 0) * (1 + 2 * η') with hB
  have hB0 : 0 ≤ B := by positivity
  set R := max Rn R₁ with hR
  have hRpos : 0 < R := lt_of_lt_of_le hRn (le_max_left _ _)
  set δ := min (min (min δn δ₁) (min b₀ 1)) (min (R₀ / 4) (min (ε / (16 * S + 16))
    (η / (2 * (Cc * B + 1))))) with hδdef
  have hδpos : 0 < δ := by
    simp only [hδdef, lt_min_iff]
    refine ⟨⟨⟨hδn, hδ₁⟩, hb₀, one_pos⟩, by positivity, by positivity, by positivity⟩
  have hδa : δ ≤ δn := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδc : δ ≤ b₀ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδe : δ ≤ R₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδf : δ ≤ ε / (16 * S + 16) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ ≤ η / (2 * (Cc * B + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδS : δ * (16 * S + 16) ≤ ε := (le_div_iff₀ (by positivity)).1 hδf
  have hδη : δ * (2 * (Cc * B + 1)) ≤ η := (le_div_iff₀ (by positivity)).1 hδg
  obtain ⟨Mi, hMi⟩ := hR₁ R (le_max_right _ _)
  obtain ⟨Mo, hMo⟩ := hδ₁' δ ⟨hδpos, hδb⟩
  set m := max Mi 0 * R ^ 2 + max Mo 0 * δ ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  set X := 2 * Cc * m / η with hX
  have hX0 : 0 ≤ X := by positivity
  set T := max 1 (X ^ 4) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTc : Cc * m ≤ η / 2 * T ^ (1/4 : ℝ) := by
    have h1 : X ≤ T ^ (1/4 : ℝ) := by
      have h2 : (X ^ 4) ^ (1/4 : ℝ) = X := by
        rw [show (1/4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hX0 (by norm_num)
      rw [← h2]
      exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num)
    have : Cc * m = η / 2 * X := by rw [hX]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨T * R, by positivity, δ / T, by positivity, ?_⟩
  filter_upwards [hev, hLF.eventually_controlled, hSev, hz (ball_mem_nhds x₀ (half_pos hR₀)),
    hNb R (le_max_left _ _) δ ⟨hδpos, hδa⟩, hMi, hMo] with n hn hc hSn hzn hnb hmi hmo
  exact norm_le_neckWeight_div_sq_of_chiralOperatorAdjoint P hP hWS hGC hFA hCl hCD hCc (hc.jetDensityInequalities 0).frame_isSmoothOn (hc.frameBoundedOn 1) hc.contDiffOn hn.2.2.2.1
    (fun y hy => hc.iteratedDerivNormSq_fieldStrength_le 0 y hy) (fun y hy => (hc.jetDensityInequalities 0).nonneg 0 y hy) hn.2.2.2.2.2 hSn hS0 hzn
    hn.1 hn.2.1 hn.2.2.1 hRpos hδpos hδd hδc hδe hδS hδη hη'c hη'pos.le hθ₀ hnb hmi hmo hT1 hTc hη

instance instFactAdjointSolutionNeckDecay
    [Fact AnnulusDecayEstimate] [Fact SpinorSecondOrderCurvatureIdentities] [Fact GaugeConnectionIdentities] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact NeckEstimates]
    [Fact TwoFormDecomposition] [Fact UniformContDiffBoundClosure] [Fact CovariantDerivCommutatorIdentities] [Fact CovariantCoordinateBounds] : Fact AdjointSolutionNeckDecay := ⟨adjointSolutionNeckDecay_holds⟩

end MonopoleEquations
