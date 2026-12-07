import MonopoleEquations.NeckMetricEstimates.InitialFrameComplexStructure
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

theorem frameChangeDerivative_congr_target {e e₁ e₂ : Frame} {φ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (h : e₁ (φ u) = e₂ (φ u)) :
    frameChangeDerivative e e₁ φ u = frameChangeDerivative e e₂ φ u := by
  simp only [frameChangeDerivative, Frame.coframe, h]

theorem iteratedFDerivBoundedOn_congr {f g : RealFourSpace → ℝ} {T : Set RealFourSpace} {k : ℕ} {C : ℝ} (h : IteratedFDerivBoundedOn f T k C) (hT : IsOpen T)
    (heq : ∀ x ∈ T, g x = f x) : IteratedFDerivBoundedOn g T k C := by
  intro x hx j hj
  have : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hT.mem_nhds hx) heq
  rw [(this.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h x hx j hj

theorem hasQuasiChart_of_frame_bounds (K : BubblingData) (p : ℝ) (sg : ℝ → ℝ) (x₀ : RealFourSpace) (C CB : ℝ) (kv : Prop) (φ : RealFourSpace → RealFourSpace) (e' : Frame)
    (f' : RealFourSpace → ℝ) (h0 : φ 0 = x₀) (hφ : ContDiffOn ℝ ∞ φ (ball 0 1)) (hmaps : MapsTo φ (ball 0 1) (K.gluingRegion p))
    (hsm : e'.IsSmoothOn (ball 0 1)) (hlink : ∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (K.frameOfSchedule p sg) φ x) True)
    (hFB : FrameBoundedOn e' (ball 0 1) 12 C) (hFun : IteratedFDerivBoundedOn f' (ball 0 1) 12 C)
    (hf : ∀ x ∈ ball (0 : RealFourSpace) 1, K.logVolumeRatioOfSchedule p sg (φ x) = f' x)
    (hkv : kv → (∀ᶠ y in 𝓝 x₀, K.interpolationWeight p y = 1) → e'.IsApproxParallelComplexStructureAt (K.logVolumeRatioOfSchedule p sg ∘ φ) 0 0)
    (hmult : ∃ (n : ℕ) (m : ℝ), MultiplicityLe (Quot.mk K.DeckRelated ∘ φ) (ball 0 1) n ∧ (n : ℝ) ≤ (1 + BubblingData.height x₀) * m ∧
      K.BaseMultiplicityBound CB (sg (BubblingData.height x₀)) (realFourSpaceToComplexPair x₀).2 m)
    (hLam : ∀ a, ContDiffOn ℝ ∞ (K.logScales p a ∘ φ) (ball 0 1) ∧
      IteratedFDerivBoundedOn (fun x => K.logScales p a (φ x) - K.logScales p a x₀) (ball 0 1) 12 C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (K.logScales p a ∘ φ) x‖ ≤ 1 / 10 ^ 6)
    (hnn : ∀ σ, K.baseData.deformationTime ≤ σ → (∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = σ) → ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j k,
      |((K.baseData.baseData σ).coord ((realFourSpaceToComplexPair (φ x)).2 + K.gluing.torusLattice j k)).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
        IsSmoothNear (K.stripCoord σ j k ∘ φ) x ∧ ‖fderiv ℝ (K.stripCoord σ j k ∘ φ) x‖ ≤ 1 / 10 ^ 6) :
    K.HasQuasiChart p sg x₀ C CB kv :=
  ⟨φ, e', h0, hφ, hmaps, hsm, hlink, hFB, iteratedFDerivBoundedOn_congr hFun isOpen_ball (fun x hx => hf x hx), hkv, hmult,
    hLam, hnn⟩

variable {κ A CB r c : ℝ}

theorem height_chartMap_pos (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hr : 0 < r) (hCB : 1 ≤ CB) (ξ : RealFourSpace)
    (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : 0 < BubblingData.height (I.chartMap ξ) := by
  have h1 := (hS.2.2.2.1 hξ).2.1
  have h2 := hG.constant_div_radius_le
  have : 0 < 10 * CB / r := by positivity
  linarith

theorem normalizedHeightRatio_eq (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hr : 0 < r) (hCB : 1 ≤ CB) (ξ : RealFourSpace)
    (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : normalizedHeightRatio I ξ = BubblingData.height (I.chartMap ξ) / I.centerHeight := by
  have h1 := height_chartMap_pos I hG hS hr hCB ξ hξ
  have h2 := (scale_pos_and_centerHeight_pos_of_isAdmissible I hG hr hCB).2
  simp only [normalizedHeightRatio, BubblingData.logScales, Matrix.cons_val_zero]
  show Real.exp (Real.log (BubblingData.height (I.chartMap ξ)) - Real.log I.centerHeight) = _
  rw [← Real.log_div h1.ne' h2.ne', Real.exp_log (div_pos h1 h2)]

theorem normalizedHeightRatio_mem_Icc (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hCB : 1 ≤ CB)
    (ξ : RealFourSpace) (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : normalizedHeightRatio I ξ ∈ Icc (1 / 2 : ℝ) 2 ∧ |normalizedHeightRatio I ξ - 1| ≤ 2 * r := by
  rw [normalizedHeightRatio_eq I hG hS hr hCB ξ hξ]
  have h := ((hS.2.2.2.2 ξ hξ).1)
  have := abs_le.mp h
  exact ⟨⟨by linarith, by linarith⟩, h⟩

theorem height_chartMap_mem_Icc (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hr : 0 < r) (hr1 : r ≤ 1 / 10) (hCB : 1 ≤ CB)
    (ξ : RealFourSpace) (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : BubblingData.height (I.chartMap ξ) ∈ Icc (I.centerHeight / 2) (2 * I.centerHeight) := by
  have h2 := (scale_pos_and_centerHeight_pos_of_isAdmissible I hG hr hCB).2
  have h := (normalizedHeightRatio_mem_Icc I hG hS hr hr1 hCB ξ hξ).1
  rw [normalizedHeightRatio_eq I hG hS hr hCB ξ hξ] at h
  obtain ⟨h3, h4⟩ := h
  rw [le_div_iff₀ h2] at h3; rw [div_le_iff₀ h2] at h4
  exact ⟨by linarith, by linarith⟩

theorem le_baseDepth_chartMap_of_cusp (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hCB : 1 ≤ CB)
    (hcusp : 2 * (I.bubblingData.constants.lengthOffset + CB) ≤ I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth I.center) (ξ : RealFourSpace) (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    CB ≤ I.bubblingData.baseDepth (I.chartMap ξ) := by
  have hA : 1 ≤ I.bubblingData.constants.lengthOffset := hG.numericalHypotheses_and_params_eq.1.1
  have hx := hS.2.2.2.1 hξ
  have hbe0 : 0 ≤ I.bubblingData.baseDepth (I.chartMap ξ) := (hG.depth_bounds_and_isOpen.1 _ hx.1).1
  have h := ((hS.2.2.2.2 ξ hξ).2.2.2.2 1).2.2
  simp only [BubblingData.logScales, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have hp1 : 0 < I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (I.chartMap ξ) := by linarith
  have hp2 : 0 < I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth I.center := by linarith
  rw [← Real.log_div hp1.ne' hp2.ne'] at h
  have h3 := (abs_le.mp h).1
  have h4 : Real.exp (-(1 / 10 ^ 6)) ≤ (I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (I.chartMap ξ)) / (I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth I.center) := by
    rw [← Real.exp_log (div_pos hp1 hp2)]; exact Real.exp_le_exp.mpr h3
  have h5 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 10 ^ 6)) := by
    have := Real.add_one_le_exp (-(1 / 10 ^ 6 : ℝ)); linarith
  rw [le_div_iff₀ hp2] at h4
  nlinarith

end MonopoleEquations.SeamChartEstimates
