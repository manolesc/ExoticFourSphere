import MonopoleEquations.QuasiCharts.LogCosPotential
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace LogCosPotential

theorem hasDerivAt_arctanSinh (n : ℝ) : HasDerivAt arctanSinh (1 / Real.cosh n) n := by
  have h := (Real.hasDerivAt_arctan (Real.sinh n)).comp n (Real.hasDerivAt_sinh n)
  have hc : 0 < Real.cosh n := Real.cosh_pos n
  have e : 1 / (1 + Real.sinh n ^ 2) * Real.cosh n = 1 / Real.cosh n := by
    rw [← Real.cosh_sq']; field_simp
  rw [e] at h
  exact h

theorem contDiff_arctanSinh : ContDiff ℝ ∞ arctanSinh :=
  Real.contDiff_arctan.comp Real.contDiff_sinh

theorem cos_arctanSinh (n : ℝ) : Real.cos (arctanSinh n) = 1 / Real.cosh n := by
  rw [arctanSinh, Real.cos_arctan, ← Real.cosh_sq' n, Real.sqrt_sq (Real.cosh_pos n).le]

theorem abs_arctanSinh_lt (n : ℝ) : |arctanSinh n| < π / 2 :=
  abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

theorem holomorphicCoord_mem_potentialDomain {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (c : RealFourSpace → ℝ) (x : RealFourSpace) : holomorphicCoord l ε c x ∈ potentialDomain l ε := by
  refine ⟨show |l * (arctanSinh (x 0) / l)| < π / 2 from ?_, show |ε * (arctanSinh (x 2) / ε)| < π / 2 from ?_⟩
  · rw [mul_div_cancel₀ _ hl.ne']
    exact abs_arctanSinh_lt _
  · rw [mul_div_cancel₀ _ hε.ne']
    exact abs_arctanSinh_lt _

theorem hasFDerivAt_toLp_pi {f : Fin 4 → RealFourSpace → ℝ} {f' : Fin 4 → (RealFourSpace →L[ℝ] ℝ)} {y : RealFourSpace}
    (h : ∀ i, HasFDerivAt (f i) (f' i) y) :
    HasFDerivAt (fun x => (WithLp.toLp 2 (fun i => f i x) : RealFourSpace)) (piLpCLM f') y := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  have : PiLp.proj 2 (fun _ : Fin 4 => ℝ) i ∘L piLpCLM f' = f' i := by
    ext v; simp [piLpCLM]
  rw [this]
  simpa using (h i)

theorem hasFDerivAt_holomorphicCoord {l ε : ℝ} {c : RealFourSpace → ℝ} {c' : RealFourSpace →L[ℝ] ℝ} {y : RealFourSpace} (hc : HasFDerivAt c c' y) :
    HasFDerivAt (holomorphicCoord l ε c) (piLpCLM ![(1 / Real.cosh (y 0) / l) • piLpProj ℝ 0, piLpProj ℝ 1 - c',
      (1 / Real.cosh (y 2) / ε) • piLpProj ℝ 2, piLpProj ℝ 3]) y := by
  refine hasFDerivAt_toLp_pi (f := fun i x => ![arctanSinh (x 0) / l, x 1 - c x, arctanSinh (x 2) / ε, x 3] i) ?_
  intro i
  fin_cases i
  · exact ((hasDerivAt_arctanSinh (y 0)).div_const l).comp_hasFDerivAt y (piLpProj ℝ 0).hasFDerivAt
  · exact (piLpProj ℝ 1).hasFDerivAt.sub hc
  · exact ((hasDerivAt_arctanSinh (y 2)).div_const ε).comp_hasFDerivAt y (piLpProj ℝ 2).hasFDerivAt
  · exact (piLpProj ℝ 3).hasFDerivAt

theorem contDiffAt_holomorphicCoord {l ε : ℝ} {c : RealFourSpace → ℝ} {y : RealFourSpace} (hc : ContDiffAt ℝ ∞ c y) :
    ContDiffAt ℝ ∞ (holomorphicCoord l ε c) y := by
  have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : RealFourSpace => x j) := fun j => contDiff_piLp_apply (p := 2) (i := j)
  have h0 : ContDiffAt ℝ ∞ (fun x : RealFourSpace => arctanSinh (x 0) / l) y :=
    ((contDiff_arctanSinh.comp (hp 0)).contDiffAt).div_const l
  have h1 : ContDiffAt ℝ ∞ (fun x : RealFourSpace => x 1 - c x) y := (hp 1).contDiffAt.sub hc
  have h2 : ContDiffAt ℝ ∞ (fun x : RealFourSpace => arctanSinh (x 2) / ε) y :=
    ((contDiff_arctanSinh.comp (hp 2)).contDiffAt).div_const ε
  have h3 : ContDiffAt ℝ ∞ (fun x : RealFourSpace => x 3) y := (hp 3).contDiffAt
  have hs : ∀ i, ContDiffAt ℝ ∞ (fun x : RealFourSpace => ![arctanSinh (x 0) / l, x 1 - c x, arctanSinh (x 2) / ε, x 3] i) y := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact contDiffAt_piLp' (p := 2) hs

theorem continuous_evenCoordsToComplex (hM : IsModelMetric) : Continuous evenCoordsToComplex := by
  obtain ⟨L, hL, -, -⟩ := hM.exists_clm_eq_projection
  have : evenCoordsToComplex = L := funext fun x => (hL x).symm
  rw [this]; exact L.continuous

theorem eventually_lt_norm_evenCoordsToComplex {x : RealFourSpace} {r : ℝ} (hM : IsModelMetric) (hx : r < ‖evenCoordsToComplex x‖) : ∀ᶠ y in 𝓝 x, r < ‖evenCoordsToComplex y‖ :=
  ((continuous_norm.comp (continuous_evenCoordsToComplex hM)).tendsto x).eventually (lt_mem_nhds hx)

theorem modelCoordinate_eventuallyEq_id (hZ : IsRadialChange) {z : ℂ} (hz : 1 / 4 < ‖z‖) : modelCoordinate =ᶠ[𝓝 z] id := by
  filter_upwards [(continuous_norm.tendsto z).eventually (lt_mem_nhds hz)] with w hw
  exact hZ.eq_self_of_le_norm w hw.le

theorem modelCoordDeriv_of_one_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (k : ℤ) {y : RealFourSpace} (hy : 1 < ‖evenCoordsToComplex y‖) :
    modelCoordDeriv k y = piLpCLM ![piLpProj ℝ 0, piLpProj ℝ 1 - (2 * k / 3 : ℝ) • argOneForm y, piLpProj ℝ 2, piLpProj ℝ 3] := by
  have h0 : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) y = piLpProj ℝ 0 := by
    have hev : (fun y => (modelCoordinate (evenCoordsToComplex y)).re) =ᶠ[𝓝 y] (piLpProj ℝ 0 : RealFourSpace → ℝ) := by
      filter_upwards [eventually_lt_norm_evenCoordsToComplex hM (r := 1 / 4) (by linarith)] with w hw
      show (modelCoordinate (evenCoordsToComplex w)).re = w 0
      rw [hZ.eq_self_of_le_norm _ hw.le]; rfl
    rw [hev.fderiv_eq, (piLpProj ℝ 0).fderiv]
  have h2 : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) y = piLpProj ℝ 2 := by
    have hev : (fun y => (modelCoordinate (evenCoordsToComplex y)).im) =ᶠ[𝓝 y] (piLpProj ℝ 2 : RealFourSpace → ℝ) := by
      filter_upwards [eventually_lt_norm_evenCoordsToComplex hM (r := 1 / 4) (by linarith)] with w hw
      show (modelCoordinate (evenCoordsToComplex w)).im = w 2
      rw [hZ.eq_self_of_le_norm _ hw.le]; rfl
    rw [hev.fderiv_eq, (piLpProj ℝ 2).fderiv]
  simp only [modelCoordDeriv]
  rw [h0, h2]

theorem scaledModelFrame_apply_of_one_lt_norm (hZ : IsRadialChange) (hM : IsModelMetric) (l ε : ℝ) {y : RealFourSpace} (hy : 1 < ‖evenCoordsToComplex y‖) (v : RealFourSpace) (i : Fin 4) :
    scaledModelFrame l ε (complexToEvenCoords (modelCoordinate (evenCoordsToComplex y))) v i =
      ![1, (l * Real.cosh (y 0))⁻¹, 1, (ε * Real.cosh (y 2))⁻¹] i * v i := by
  have hz : modelCoordinate (evenCoordsToComplex y) = evenCoordsToComplex y := hZ.eq_self_of_le_norm _ (by linarith)
  obtain ⟨_, _, _, hpz⟩ := hM.exists_clm_eq_projection
  obtain ⟨hs, hP, hQ⟩ := hM.eq_of_one_le_norm (evenCoordsToComplex y) hy.le
  have hw : evenCoordsToComplex (complexToEvenCoords (modelCoordinate (evenCoordsToComplex y))) = evenCoordsToComplex y := by rw [hz, hpz]
  have e : scaledModelFrame l ε (complexToEvenCoords (modelCoordinate (evenCoordsToComplex y))) v i = ![Real.exp (-logConformalFactor (evenCoordsToComplex y)), (l * coshReWeight (evenCoordsToComplex y))⁻¹,
      Real.exp (-logConformalFactor (evenCoordsToComplex y)), (ε * coshImWeight (evenCoordsToComplex y))⁻¹] i * v i := by
    simp [scaledModelFrame, hw]
  rw [e, hs, hP, hQ]
  fin_cases i <;> simp [evenCoordsToComplex]

theorem fderiv_holomorphicCoord_comp_adaptedFrame (hZ : IsRadialChange) (hM : IsModelMetric) (hFA : AdaptedChartFrameProperties) (hL : OrthogonalComplexStructureFacts) (hLev : ComplexSecondDerivCalculus) (hI : InverseSqrtProperties)
    (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {c : RealFourSpace → ℝ} {y : RealFourSpace} (hy : 1 < ‖evenCoordsToComplex y‖)
    (hc : HasFDerivAt c ((2 * k / 3 : ℝ) • argOneForm y) y) :
    fderiv ℝ (holomorphicCoord l ε c) y ∘L adaptedFrame k l ε y = potentialFrame (logCosPotential l ε) (holomorphicCoord l ε c y) := by
  have hyA : y ∈ adaptedDomain := fun h0 => by
    have : ‖evenCoordsToComplex y‖ = 0 := by rw [show evenCoordsToComplex y = 0 from h0, norm_zero]
    linarith
  have hinv := ((hFA k).1 y hyA).1
  have hPP : ∀ w, modelCoordDeriv k y ((modelCoordDeriv k y).inverse w) = w := fun w => by
    have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T w) hinv.self_comp_inverse
    simpa using this
  have hD : fderiv ℝ (holomorphicCoord l ε c) y =
      diagonalCLM ![1 / Real.cosh (y 0) / l, 1, 1 / Real.cosh (y 2) / ε, 1] ∘L modelCoordDeriv k y := by
    rw [(hasFDerivAt_holomorphicCoord hc).fderiv, modelCoordDeriv_of_one_lt_norm hZ hM k hy]
    ext v i
    fin_cases i <;> simp [diagonalCLM, piLpCLM]
  rw [hD]
  ext v i
  have hw := holomorphicCoord_mem_potentialDomain hl hε c y
  simp only [ContinuousLinearMap.comp_apply, adaptedFrame, hPP, diagonalCLM_apply, scaledModelFrame_apply_of_one_lt_norm hZ hM l ε hy,
    potentialFrame_logCosPotential_apply hL hLev hI hl hε hw]
  have hc0 := Real.cosh_pos (y 0)
  have hc2 := Real.cosh_pos (y 2)
  fin_cases i
  · show 1 / Real.cosh (y 0) / l * (1 * v 0) = Real.cos (l * (arctanSinh (y 0) / l)) / l * v 0
    rw [mul_div_cancel₀ _ hl.ne', cos_arctanSinh]; ring
  · show 1 * ((l * Real.cosh (y 0))⁻¹ * v 1) = Real.cos (l * (arctanSinh (y 0) / l)) / l * v 1
    rw [mul_div_cancel₀ _ hl.ne', cos_arctanSinh]; field_simp
  · show 1 / Real.cosh (y 2) / ε * (1 * v 2) = Real.cos (ε * (arctanSinh (y 2) / ε)) / ε * v 2
    rw [mul_div_cancel₀ _ hε.ne', cos_arctanSinh]; ring
  · show 1 * ((ε * Real.cosh (y 2))⁻¹ * v 3) = Real.cos (ε * (arctanSinh (y 2) / ε)) / ε * v 3
    rw [mul_div_cancel₀ _ hε.ne', cos_arctanSinh]; field_simp

end LogCosPotential
end TubeModelGeometry
end MonopoleEquations
