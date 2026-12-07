import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionInvariance

theorem toQuaternion_sub (x y : RealFourSpace) : toQuaternion (x - y) = toQuaternion x - toQuaternion y := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (x : RealFourSpace) : toQuaternion (c • x) = c • toQuaternion x := by ext <;> simp [toQuaternion]

theorem toQuaternion_leftRightMulCLM_one (hM : ConstantCurvatureModels) (p : ℍ) (y : RealFourSpace) : toQuaternion (leftRightMulCLM p 1 y) = p * toQuaternion y := by
  rw [hM.toQuaternion_ofQuaternion.2.2.2.1]; simp

theorem leftRightMulCLM_one_eq_ofQuaternion (hM : ConstantCurvatureModels) (p : ℍ) (y : RealFourSpace) : leftRightMulCLM p 1 y = ofQuaternion (p * toQuaternion y) := by
  rw [← toQuaternion_leftRightMulCLM_one hM, hM.toQuaternion_ofQuaternion.2.1]

theorem eq_of_toQuaternion_eq (hM : ConstantCurvatureModels) {y z : RealFourSpace} (h : toQuaternion y = toQuaternion z) : y = z := by
  rw [← hM.toQuaternion_ofQuaternion.2.1 y, h, hM.toQuaternion_ofQuaternion.2.1]

theorem leftRightMulCLM_mul_one (hM : ConstantCurvatureModels) (p q : ℍ) (y : RealFourSpace) :
    leftRightMulCLM (p * q) 1 y = leftRightMulCLM p 1 (leftRightMulCLM q 1 y) := by
  apply eq_of_toQuaternion_eq hM; simp only [toQuaternion_leftRightMulCLM_one hM, mul_assoc]

theorem leftRightMulCLM_one_one (hM : ConstantCurvatureModels) (y : RealFourSpace) : leftRightMulCLM 1 1 y = y :=
  eq_of_toQuaternion_eq hM (by simp [toQuaternion_leftRightMulCLM_one hM])

theorem leftRightMulCLM_one_ne_zero (hM : ConstantCurvatureModels) {p : ℍ} {y : RealFourSpace} (hp : ‖p‖ = 1) (hy : y ≠ 0) :
    leftRightMulCLM p 1 y ≠ 0 := by
  intro h
  have h1 := congrArg norm (toQuaternion_leftRightMulCLM_one hM p y)
  rw [hM.toQuaternion_ofQuaternion.2.2.1, h, norm_zero, norm_mul, hp, one_mul, hM.toQuaternion_ofQuaternion.2.2.1] at h1
  exact hy (norm_eq_zero.1 h1.symm)

theorem mul_star_eq_one_of_norm_eq_one {b : ℍ} (hb : ‖b‖ = 1) : b * star b = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hb]; simp

theorem re_sub_one_eq_of_norm_eq_one {h : ℍ} (hh : ‖h‖ = 1) : (h - 1).re = -‖h - 1‖ ^ 2 / 2 := by
  have h1 : Quaternion.normSq h = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hh]; norm_num
  have h2 : ‖h - 1‖ ^ 2 = Quaternion.normSq (h - 1) := by
    rw [Quaternion.normSq_eq_norm_mul_self]; ring
  rw [h2]
  rw [Quaternion.normSq_def'] at h1 ⊢
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  nlinarith

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def IsUnitQuaternionInvariant (f : RealFourSpace → W) (h : ℍ) : Prop := ‖h‖ = 1 ∧ ∀ y, y ≠ 0 → f (leftRightMulCLM h 1 y) = f y

theorem isUnitQuaternionInvariant_mul_star (hM : ConstantCurvatureModels) {f : RealFourSpace → W} {a b : ℍ} (ha : IsUnitQuaternionInvariant f a) (hb : IsUnitQuaternionInvariant f b) :
    IsUnitQuaternionInvariant f (a * star b) := by
  refine ⟨by rw [norm_mul, norm_star, ha.1, hb.1, one_mul], fun y hy => ?_⟩
  have hsb : ‖star b‖ = 1 := by rw [norm_star, hb.1]
  have hz := leftRightMulCLM_one_ne_zero hM hsb hy
  rw [leftRightMulCLM_mul_one hM, ha.2 _ hz, ← hb.2 _ hz, ← leftRightMulCLM_mul_one hM, mul_star_eq_one_of_norm_eq_one hb.1, leftRightMulCLM_one_one hM]

theorem exists_isUnitQuaternionInvariant_near_one (hM : ConstantCurvatureModels) {f : RealFourSpace → W} (hinf : {h : ℍ | IsUnitQuaternionInvariant f h}.Infinite)
    {ε : ℝ} (hε : 0 < ε) : ∃ h, IsUnitQuaternionInvariant f h ∧ h ≠ 1 ∧ ‖h - 1‖ < ε := by
  have hsub : {h : ℍ | IsUnitQuaternionInvariant f h} ⊆ sphere (0 : ℍ) 1 := fun h hh => by simpa using hh.1
  obtain ⟨x, -, hx⟩ := hinf.exists_accPt_of_subset_isCompact (isCompact_sphere 0 1) hsub
  have key : ∀ δ > 0, ∃ a, IsUnitQuaternionInvariant f a ∧ a ≠ x ∧ dist a x < δ := by
    intro δ hδ
    obtain ⟨a, ⟨h1, h2⟩, h3⟩ := accPt_iff_nhds.1 hx (ball x δ) (ball_mem_nhds x hδ)
    exact ⟨a, h2, h3, h1⟩
  obtain ⟨a, ha, hax, hda⟩ := key (ε / 2) (by positivity)
  have hpos : 0 < dist a x := dist_pos.2 hax
  obtain ⟨b, hb, -, hdb⟩ := key (min (ε / 2) (dist a x)) (lt_min (by positivity) hpos)
  have hab : a ≠ b := by
    rintro rfl
    exact absurd (lt_of_lt_of_le hdb (min_le_right _ _)) (lt_irrefl _)
  have hn : ‖a * star b - 1‖ = dist a b := by
    have : a * star b - 1 = (a - b) * star b := by rw [sub_mul, mul_star_eq_one_of_norm_eq_one hb.1]
    rw [this, norm_mul, norm_star, hb.1, mul_one, dist_eq_norm]
  refine ⟨a * star b, isUnitQuaternionInvariant_mul_star hM ha hb, ?_, ?_⟩
  · intro h
    rw [h, sub_self, norm_zero] at hn
    exact hab (dist_eq_zero.1 hn.symm)
  · rw [hn]
    have h1 := lt_of_lt_of_le hdb (min_le_left _ _)
    have h2 := dist_triangle_right a b x
    linarith

theorem exists_imaginary_fderiv_leftRightMulCLM_eq_zero (hM : ConstantCurvatureModels) (f : RealFourSpace → W) (hd : DifferentiableOn ℝ f {0}ᶜ)
    (hinf : {h : ℍ | IsUnitQuaternionInvariant f h}.Infinite) :
    ∃ I : ℍ, I ≠ 0 ∧ I.re = 0 ∧ ∀ y, y ≠ 0 → fderiv ℝ f y (leftRightMulCLM I 1 y) = 0 := by
  choose h hInv hne hlt using fun n : ℕ =>
    exists_isUnitQuaternionInvariant_near_one hM hinf (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have tpos : ∀ n, 0 < ‖h n - 1‖ := fun n => norm_pos_iff.2 (sub_ne_zero.2 (hne n))
  have tlim : Tendsto (fun n => ‖h n - 1‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => (tpos n).le) (fun n => (hlt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : ∀ n, (‖h n - 1‖)⁻¹ • (h n - 1) ∈ sphere (0 : ℍ) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (tpos n).ne']
  obtain ⟨I, hI, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℍ) 1).tendsto_subseq hu
  have hI1 : ‖I‖ = 1 := by simpa using hI
  have hre : I.re = 0 := by
    have h1 : Tendsto (fun n => (((‖h (φ n) - 1‖)⁻¹ • (h (φ n) - 1) : ℍ)).re) atTop (𝓝 I.re) :=
      (Quaternion.continuous_re.tendsto I).comp hlim
    have h2 : ∀ n, (((‖h (φ n) - 1‖)⁻¹ • (h (φ n) - 1) : ℍ)).re = -‖h (φ n) - 1‖ / 2 := by
      intro n
      rw [Quaternion.re_smul, re_sub_one_eq_of_norm_eq_one (hInv _).1, smul_eq_mul]
      have := (tpos (φ n)).ne'
      field_simp
    simp only [h2] at h1
    have h3 : Tendsto (fun n => -‖h (φ n) - 1‖ / 2) atTop (𝓝 0) := by
      have := ((tlim.comp hφ.tendsto_atTop).neg).div_const 2
      simpa using this
    exact tendsto_nhds_unique h1 h3
  refine ⟨I, fun h0 => by simp [h0] at hI1, hre, fun y hy => ?_⟩
  have hD : HasFDerivAt f (fderiv ℝ f y) y :=
    ((hd y hy).differentiableAt (isOpen_compl_singleton.mem_nhds hy)).hasFDerivAt
  have hcd : ∀ n, (‖h (φ n) - 1‖)⁻¹ • (leftRightMulCLM (h (φ n)) 1 y - y) =
      leftRightMulCLM ((‖h (φ n) - 1‖)⁻¹ • (h (φ n) - 1)) 1 y := by
    intro n
    apply eq_of_toQuaternion_eq hM
    rw [toQuaternion_smul, toQuaternion_sub, toQuaternion_leftRightMulCLM_one hM, toQuaternion_leftRightMulCLM_one hM, smul_mul_assoc, sub_mul, one_mul]
  have hcont : Continuous (ofQuaternion) := hM.toQuaternion_ofQuaternion.2.2.2.2.2.continuous
  have cdlim : Tendsto (fun n => (‖h (φ n) - 1‖)⁻¹ • (leftRightMulCLM (h (φ n)) 1 y - y)) atTop
      (𝓝 (leftRightMulCLM I 1 y)) := by
    rw [show (fun n => (‖h (φ n) - 1‖)⁻¹ • (leftRightMulCLM (h (φ n)) 1 y - y)) =
        fun n => ofQuaternion (((‖h (φ n) - 1‖)⁻¹ • (h (φ n) - 1)) * toQuaternion y) from
      funext fun n => by rw [hcd, leftRightMulCLM_one_eq_ofQuaternion hM], leftRightMulCLM_one_eq_ofQuaternion hM]
    exact (hcont.tendsto _).comp (hlim.mul_const _)
  have dlim : Tendsto (fun n => leftRightMulCLM (h (φ n)) 1 y - y) atTop (𝓝 0) := by
    have h1 := (tlim.comp hφ.tendsto_atTop).smul cdlim
    rw [zero_smul] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [smul_smul, mul_inv_cancel₀ (tpos _).ne', one_smul]
  have hL := (hD.hasFDerivWithinAt (s := univ)).lim dlim
    (Eventually.of_forall fun _ => mem_univ _) cdlim
  have hz : ∀ n, (‖h (φ n) - 1‖)⁻¹ • (f (y + (leftRightMulCLM (h (φ n)) 1 y - y)) - f y) = 0 := by
    intro n
    rw [add_sub_cancel, (hInv _).2 y hy, sub_self, smul_zero]
  simp only [hz] at hL
  exact tendsto_nhds_unique hL tendsto_const_nhds

end UnitQuaternionInvariance

theorem infiniteStabilizerHasInfinitesimalGenerator_holds : InfiniteStabilizerHasInfinitesimalGenerator := by
  intro W _ _ f hd hinf
  exact UnitQuaternionInvariance.exists_imaginary_fderiv_leftRightMulCLM_eq_zero (Fact.out : ConstantCurvatureModels) f hd hinf

instance instFactInfiniteStabilizerHasInfinitesimalGenerator : Fact InfiniteStabilizerHasInfinitesimalGenerator := ⟨infiniteStabilizerHasInfinitesimalGenerator_holds⟩

end MonopoleEquations
