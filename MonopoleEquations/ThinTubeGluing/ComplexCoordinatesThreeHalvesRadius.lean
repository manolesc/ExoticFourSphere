import MonopoleEquations.ThinTubeGluing.DeckPeriodicTubeFieldEquations
open scoped ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace ModelTubeGeometry
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem complexCoord_ofCoords (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, ofCoords]

theorem ofCoords_apply_one (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 1 = δ := by simp [ofCoords]

theorem ofCoords_apply_three (u : ℂ) (δ μ : ℝ) : ofCoords u δ μ 3 = μ := by simp [ofCoords]

theorem ofCoords_complexCoord (x : RealFourSpace) : ofCoords (planeComplexCoord x) (x 1) (x 3) = x := by
  ext i; fin_cases i <;> simp [ofCoords, planeComplexCoord]

theorem ofCoords_zero_zero (u : ℂ) : ofCoords u 0 0 = complexEmbedding u := rfl

theorem complexCoord_re (x : RealFourSpace) : (planeComplexCoord x).re = x 0 := rfl

theorem complexCoord_im (x : RealFourSpace) : (planeComplexCoord x).im = x 2 := rfl

theorem continuous_apply_coord (i : Fin 4) : Continuous fun x : RealFourSpace => x i :=
  (EuclideanSpace.proj i).continuous

theorem contDiff_complexCoord : ContDiff ℝ ∞ planeComplexCoord := by
  have : planeComplexCoord = fun x : RealFourSpace => Complex.equivRealProdCLM.symm (x 0, x 2) := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (ContDiff.prodMk (contDiff_piLp_apply 2 (i := (0 : Fin 4)))
      (contDiff_piLp_apply 2 (i := (2 : Fin 4))))

theorem contDiff_ofCoords : ContDiff ℝ ∞ (fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [ofCoords]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact contDiff_snd.comp contDiff_snd

theorem complexCoord_smul_add_smul (x y : RealFourSpace) (a b : ℝ) : planeComplexCoord (a • x + b • y) = a • planeComplexCoord x + b • planeComplexCoord y := by
  apply Complex.ext <;> simp [planeComplexCoord]

theorem norm_sq_eq_complexCoord_add_sq (x : RealFourSpace) : ‖x‖ ^ 2 = ‖planeComplexCoord x‖ ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp [planeComplexCoord]; ring

theorem norm_le_complexCoord_add_abs (x : RealFourSpace) : ‖x‖ ≤ ‖planeComplexCoord x‖ + |x 1| + |x 3| := by
  have h := norm_sq_eq_complexCoord_add_sq x
  have h1 := sq_abs (x 1)
  have h3 := sq_abs (x 3)
  nlinarith [norm_nonneg x, norm_nonneg (planeComplexCoord x), abs_nonneg (x 1), abs_nonneg (x 3)]

theorem threeHalvesRadius_apply (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) (x : RealFourSpace) :
    threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) := hZ (planeComplexCoord x)

theorem threeHalvesRadius_nonneg (x : RealFourSpace) : 0 ≤ threeHalvesRadius x := norm_nonneg _

theorem threeHalvesRadius_eq (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) :
    threeHalvesRadius = fun x => ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) :=
  funext (threeHalvesRadius_apply hZ)

theorem continuous_threeHalvesRadius (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) : Continuous threeHalvesRadius := by
  rw [threeHalvesRadius_eq hZ]
  exact (continuous_norm.comp contDiff_complexCoord.continuous).rpow_const fun _ => Or.inr (by norm_num)

theorem contDiffOn_threeHalvesRadius (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) :
    ContDiffOn ℝ ∞ threeHalvesRadius {x | planeComplexCoord x ≠ 0} := by
  rw [threeHalvesRadius_eq hZ]
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun y => ‖planeComplexCoord y‖) x :=
    (contDiffAt_norm ℝ hx).comp x contDiff_complexCoord.contDiffAt
  exact (h1.rpow_const_of_ne (norm_ne_zero_iff.2 hx)).contDiffWithinAt

theorem threeHalvesRadius_smul_add_smul_le_max (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) (x y : RealFourSpace) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : threeHalvesRadius (a • x + b • y) ≤ max (threeHalvesRadius x) (threeHalvesRadius y) := by
  rw [threeHalvesRadius_apply hZ, threeHalvesRadius_apply hZ, threeHalvesRadius_apply hZ, complexCoord_smul_add_smul]
  have h1 : ‖a • planeComplexCoord x + b • planeComplexCoord y‖ ≤ max ‖planeComplexCoord x‖ ‖planeComplexCoord y‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc a * ‖planeComplexCoord x‖ + b * ‖planeComplexCoord y‖ ≤ a * max ‖planeComplexCoord x‖ ‖planeComplexCoord y‖ + b * max ‖planeComplexCoord x‖ ‖planeComplexCoord y‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max ‖planeComplexCoord x‖ ‖planeComplexCoord y‖ := by rw [← add_mul, hab, one_mul]
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)).trans ?_
  rcases max_choice ‖planeComplexCoord x‖ ‖planeComplexCoord y‖ with h | h <;> rw [h]
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem abs_smul_add_smul_apply_le_max (i : Fin 4) (x y : RealFourSpace) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : |(a • x + b • y) i| ≤ max |x i| |y i| := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc a * |x i| + b * |y i| ≤ a * max |x i| |y i| + b * max |x i| |y i| := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max |x i| |y i| := by rw [← add_mul, hab, one_mul]

theorem convex_setOf_lt_of_quasiconvex (φ : RealFourSpace → ℝ) (h : ∀ x y : RealFourSpace, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    φ (a • x + b • y) ≤ max (φ x) (φ y)) (ρ : ℝ) : Convex ℝ {x | φ x < ρ} := by
  intro x hx y hy a b ha hb hab
  exact (h x y a b ha hb hab).trans_lt (max_lt hx hy)

theorem convex_setOf_le_of_quasiconvex (φ : RealFourSpace → ℝ) (h : ∀ x y : RealFourSpace, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    φ (a • x + b • y) ≤ max (φ x) (φ y)) (ρ : ℝ) : Convex ℝ {x | φ x ≤ ρ} := by
  intro x hx y hy a b ha hb hab
  exact (h x y a b ha hb hab).trans (max_le hx hy)

theorem norm_complexCoord_le_max_of_threeHalvesRadius_le (hZ : ∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ)) (x : RealFourSpace) (ρ : ℝ) (h : threeHalvesRadius x ≤ ρ) :
    ‖planeComplexCoord x‖ ≤ max 1 ρ := by
  rcases le_or_gt ‖planeComplexCoord x‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [threeHalvesRadius_apply hZ] at h
    refine le_trans ?_ h
    calc ‖planeComplexCoord x‖ = ‖planeComplexCoord x‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)

end ModelTubeGeometry
end MonopoleEquations
