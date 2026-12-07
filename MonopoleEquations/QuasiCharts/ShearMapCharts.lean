import MonopoleEquations.QuasiCharts.TubeModelDefs
import FourManifoldQuotient.EtaleQuotientGluing.TorusAngleCoordinates
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient FourManifoldQuotient.TorusAngleCoordinates
noncomputable section
namespace MonopoleEquations
namespace TorusFillingCharts
open TubeModelGeometry

theorem evenCoordsToComplex_eq (y : RealFourSpace) : evenCoordsToComplex y = ((y 0 : ℝ) : ℂ) + ((y 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [evenCoordsToComplex]

theorem contDiff_coordinate (i : Fin 4) : ContDiff ℝ ∞ (fun y : RealFourSpace => y i) :=
  (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).contDiff

theorem contDiff_evenCoordsToComplex : ContDiff ℝ ∞ evenCoordsToComplex := by
  have : evenCoordsToComplex = fun y : RealFourSpace => ((y 0 : ℝ) : ℂ) + ((y 2 : ℝ) : ℂ) * Complex.I := funext evenCoordsToComplex_eq
  rw [this]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_coordinate 0)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_coordinate 2)).mul contDiff_const)

theorem contDiff_complexExp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp (𝕜 := ℝ)

def shearMap (m κ : ℝ) (c : ℂ) (y : RealFourSpace) : (ℝ × ℝ) × ℂ :=
  ((y 3, m * y 1), evenCoordsToComplex y * Complex.exp (((κ * y 1 : ℝ) : ℂ) * Complex.I) * c)

def shearMapInvPlaneCoord (m κ : ℝ) (c : ℂ) (q : (ℝ × ℝ) × ℂ) : ℂ :=
  q.2 * c⁻¹ * Complex.exp (-(((κ * (q.1.2 / m) : ℝ) : ℂ) * Complex.I))

def shearMapInv (m κ : ℝ) (c : ℂ) (q : (ℝ × ℝ) × ℂ) : RealFourSpace :=
  WithLp.toLp 2 ![(shearMapInvPlaneCoord m κ c q).re, q.1.2 / m, (shearMapInvPlaneCoord m κ c q).im, q.1.1]

@[simp] theorem shearMapInv_apply_one (m κ : ℝ) (c : ℂ) (q : (ℝ × ℝ) × ℂ) : shearMapInv m κ c q 1 = q.1.2 / m := by simp [shearMapInv]
@[simp] theorem shearMapInv_apply_three (m κ : ℝ) (c : ℂ) (q : (ℝ × ℝ) × ℂ) : shearMapInv m κ c q 3 = q.1.1 := by simp [shearMapInv]

theorem evenCoordsToComplex_shearMapInv (m κ : ℝ) (c : ℂ) (q : (ℝ × ℝ) × ℂ) : evenCoordsToComplex (shearMapInv m κ c q) = shearMapInvPlaneCoord m κ c q := by
  apply Complex.ext <;> simp [evenCoordsToComplex, shearMapInv]

theorem ext_of_evenCoordsToComplex_eq {x y : RealFourSpace} (h : evenCoordsToComplex x = evenCoordsToComplex y) (h1 : x 1 = y 1) (h3 : x 3 = y 3) : x = y := by
  have h0 : x 0 = y 0 := by simpa [evenCoordsToComplex] using congrArg Complex.re h
  have h2 : x 2 = y 2 := by simpa [evenCoordsToComplex] using congrArg Complex.im h
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem shearMapInv_shearMap {m : ℝ} (hm : m ≠ 0) (κ : ℝ) {c : ℂ} (hc : c ≠ 0) (y : RealFourSpace) : shearMapInv m κ c (shearMap m κ c y) = y := by
  have h1 : m * y 1 / m = y 1 := by field_simp
  apply ext_of_evenCoordsToComplex_eq
  · rw [evenCoordsToComplex_shearMapInv, shearMapInvPlaneCoord]
    simp only [shearMap, h1]
    rw [Complex.exp_neg]; field_simp
  · simp [shearMap, h1]
  · simp [shearMap]

theorem shearMap_shearMapInv {m : ℝ} (hm : m ≠ 0) (κ : ℝ) {c : ℂ} (hc : c ≠ 0) (q : (ℝ × ℝ) × ℂ) : shearMap m κ c (shearMapInv m κ c q) = q := by
  have h1 : m * (q.1.2 / m) = q.1.2 := by field_simp
  rw [shearMap, evenCoordsToComplex_shearMapInv, shearMapInv_apply_one, shearMapInv_apply_three, h1, shearMapInvPlaneCoord, Complex.exp_neg]
  have : q.2 * c⁻¹ * (Complex.exp (((κ * (q.1.2 / m) : ℝ) : ℂ) * Complex.I))⁻¹ *
      Complex.exp (((κ * (q.1.2 / m) : ℝ) : ℂ) * Complex.I) * c = q.2 := by field_simp
  rw [this]

theorem contDiff_shearMap (m κ : ℝ) (c : ℂ) : ContDiff ℝ ∞ (shearMap m κ c) := by
  unfold shearMap
  refine ((contDiff_coordinate 3).prodMk (contDiff_const.mul (contDiff_coordinate 1))).prodMk ?_
  refine (contDiff_evenCoordsToComplex.mul ?_).mul contDiff_const
  refine contDiff_complexExp.comp ?_
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_coordinate 1))).mul contDiff_const

theorem contDiff_shearMapInv (m κ : ℝ) (c : ℂ) : ContDiff ℝ ∞ (shearMapInv m κ c) := by
  have hU : ContDiff ℝ ∞ (shearMapInvPlaneCoord m κ c) := by
    unfold shearMapInvPlaneCoord
    refine (contDiff_snd.mul contDiff_const).mul ?_
    refine contDiff_complexExp.comp ?_
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_snd.comp contDiff_fst).div_const _))).mul contDiff_const).neg
  rw [contDiff_piLp]
  intro i; fin_cases i
  · have : ContDiff ℝ ∞ (fun x => (shearMapInvPlaneCoord m κ c x).re) := Complex.reCLM.contDiff.comp hU
    simpa [shearMapInv] using this
  · simpa [shearMapInv] using (contDiff_snd.comp contDiff_fst).div_const m
  · have : ContDiff ℝ ∞ (fun x => (shearMapInvPlaneCoord m κ c x).im) := Complex.imCLM.contDiff.comp hU
    simpa [shearMapInv] using this
  · have : ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × ℂ => x.1.1) := contDiff_fst.comp contDiff_fst
    simpa [shearMapInv] using this

theorem isLocalDiffeomorphAt_shearMap {m : ℝ} (hm : m ≠ 0) (κ : ℝ) {c : ℂ} (hc : c ≠ 0) (y : RealFourSpace) :
    IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, (ℝ × ℝ) × ℂ) ∞ (shearMap m κ c) y :=
  isLocalDiffeomorphAt_of_contMDiffOn_inverse (g := shearMapInv m κ c) isOpen_univ isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun y _ => shearMapInv_shearMap hm κ hc y) (fun q _ => shearMap_shearMapInv hm κ hc q)
    (contDiff_shearMap m κ c).contMDiff.contMDiffOn (contDiff_shearMapInv m κ c).contMDiff.contMDiffOn (mem_univ y)

theorem adaptedChartMap_eq_anglesToTorus_comp_shearMap : adaptedChartMap = anglesToTorus ∘ shearMap 1 0 ((invTubeRadius : ℂ)⁻¹) := by
  funext x
  simp [adaptedChartMap, anglesToTorus, shearMap, div_eq_mul_inv]

theorem fillingChartMap_eq_anglesToTorus_comp_shearMap (k : ℤ) : fillingChartMap k = anglesToTorus ∘ shearMap 3 k (((4 * invTubeRadius ^ 2 : ℝ) : ℂ)⁻¹) := by
  funext y
  simp [fillingChartMap, anglesToTorus, shearMap, div_eq_mul_inv]

theorem invTubeRadius_pos : (0 : ℝ) < invTubeRadius := by norm_num [invTubeRadius]

theorem isLocalDiffeomorphAt_adaptedChartMap (x : RealFourSpace) : IsLocalDiffeomorphAt (𝓡 4) modelWithCornersTorusComplex ∞ adaptedChartMap x := by
  rw [adaptedChartMap_eq_anglesToTorus_comp_shearMap]
  exact isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_anglesToTorus _) (isLocalDiffeomorphAt_shearMap one_ne_zero 0 (by simp [invTubeRadius_pos.ne']) x) rfl

theorem isLocalDiffeomorphAt_fillingChartMap (k : ℤ) (y : RealFourSpace) : IsLocalDiffeomorphAt (𝓡 4) modelWithCornersTorusComplex ∞ (fillingChartMap k) y := by
  rw [fillingChartMap_eq_anglesToTorus_comp_shearMap]
  exact isLocalDiffeomorphAt_comp (isLocalDiffeomorphAt_anglesToTorus _) (isLocalDiffeomorphAt_shearMap three_ne_zero _ (by simp [invTubeRadius_pos.ne']) y) rfl

theorem exists_mem_Ico_circleExp_eq (c : Circle) : ∃ t ∈ Ico 0 (2 * π), Circle.exp t = c := by
  have h1 := Complex.neg_pi_lt_arg (c : ℂ)
  have h2 := Complex.arg_le_pi (c : ℂ)
  by_cases h : 0 ≤ Complex.arg (c : ℂ)
  · exact ⟨_, ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg c⟩
  · refine ⟨Complex.arg (c : ℂ) + 2 * π, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Circle.exp_add_two_pi, Circle.exp_arg]

theorem exists_adaptedChartMap_eq_angles_mem_Ico (p : CircleProdCircle × ℂ) : ∃ x, adaptedChartMap x = p ∧ x 1 ∈ Ico 0 (2 * π) ∧ x 3 ∈ Ico 0 (2 * π) := by
  obtain ⟨t1, h1, e1⟩ := exists_mem_Ico_circleExp_eq p.1.2
  obtain ⟨t3, h3, e3⟩ := exists_mem_Ico_circleExp_eq p.1.1
  refine ⟨shearMapInv 1 0 ((invTubeRadius : ℂ)⁻¹) ((t3, t1), p.2), ?_, by simpa using h1, by simpa using h3⟩
  rw [adaptedChartMap_eq_anglesToTorus_comp_shearMap, Function.comp_apply, shearMap_shearMapInv one_ne_zero 0 (by simp [invTubeRadius_pos.ne'])]
  simp [anglesToTorus, e1, e3]

theorem exists_fillingChartMap_eq_angles_mem_Ico (k : ℤ) (p : CircleProdCircle × ℂ) :
    ∃ y, fillingChartMap k y = p ∧ y 1 ∈ Ico 0 (2 * π) ∧ y 3 ∈ Ico 0 (2 * π) := by
  obtain ⟨t1, h1, e1⟩ := exists_mem_Ico_circleExp_eq p.1.2
  obtain ⟨t3, h3, e3⟩ := exists_mem_Ico_circleExp_eq p.1.1
  refine ⟨shearMapInv 3 k (((4 * invTubeRadius ^ 2 : ℝ) : ℂ)⁻¹) ((t3, t1), p.2), ?_, ?_, by simpa using h3⟩
  · rw [fillingChartMap_eq_anglesToTorus_comp_shearMap, Function.comp_apply, shearMap_shearMapInv three_ne_zero _ (by simp [invTubeRadius_pos.ne'])]
    simp [anglesToTorus, e1, e3]
  · simp only [shearMapInv_apply_one]
    constructor <;> linarith [h1.1, h1.2, Real.pi_pos]

end TorusFillingCharts
end MonopoleEquations
