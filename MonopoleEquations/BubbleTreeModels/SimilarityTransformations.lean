import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism

open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeAutomorphismFiniteness
variable {r s : ℕ}

abbrev SimilarityData := RealFourSpace × ℝ × ℍ
def IsSimilarity (w : SimilarityData) : Prop := 0 < w.2.1 ∧ ‖w.2.2‖ = 1
def linearPart (w : SimilarityData) : RealFourSpace →L[ℝ] RealFourSpace := w.2.1 • leftRightMulCLM w.2.2 1
def mul (w w' : SimilarityData) : SimilarityData := (w.1 + w.2.1 • leftRightMulCLM w.2.2 1 w'.1, w.2.1 * w'.2.1, w.2.2 * w'.2.2)
def inv (w : SimilarityData) : SimilarityData := (-(w.2.1⁻¹ • leftRightMulCLM (star w.2.2) 1 w.1), w.2.1⁻¹, star w.2.2)
def similarityPullback (A : GaugePotential r s) (w : SimilarityData) : GaugePotential r s := pullbackPotential A (similarityMap w) fun _ => linearPart w

theorem linearPart_apply (w : SimilarityData) (y : RealFourSpace) : linearPart w y = w.2.1 • leftRightMulCLM w.2.2 1 y := rfl
theorem similarityMap_eq_add_linearPart (w : SimilarityData) (y : RealFourSpace) : similarityMap w y = w.1 + linearPart w y := rfl

theorem quaternion_star_mul_self_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : star p * p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
theorem quaternion_mul_star_self_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p * star p = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp

variable [Fact LeftRightMulIsDoubleCover]

theorem leftRightMulCLM_one_comp_apply (p q : ℍ) (y : RealFourSpace) : leftRightMulCLM p 1 (leftRightMulCLM q 1 y) = leftRightMulCLM (p * q) 1 y := by
  have h := (Fact.out : LeftRightMulIsDoubleCover).1 p 1 q 1
  rw [mul_one] at h; rw [h]; rfl
theorem leftRightMulCLM_one_one_apply (y : RealFourSpace) : leftRightMulCLM 1 1 y = y := by
  rw [(Fact.out : LeftRightMulIsDoubleCover).2.1]; rfl
theorem norm_leftRightMulCLM_one_apply {p : ℍ} (hp : ‖p‖ = 1) (y : RealFourSpace) : ‖leftRightMulCLM p 1 y‖ = ‖y‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 p 1 hp norm_one).1 y
theorem leftRightMulCLM_star_apply_apply {p : ℍ} (hp : ‖p‖ = 1) (y : RealFourSpace) : leftRightMulCLM (star p) 1 (leftRightMulCLM p 1 y) = y := by
  rw [leftRightMulCLM_one_comp_apply, quaternion_star_mul_self_of_norm_eq_one hp, leftRightMulCLM_one_one_apply]
theorem leftRightMulCLM_apply_star_apply {p : ℍ} (hp : ‖p‖ = 1) (y : RealFourSpace) : leftRightMulCLM p 1 (leftRightMulCLM (star p) 1 y) = y := by
  rw [leftRightMulCLM_one_comp_apply, quaternion_mul_star_self_of_norm_eq_one hp, leftRightMulCLM_one_one_apply]

theorem similarityMap_mul (w w' : SimilarityData) (y : RealFourSpace) : similarityMap (mul w w') y = similarityMap w (similarityMap w' y) := by
  simp only [similarityMap, mul, map_add, map_smul, leftRightMulCLM_one_comp_apply, smul_add, smul_smul, add_assoc]

theorem linearPart_comp (w w' : SimilarityData) : linearPart w ∘L linearPart w' = linearPart (mul w w') := by
  ext1 y; simp only [ContinuousLinearMap.comp_apply, linearPart_apply, mul, map_smul, leftRightMulCLM_one_comp_apply, smul_smul]
  rw [mul_comm]

theorem similarityMap_inv_similarityMap {w : SimilarityData} (hw : IsSimilarity w) (y : RealFourSpace) : similarityMap (inv w) (similarityMap w y) = y := by
  have hl : w.2.1⁻¹ * w.2.1 = 1 := inv_mul_cancel₀ hw.1.ne'
  simp only [similarityMap, inv, map_add, map_smul, leftRightMulCLM_star_apply_apply hw.2, smul_add, smul_smul, hl, one_smul]
  abel

theorem isSimilarity_mul {w w' : SimilarityData} (hw : IsSimilarity w) (hw' : IsSimilarity w') : IsSimilarity (mul w w') :=
  ⟨mul_pos hw.1 hw'.1, by simp [mul, hw.2, hw'.2]⟩
theorem isSimilarity_inv {w : SimilarityData} (hw : IsSimilarity w) : IsSimilarity (inv w) :=
  ⟨inv_pos.2 hw.1, by simp [inv, hw.2]⟩

theorem similarityMul_inv_cancel_left {w0 : SimilarityData} (hw0 : IsSimilarity w0) (w : SimilarityData) : mul w0 (mul (inv w0) w) = w := by
  have hl : w0.2.1 * w0.2.1⁻¹ = 1 := mul_inv_cancel₀ hw0.1.ne'
  obtain ⟨c, l, h⟩ := w
  simp only [mul, inv, map_add, map_neg, map_smul, leftRightMulCLM_apply_star_apply hw0.2, smul_add, smul_neg, smul_smul, hl,
    one_smul, one_mul, ← mul_assoc, quaternion_mul_star_self_of_norm_eq_one hw0.2]
  refine Prod.ext ?_ rfl
  show w0.1 + (-w0.1 + c) = c
  abel

theorem similarityMul_inv_cancel {w : SimilarityData} (hw : IsSimilarity w) : mul w (inv w) = ((0 : RealFourSpace), (1 : ℝ), (1 : ℍ)) := by
  have hl : w.2.1 * w.2.1⁻¹ = 1 := mul_inv_cancel₀ hw.1.ne'
  simp only [mul, inv, map_neg, map_smul, leftRightMulCLM_apply_star_apply hw.2, smul_neg, smul_smul, hl, one_smul,
    quaternion_mul_star_self_of_norm_eq_one hw.2, add_neg_cancel]

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext m; simp [Pi.single_apply]

theorem cotangentTensorMap_comp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O O' : RealFourSpace →L[ℝ] RealFourSpace)
    (a : CotangentTensor W) : pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) (pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a) =
      pullbackTensorMap (O ∘L O') (ContinuousLinearMap.id ℝ W) a := by
  ext i
  simp only [pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    piLpProj_apply, ContinuousLinearMap.coe_id', id_eq]
  have key : ∀ l, O (O' (EuclideanSpace.single i 1)) l =
      ∑ j, O' (EuclideanSpace.single i 1) j * O (EuclideanSpace.single j 1) l := by
    intro l
    conv_lhs => rw [eq_sum_smul_single (O' (EuclideanSpace.single i 1))]
    simp [map_sum, map_smul]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

theorem cotangentTensorMap_one_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (a : CotangentTensor W) :
    pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (ContinuousLinearMap.id ℝ W) a = a := by
  ext i
  simp [pullbackTensorMap, EuclideanSpace.single_apply]

theorem pullbackPotential_pullbackPotential (A : GaugePotential r s) (w w' : SimilarityData) : similarityPullback (similarityPullback A w) w' = similarityPullback A (mul w w') := by
  funext y
  simp only [similarityPullback, pullbackPotential]
  rw [cotangentTensorMap_comp, linearPart_comp, similarityMap_mul]

theorem pullbackPotential_one (A : GaugePotential r s) : similarityPullback A ((0 : RealFourSpace), (1 : ℝ), (1 : ℍ)) = A := by
  funext y
  have h1 : linearPart ((0 : RealFourSpace), (1 : ℝ), (1 : ℍ)) = 1 := by
    ext1 v; simp [linearPart_apply, leftRightMulCLM_one_one_apply]
  have h2 : similarityMap ((0 : RealFourSpace), (1 : ℝ), (1 : ℍ)) y = y := by simp [similarityMap, leftRightMulCLM_one_one_apply]
  simp only [similarityPullback, pullbackPotential, h1, h2, cotangentTensorMap_one_id]

theorem flat_isSmoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem hasFDerivAt_similarityMap (w : SimilarityData) (x : RealFourSpace) : HasFDerivAt (similarityMap w) (linearPart w) x := by
  have : similarityMap w = fun y => w.1 + linearPart w y := rfl
  rw [this]; exact (linearPart w).hasFDerivAt.const_add w.1

theorem contDiff_similarityMap (w : SimilarityData) : ContDiff ℝ ∞ (similarityMap w) := by
  have : similarityMap w = fun y => w.1 + linearPart w y := rfl
  rw [this]; exact contDiff_const.add (linearPart w).contDiff

theorem contDiff_pullbackPotential [Fact FieldStrengthPullbackNaturality] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (w : SimilarityData) :
    ContDiff ℝ ∞ (similarityPullback A w) := by
  have := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat univ univ (similarityMap w) (fun _ => linearPart w) A
    flat_isSmoothOn_univ flat_isSmoothOn_univ (contDiff_similarityMap w).contDiffOn (mapsTo_univ _ _)
    (fun x _ => by rw [(hasFDerivAt_similarityMap w x).fderiv]; rfl) hA.contDiffOn
  exact contDiffOn_univ.1 this.1

theorem pullbackPotential_gaugeTransform [Fact FieldStrengthPullbackNaturality] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : ContDiff ℝ ∞ g) (w : SimilarityData) :
    similarityPullback (gaugeTransform Frame.flat g A) w = gaugeTransform Frame.flat (g ∘ similarityMap w) (similarityPullback A w) := by
  have := (Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat Frame.flat univ univ (similarityMap w) (fun _ => linearPart w) A
    flat_isSmoothOn_univ flat_isSmoothOn_univ (contDiff_similarityMap w).contDiffOn (mapsTo_univ _ _)
    (fun x _ => by rw [(hasFDerivAt_similarityMap w x).fderiv]; rfl) hA.contDiffOn
  funext y
  exact this.2.2.2 g hg.contDiffOn (mem_univ y)

theorem gaugeTransform_gaugeTransform [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {g h : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : IsSmoothUnitaryOn g univ) (hh : IsSmoothUnitaryOn h univ) :
    gaugeTransform Frame.flat h (gaugeTransform Frame.flat g A) = gaugeTransform Frame.flat (fun x => h x * g x) A := by
  have := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A g flat_isSmoothOn_univ hA.contDiffOn hg
  funext y; exact this.2.2.2.1 h hh (mem_univ y)

theorem gaugeTransform_star_gaugeTransform [Fact CurvatureGaugeCovariant] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) {g : RealFourSpace → GaugeAmbientAlgebra r s}
    (hg : IsSmoothUnitaryOn g univ) : gaugeTransform Frame.flat (fun x => star (g x)) (gaugeTransform Frame.flat g A) = A := by
  have := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ A g flat_isSmoothOn_univ hA.contDiffOn hg
  funext y; exact this.2.2.2.2.1 (mem_univ y)

def starCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem isSmoothUnitaryOn_comp_similarityMap {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g univ) (w : SimilarityData) : IsSmoothUnitaryOn (g ∘ similarityMap w) univ :=
  ⟨(contDiffOn_univ.1 hg.contDiffOn).comp (contDiff_similarityMap w) |>.contDiffOn,
    fun x _ => hg.mem_unitary _ (mem_univ _)⟩

theorem isSmoothUnitaryOn_mul_star {g h : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g univ) (hh : IsSmoothUnitaryOn h univ) :
    IsSmoothUnitaryOn (fun x => g x * star (h x)) univ :=
  ⟨((contDiffOn_univ.1 hg.contDiffOn).mul ((starCLM r s).contDiff.comp (contDiffOn_univ.1 hh.contDiffOn))).contDiffOn,
    fun x _ => Submonoid.mul_mem _ (hg.mem_unitary x (mem_univ _)) (Unitary.star_mem (hh.mem_unitary x (mem_univ _)))⟩

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : IsSmoothUnitaryOn g univ) : IsSmoothUnitaryOn (fun x => star (g x)) univ :=
  ⟨((starCLM r s).contDiff.comp (contDiffOn_univ.1 hg.contDiffOn)).contDiffOn, fun x _ => Unitary.star_mem (hg.mem_unitary x (mem_univ _))⟩

end TreeAutomorphismFiniteness
end MonopoleEquations
