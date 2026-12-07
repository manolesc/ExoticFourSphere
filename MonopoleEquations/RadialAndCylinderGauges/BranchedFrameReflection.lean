import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BranchedFramePolynomialLift
open PlanarFieldEquations

def conjugateAsLinearMap (k : SpinGaugeMonoid 2 2) : BoundedPolynomialMap →ₗ[ℝ] BoundedPolynomialMap where
  toFun e := e.conjugate k
  map_add' a b := by funext d; ext v; simp [BoundedPolynomialMap.conjugate]
  map_smul' c a := by funext d; ext v; simp [BoundedPolynomialMap.conjugate]

theorem conjugateAsLinearMap_apply (k : SpinGaugeMonoid 2 2) (e : BoundedPolynomialMap) : conjugateAsLinearMap k e = e.conjugate k := rfl

theorem conjugate_zero (k : SpinGaugeMonoid 2 2) : (0 : BoundedPolynomialMap).conjugate k = 0 := by
  rw [← conjugateAsLinearMap_apply]; exact map_zero _

theorem conjugate_sum_smul {N : ℕ} (k : SpinGaugeMonoid 2 2) (l : RealCoordinateSpace N) (f : Fin N → BoundedPolynomialMap) :
    (∑ j, l j • f j).conjugate k = ∑ j, l j • (f j).conjugate k := by
  rw [← conjugateAsLinearMap_apply, map_sum]; simp only [map_smul, conjugateAsLinearMap_apply]

section
variable [hA : Fact FrameChangeActionProperties]

theorem conjugate_mul {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (e : BoundedPolynomialMap) :
    e.conjugate (k * k') = (e.conjugate k').conjugate k := (hA.out.1 k k' hk hk').2.2.1 e

theorem isEquivariant_conjugate {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {e : BoundedPolynomialMap} (he : e.IsEquivariant) : (e.conjugate k).IsEquivariant :=
  ((hA.out.1 k k hk hk).2.2.2.2.2.2.1 e he).1

theorem rotationLift_mem_unitary (α : ℝ) : rotationLift α 1 ∈ unitary (SpinGaugeMonoid 2 2) := hA.out.2.2.2.2.1 α 1 (one_mem _)

theorem rotationLift_add (α β : ℝ) : rotationLift (α + β) 1 = rotationLift α 1 * rotationLift β 1 := by
  have := hA.out.2.2.2.2.2.1 α β 1 1; rwa [mul_one] at this

theorem reflectionLift_mem_unitary : reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) := hA.out.2.2.2.2.2.2.2.1

theorem contDiff_conjugate : ContDiff ℝ ∞ (fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap => p.2.conjugate p.1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -, -⟩ := hA.out
  exact h

theorem conjugate_rotationLift_conjugate_rotationLift (e : BoundedPolynomialMap) (α β : ℝ) : (e.conjugate (rotationLift β 1)).conjugate (rotationLift α 1) = e.conjugate (rotationLift (α + β) 1) := by
  rw [rotationLift_add, conjugate_mul (rotationLift_mem_unitary α) (rotationLift_mem_unitary β)]
end

theorem admissiblePerturbation_linearCombination {R₁ R₂ α : ℝ} {N : ℕ} (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N) (h : ∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) :
    AdmissiblePerturbation R₁ R₂ α (linearCombination l e) where
  contDiff := by
    show ContDiff ℝ ∞ (fun z => ∑ j, l j • e j z)
    exact ContDiff.sum fun j _ => (h j).contDiff.const_smul (l j)
  eq_zero_of_norm_le_or_ge z hz := by simp [linearCombination, (h _).eq_zero_of_norm_le_or_ge z hz]
  isEquivariant z g hg := by
    simp only [linearCombination]; rw [conjugate_sum_smul]; congr 1; funext j; rw [(h j).isEquivariant z g hg]
  eq_conj_rotation z := by
    simp only [linearCombination]; rw [conjugate_sum_smul]; congr 1; funext j; rw [← (h j).eq_conj_rotation z]

theorem polynomialToBranchedFrame_linearCombination {N : ℕ} (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N) :
    polynomialToBranchedFrame (linearCombination l e) = linearCombination l (fun j => polynomialToBranchedFrame (e j)) := by
  funext u; simp only [polynomialToBranchedFrame, linearCombination]; rw [conjugate_sum_smul]

theorem reflectPolynomialMap_linearCombination {N : ℕ} (e : Fin N → ℂ → BoundedPolynomialMap) (l : RealCoordinateSpace N) :
    reflectPolynomialMap (linearCombination l e) = linearCombination l (fun j => reflectPolynomialMap (e j)) := by
  funext u; simp only [reflectPolynomialMap, linearCombination]; rw [conjugate_sum_smul]

theorem exp_neg_pi_mul_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

section
variable [hA : Fact FrameChangeActionProperties] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap}

theorem apply_eq_conjugate_apply_neg (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (w : ℂ) : e w = (e (-w)).conjugate (rotationLift (-Real.pi) 1) := by
  have := he.eq_conj_rotation w; rwa [exp_neg_pi_mul_I, neg_one_mul] at this

theorem rotationLift_neg_pi_mul_reflectionLift : rotationLift (-Real.pi) 1 * reflectionLift = reflectionLift * rotationLift Real.pi 1 := by
  simp only [rotationLift, reflectionLift, quaternionExpJ, imaginaryUnits, Prod.mk_mul_mk, mul_one, one_mul]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ext <;>
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, neg_div, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]

theorem contDiff_negConj : ContDiff ℝ ∞ negConj := by
  have : negConj = fun z => -(Complex.conjCLE z) := rfl
  rw [this]; exact Complex.conjCLE.contDiff.neg

theorem contDiff_reflectPolynomialMap (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) : ContDiff ℝ ∞ (reflectPolynomialMap e) := by
  have h1 : ContDiff ℝ ∞ (fun z => e (negConj z)) := he.contDiff.comp contDiff_negConj
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => ((reflectionLift : SpinGaugeMonoid 2 2), e (negConj z))) :=
    (contDiff_const (c := (reflectionLift : SpinGaugeMonoid 2 2))).prodMk h1
  have h3 := (contDiff_conjugate (hA := hA)).comp h2
  exact h3

theorem reflectPolynomialMap_eq_zero_of_norm_le_or_le (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (z : ℂ) (hz : ‖z‖ ≤ R₁ ∨ R₂ ≤ ‖z‖) : reflectPolynomialMap e z = 0 := by
  have : ‖negConj z‖ = ‖z‖ := by simp [negConj]
  simp only [reflectPolynomialMap]; rw [he.eq_zero_of_norm_le_or_ge _ (by rwa [this]), conjugate_zero]

theorem reflectPolynomialMap_eq_conjugate_rotate (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (z : ℂ) :
    reflectPolynomialMap e z = (reflectPolynomialMap e (Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) * z)).conjugate (rotationLift (-Real.pi) 1) := by
  simp only [reflectPolynomialMap]
  rw [exp_neg_pi_mul_I, neg_one_mul]
  have hz : negConj (-z) = -negConj z := by simp [negConj]
  rw [hz]
  have h1 : e (negConj z) = (e (-negConj z)).conjugate (rotationLift (-Real.pi) 1) := apply_eq_conjugate_apply_neg he _
  have h2 : e (-negConj z) = (e (negConj z)).conjugate (rotationLift (-Real.pi) 1) := by
    have := apply_eq_conjugate_apply_neg he (-negConj z); rwa [neg_neg] at this
  have h3 : e (-negConj z) = (e (-negConj z)).conjugate (rotationLift (-2 * Real.pi) 1) := by
    conv_lhs => rw [h2, h1]
    rw [conjugate_rotationLift_conjugate_rotationLift]; congr 2; ring
  rw [h1, ← conjugate_mul reflectionLift_mem_unitary (rotationLift_mem_unitary _), ← conjugate_mul (rotationLift_mem_unitary _) reflectionLift_mem_unitary, rotationLift_neg_pi_mul_reflectionLift]
  conv_rhs => rw [h3]
  rw [← conjugate_mul (mul_mem reflectionLift_mem_unitary (rotationLift_mem_unitary _)) (rotationLift_mem_unitary _), mul_assoc, ← rotationLift_add]
  congr 3; ring

theorem admissiblePerturbation_reflectPolynomialMap (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) : AdmissiblePerturbation R₁ R₂ (-Real.pi) (reflectPolynomialMap e) :=
  ⟨contDiff_reflectPolynomialMap he, reflectPolynomialMap_eq_zero_of_norm_le_or_le he, fun z => isEquivariant_conjugate reflectionLift_mem_unitary (he.isEquivariant _), reflectPolynomialMap_eq_conjugate_rotate he⟩
end
end BranchedFramePolynomialLift
end MonopoleEquations
