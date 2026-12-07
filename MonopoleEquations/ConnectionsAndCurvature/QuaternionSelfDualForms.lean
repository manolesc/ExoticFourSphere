import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormAlgebra

theorem quaternionMk_mul (a b c d a' b' c' d' : ℝ) : quaternionMk a b c d * quaternionMk a' b' c' d' =
    quaternionMk (a*a' - b*b' - c*c' - d*d') (a*b' + b*a' + c*d' - d*c') (a*c' - b*d' + c*a' + d*b')
      (a*d' + b*c' - c*b' + d*a') := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionMk_star (a b c d : ℝ) : star (quaternionMk a b c d) = quaternionMk a (-b) (-c) (-d) := by ext <;> simp
theorem quaternionMk_add (a b c d a' b' c' d' : ℝ) : quaternionMk a b c d + quaternionMk a' b' c' d' = quaternionMk (a+a') (b+b') (c+c') (d+d') := by
  ext <;> simp
theorem quaternionMk_sub (a b c d a' b' c' d' : ℝ) : quaternionMk a b c d - quaternionMk a' b' c' d' = quaternionMk (a-a') (b-b') (c-c') (d-d') := by
  ext <;> simp
theorem quaternionMk_neg (a b c d : ℝ) : -quaternionMk a b c d = quaternionMk (-a) (-b) (-c) (-d) := by ext <;> simp
theorem smul_quaternionMk (r a b c d : ℝ) : r • quaternionMk a b c d = quaternionMk (r*a) (r*b) (r*c) (r*d) := by ext <;> simp
theorem imCoords_quaternionMk (a b c d : ℝ) : imCoords (quaternionMk a b c d) = ![b, c, d] := rfl
theorem quaternionCoords_quaternionMk (a b c d : ℝ) : quaternionCoords (quaternionMk a b c d) = ![a, b, c, d] := rfl
theorem quaternionBasis_zero : quaternionBasis 0 = quaternionMk 1 0 0 0 := rfl
theorem quaternionBasis_one : quaternionBasis 1 = quaternionMk 0 1 0 0 := rfl
theorem quaternionBasis_two : quaternionBasis 2 = quaternionMk 0 0 1 0 := rfl
theorem quaternionBasis_three : quaternionBasis 3 = quaternionMk 0 0 0 1 := rfl
theorem imaginaryUnits_zero : imaginaryUnits 0 = quaternionMk 0 1 0 0 := rfl
theorem imaginaryUnits_one : imaginaryUnits 1 = quaternionMk 0 0 1 0 := rfl
theorem imaginaryUnits_two : imaginaryUnits 2 = quaternionMk 0 0 0 1 := rfl

def skewMatrixOfEntries (a b c d f g : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, a, b, c], ![-a, 0, d, f], ![-b, -d, 0, g], ![-c, -f, -g, 0]]
theorem eq_skewMatrixOfEntries_of_skew (ω : Fin 4 → Fin 4 → ℝ) (hω : ∀ j k, ω k j = -ω j k) :
    ω = skewMatrixOfEntries (ω 0 1) (ω 0 2) (ω 0 3) (ω 1 2) (ω 1 3) (ω 2 3) := by
  have h0 : ∀ j, ω j j = 0 := fun j => by linarith [hω j j]
  funext j k
  fin_cases j <;> fin_cases k <;> simp [skewMatrixOfEntries, h0, hω 0 1, hω 0 2, hω 0 3, hω 1 2, hω 1 3, hω 2 3]

theorem sum_skewMatrixOfEntries_smul_basis_mul_star (a b c d f g : ℝ) :
    ∑ j, ∑ k, (skewMatrixOfEntries a b c d f g j k / 4) • (quaternionBasis k * star (quaternionBasis j)) =
      quaternionMk 0 ((a + g) / 2) ((b - f) / 2) ((c + d) / 2) := by
  simp only [Fin.sum_univ_four, skewMatrixOfEntries, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star, quaternionMk_mul, smul_quaternionMk, quaternionMk_add]
  simp
  ext <;> simp <;> ring

theorem neg_sum_skewMatrixOfEntries_smul_star_mul_basis (a b c d f g : ℝ) :
    -∑ j, ∑ k, (skewMatrixOfEntries a b c d f g j k / 4) • (star (quaternionBasis j) * quaternionBasis k) =
      quaternionMk 0 ((g - a) / 2) ((-b - f) / 2) ((d - c) / 2) := by
  simp only [Fin.sum_univ_four, skewMatrixOfEntries, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star, quaternionMk_mul, smul_quaternionMk, quaternionMk_add, quaternionMk_neg]
  simp
  ext <;> simp <;> ring
theorem skewMatrixOfEntries_eq_quaternionCoords (a b c d f g : ℝ) (j k : Fin 4) : skewMatrixOfEntries a b c d f g j k =
    quaternionCoords (quaternionMk 0 ((a + g) / 2) ((b - f) / 2) ((c + d) / 2) * quaternionBasis j -
      quaternionBasis j * quaternionMk 0 ((g - a) / 2) ((-b - f) / 2) ((d - c) / 2)) k := by
  fin_cases j <;> fin_cases k <;> simp [skewMatrixOfEntries, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_mul, quaternionMk_sub, quaternionCoords_quaternionMk] <;> ring
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem selfDualInclusion_apply (w : SelfDualTensor W) (i j : Fin 4) :
    selfDualToTwoTensor W w i j = ∑ a, (-imCoords (quaternionBasis i * star (quaternionBasis j)) a / 2) • w a := by
  simp [selfDualToTwoTensor]
theorem antiSelfDualInclusion_apply (w : SelfDualTensor W) (i j : Fin 4) :
    antiSelfDualInclusion W w i j = ∑ a, (imCoords (star (quaternionBasis i) * quaternionBasis j) a / 2) • w a := by
  simp [antiSelfDualInclusion]
theorem selfDualPart_apply (F : CotangentTensor (CotangentTensor W)) : selfDualComponents W F 0 = F 0 1 + F 2 3 ∧ selfDualComponents W F 1 = F 0 2 + F 3 1 ∧
    selfDualComponents W F 2 = F 0 3 + F 1 2 := by
  simp [selfDualComponents]
theorem antiSelfDualPart_apply (F : CotangentTensor (CotangentTensor W)) : antiSelfDualComponents W F 0 = F 0 1 - F 2 3 ∧ antiSelfDualComponents W F 1 = F 0 2 - F 3 1 ∧
    antiSelfDualComponents W F 2 = F 0 3 - F 1 2 := by
  simp [antiSelfDualComponents]

theorem eq_selfDualInclusion_add_antiSelfDualInclusion (F : CotangentTensor (CotangentTensor W)) (hF : ∀ i j, F j i = -F i j) :
    F = selfDualToTwoTensor W (selfDualComponents W F) + antiSelfDualInclusion W (antiSelfDualComponents W F) := by
  have h0 : ∀ i, F i i = 0 := fun i => by
    have := hF i i; have h2 : (2:ℝ) • F i i = 0 := by rw [two_smul]; nth_rw 1 [this]; simp
    simpa using h2
  obtain ⟨p0, p1, p2⟩ := selfDualPart_apply F
  obtain ⟨m0, m1, m2⟩ := antiSelfDualPart_apply F
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp only [PiLp.add_apply, selfDualInclusion_apply, antiSelfDualInclusion_apply, Fin.sum_univ_three, p0, p1, p2, m0, m1, m2]
  fin_cases i <;> fin_cases j <;>
    simp [quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star, quaternionMk_mul, imCoords_quaternionMk, h0, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3,
      hF 2 3] <;> module
theorem norm_sq_eq_selfDualPart_add_antiSelfDualPart (F : CotangentTensor (CotangentTensor W)) (hF : ∀ i j, F j i = -F i j) :
    ‖F‖ ^ 2 = ‖selfDualComponents W F‖ ^ 2 + ‖antiSelfDualComponents W F‖ ^ 2 := by
  have h0 : ∀ i, F i i = 0 := fun i => by
    have := hF i i; have h2 : (2:ℝ) • F i i = 0 := by rw [two_smul]; nth_rw 1 [this]; simp
    simpa using h2
  obtain ⟨p0, p1, p2⟩ := selfDualPart_apply F
  obtain ⟨m0, m1, m2⟩ := antiSelfDualPart_apply F
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three, p0, p1, p2, m0, m1, m2,
    h0, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3, norm_neg, norm_zero, norm_add_sq_real,
    norm_sub_sq_real, inner_neg_right]
  ring
theorem antisymmetrize_eq_two_smul_of_skew (F : CotangentTensor (CotangentTensor W)) (hF : ∀ i j, F j i = -F i j) : antisymmetrize W F = (2 : ℝ) • F := by
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  simp [antisymmetrize_apply, hF i j, two_smul]
theorem selfDualPart_selfDualInclusion (w : SelfDualTensor W) : selfDualComponents W (selfDualToTwoTensor W w) = w := by
  obtain ⟨p0, p1, p2⟩ := selfDualPart_apply (selfDualToTwoTensor W w)
  refine PiLp.ext fun a => ?_
  fin_cases a <;> simp [p0, p1, p2, selfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem antiSelfDualPart_antiSelfDualInclusion (w : SelfDualTensor W) : antiSelfDualComponents W (antiSelfDualInclusion W w) = w := by
  obtain ⟨p0, p1, p2⟩ := antiSelfDualPart_apply (antiSelfDualInclusion W w)
  refine PiLp.ext fun a => ?_
  fin_cases a <;> simp [p0, p1, p2, antiSelfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem selfDualPart_antiSelfDualInclusion (w : SelfDualTensor W) : selfDualComponents W (antiSelfDualInclusion W w) = 0 := by
  obtain ⟨p0, p1, p2⟩ := selfDualPart_apply (antiSelfDualInclusion W w)
  refine PiLp.ext fun a => ?_
  fin_cases a <;> simp [p0, p1, p2, antiSelfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem antiSelfDualPart_selfDualInclusion (w : SelfDualTensor W) : antiSelfDualComponents W (selfDualToTwoTensor W w) = 0 := by
  obtain ⟨p0, p1, p2⟩ := antiSelfDualPart_apply (selfDualToTwoTensor W w)
  refine PiLp.ext fun a => ?_
  fin_cases a <;> simp [p0, p1, p2, selfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem selfDualInclusion_swap (w : SelfDualTensor W) (i j : Fin 4) : selfDualToTwoTensor W w j i = -selfDualToTwoTensor W w i j := by
  fin_cases i <;> fin_cases j <;> simp [selfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem antiSelfDualInclusion_swap (w : SelfDualTensor W) (i j : Fin 4) : antiSelfDualInclusion W w j i = -antiSelfDualInclusion W w i j := by
  fin_cases i <;> fin_cases j <;> simp [antiSelfDualInclusion_apply, Fin.sum_univ_three, quaternionBasis_zero, quaternionBasis_one, quaternionBasis_two, quaternionBasis_three, quaternionMk_star,
    quaternionMk_mul, imCoords_quaternionMk] <;> module
theorem norm_selfDualInclusion (w : SelfDualTensor W) : ‖selfDualToTwoTensor W w‖ = ‖w‖ := by
  have hs := norm_sq_eq_selfDualPart_add_antiSelfDualPart (selfDualToTwoTensor W w) (selfDualInclusion_swap w)
  rw [selfDualPart_selfDualInclusion, antiSelfDualPart_selfDualInclusion, norm_zero] at hs
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using hs)
  exact this
theorem norm_antiSelfDualInclusion (w : SelfDualTensor W) : ‖antiSelfDualInclusion W w‖ = ‖w‖ := by
  have hs := norm_sq_eq_selfDualPart_add_antiSelfDualPart (antiSelfDualInclusion W w) (antiSelfDualInclusion_swap w)
  rw [antiSelfDualPart_antiSelfDualInclusion, selfDualPart_antiSelfDualInclusion, norm_zero] at hs
  have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using hs)
  exact this
end SelfDualFormAlgebra
end MonopoleEquations
