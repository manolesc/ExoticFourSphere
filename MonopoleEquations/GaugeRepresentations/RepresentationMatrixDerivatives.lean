import MonopoleEquations.GaugeRepresentations.MatrixCoefficientDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace RepresentationMatrixDeriv
variable {r s : ℕ}

theorem complexMulMatrix_one_apply (a b : Fin 2) : complexMulMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]
theorem conjImMatrix_one_apply (k l : Fin 3) : conjImMatrix 1 k l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]
theorem leftRightMulMatrix_one_one_apply (m n : Fin 4) : leftRightMulMatrix 1 1 m n = if m = n then 1 else 0 := by
  fin_cases m <;> fin_cases n <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis]

theorem one_add_smul_toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra r s) (t : ℝ) (a : Fin r) :
    ((1 : GaugeAmbientAlgebra r s) + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = 1 + t • ξ.spComponent a := rfl
theorem one_add_smul_toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (t : ℝ) (b : Fin s) :
    ((1 : GaugeAmbientAlgebra r s) + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = 1 + t • (⟨0, ξ (.inr b)⟩ : ℂ) := rfl
theorem star_spComponent (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : star (ξ.spComponent a) = -ξ.spComponent a := by
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, imaginaryQuaternion]

def bifundamentalDerivMatrix (x y : ℍ) (z : ℂ) (i j : BifundamentalIndex) : ℍ :=
  (complexMulMatrix 1 i.1 j.1 * conjImMatrix 1 i.2 j.2) • star x
    + (complexMulMatrix z i.1 j.1 * conjImMatrix 1 i.2 j.2 + complexMulMatrix 1 i.1 j.1 * imCoords (y * imaginaryUnits j.2 + imaginaryUnits j.2 * star y) i.2) • (1 : ℍ)
def doubletDerivMatrix (x : ℍ) (z : ℂ) (a b : Fin 2) : ℍ := complexMulMatrix 1 a b • star x + complexMulMatrix z a b • (1 : ℍ)
def quaternionBlockDerivMatrix (x y z : ℍ) (m n : Fin 4) : ℍ := leftRightMulMatrix 1 1 m n • star x + quaternionCoords (y * quaternionBasis n + quaternionBasis n * star z) m • (1 : ℍ)

theorem hasDerivAt_bifundamentalMatrix (x y : ℍ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => bifundamentalMatrix (1 + t • x) (1 + t • y) (1 + t • z)) (bifundamentalDerivMatrix x y z) 0 := by
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  exact (((hasDerivAt_complexMulMatrix_one_add_smul z i.1 j.1).mul (hasDerivAt_conjImMatrix y i.2 j.2)).smul (hasDerivAt_star_one_add_smul x)).congr_deriv (by simp [bifundamentalDerivMatrix])

theorem hasDerivAt_doubletMatrix (x : ℍ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => doubletMatrix (1 + t • x) (1 + t • z)) (doubletDerivMatrix x z) 0 := by
  rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
  exact ((hasDerivAt_complexMulMatrix_one_add_smul z a b).smul (hasDerivAt_star_one_add_smul x)).congr_deriv (by simp [doubletDerivMatrix])

theorem hasDerivAt_trifundamentalHalfMatrix (x y z : ℍ) :
    HasDerivAt (fun t : ℝ => trifundamentalHalfMatrix (1 + t • x) (1 + t • y) (1 + t • z)) (quaternionBlockDerivMatrix x y z) 0 := by
  rw [hasDerivAt_pi]; intro m; rw [hasDerivAt_pi]; intro n
  exact ((hasDerivAt_leftRightMulMatrix y z m n).smul (hasDerivAt_star_one_add_smul x)).congr_deriv (by simp [quaternionBlockDerivMatrix])

theorem hasDerivAt_blockDiagonal {ι κ : Type} [Fintype ι] [Fintype κ] (M : ℝ → ι → ι → ℍ) (N : ℝ → κ → κ → ℍ) (M' : ι → ι → ℍ)
    (N' : κ → κ → ℍ) (hM : HasDerivAt M M' 0) (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun t => blockDiagonal (M t) (N t)) (blockDiagonal M' N') 0 := by
  rw [hasDerivAt_pi]; rintro (i | i) <;> rw [hasDerivAt_pi] <;> rintro (j | j)
  · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hM i) j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hN i) j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differentiable_bifundamentalMatrix {f g : E → ℍ} {h : E → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) : Differentiable ℝ fun e => bifundamentalMatrix (f e) (g e) (h e) := by
  rw [differentiable_pi]; intro i; rw [differentiable_pi]; intro j
  exact (((differentiable_complexMulMatrix_apply i.1 j.1).comp hh).mul ((differentiable_conjImMatrix_apply i.2 j.2).comp hg)).smul (differentiable_star.comp hf)

theorem differentiable_doubletMatrix {f : E → ℍ} {h : E → ℂ} (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    Differentiable ℝ fun e => doubletMatrix (f e) (h e) := by
  rw [differentiable_pi]; intro a; rw [differentiable_pi]; intro b
  exact ((differentiable_complexMulMatrix_apply a b).comp hh).smul (differentiable_star.comp hf)

theorem differentiable_trifundamentalHalfMatrix {f g h : E → ℍ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) : Differentiable ℝ fun e => trifundamentalHalfMatrix (f e) (g e) (h e) := by
  rw [differentiable_pi]; intro m; rw [differentiable_pi]; intro n
  exact ((differentiable_leftRightMulMatrix_apply m n).comp (hg.prodMk hh)).smul (differentiable_star.comp hf)

theorem differentiable_blockDiagonal {ι κ : Type} [Fintype ι] [Fintype κ] {M : E → ι → ι → ℍ} {N : E → κ → κ → ℍ} (hM : Differentiable ℝ M)
    (hN : Differentiable ℝ N) : Differentiable ℝ fun e => blockDiagonal (M e) (N e) := by
  rw [differentiable_pi]; rintro (i | i) <;> rw [differentiable_pi] <;> rintro (j | j)
  · exact differentiable_pi.1 (differentiable_pi.1 hM i) j
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_pi.1 (differentiable_pi.1 hN i) j

theorem differentiable_fst_apply (a : Fin r) : Differentiable ℝ fun g : GaugeAmbientAlgebra r s => g.1 a := by fun_prop
theorem differentiable_snd_apply (b : Fin s) : Differentiable ℝ fun g : GaugeAmbientAlgebra r s => g.2 b := by fun_prop

end RepresentationMatrixDeriv
end MonopoleEquations
