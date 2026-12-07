import MonopoleEquations.GaugeRepresentations.RepresentationMatrixDerivatives
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace RepresentationMatrixDeriv

theorem complexMulMatrix_pureImaginary (θ : ℝ) (a b : Fin 2) : complexMulMatrix ⟨0, θ⟩ a b = θ * complexMulMatrix Complex.I a b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix]

theorem sum_mul_bifundamentalEntries_eq (x : ℍ) (θ : ℝ) (C : Fin 3 → ℝ) (v : BifundamentalIndex → ℍ) (a : Fin 2) (k : Fin 3) :
    ∑ j : BifundamentalIndex, v j * (((if a = j.1 then (1:ℝ) else 0) * (if k = j.2 then (1:ℝ) else 0)) • -x
      + (complexMulMatrix ⟨0, θ⟩ a j.1 * (if k = j.2 then (1:ℝ) else 0) + (if a = j.1 then (1:ℝ) else 0) * C j.2) • (1:ℍ))
    = -(v (a, k) * x) + ∑ l, C l • v (a, l) + θ • ∑ b, complexMulMatrix Complex.I a b • v (b, k) := by
  simp [Fintype.sum_prod_type, mul_add, mul_smul_comm, add_smul, Finset.sum_add_distrib, ite_mul, mul_ite,
    ite_smul, Finset.smul_sum, complexMulMatrix_pureImaginary, mul_smul]
  abel

theorem sum_mul_doubletEntries_eq (x : ℍ) (θ : ℝ) (v : Fin 2 → ℍ) (a : Fin 2) :
    ∑ b, v b * ((if a = b then (1:ℝ) else 0) • -x + complexMulMatrix ⟨0, θ⟩ a b • (1:ℍ))
    = -(v a * x) + θ • ∑ b, complexMulMatrix Complex.I a b • v b := by
  simp [mul_add, mul_smul_comm, Finset.sum_add_distrib, ite_smul, Finset.smul_sum, complexMulMatrix_pureImaginary, mul_smul]

theorem sum_mul_quaternionBlockEntries_eq (x : ℍ) (C : Fin 4 → ℝ) (v : Fin 4 → ℍ) (m : Fin 4) :
    ∑ n, v n * ((if m = n then (1:ℝ) else 0) • -x + C n • (1:ℍ))
    = -(v m * x) + ∑ n, C n • v n := by
  simp [mul_add, mul_smul_comm, Finset.sum_add_distrib, ite_smul]

theorem sum_mul_bifundamentalDerivMatrix (x y : ℍ) (θ : ℝ) (hx : star x = -x) (hy : star y = -y) (v : BifundamentalIndex → ℍ) (i : BifundamentalIndex) :
    ∑ j, v j * bifundamentalDerivMatrix x y ⟨0, θ⟩ i j = bifundamentalAction x y θ v i := by
  obtain ⟨a, k⟩ := i
  refine Eq.trans ?_ ((sum_mul_bifundamentalEntries_eq x θ (fun l => imCoords (y * imaginaryUnits l + imaginaryUnits l * star y) k) v a k).trans ?_)
  · simp only [bifundamentalDerivMatrix, complexMulMatrix_one_apply, conjImMatrix_one_apply, hx]
  · simp only [bifundamentalAction, hy, mul_neg, ← sub_eq_add_neg]

theorem sum_mul_doubletDerivMatrix (x : ℍ) (θ : ℝ) (hx : star x = -x) (v : Fin 2 → ℍ) (a : Fin 2) :
    ∑ b, v b * doubletDerivMatrix x ⟨0, θ⟩ a b = doubletAction x θ v a := by
  refine Eq.trans ?_ (sum_mul_doubletEntries_eq x θ v a)
  simp only [doubletDerivMatrix, complexMulMatrix_one_apply, hx]

theorem sum_mul_quaternionBlockDerivMatrix (x y z : ℍ) (hx : star x = -x) (hz : star z = -z) (v : Fin 4 → ℍ) (m : Fin 4) :
    ∑ n, v n * quaternionBlockDerivMatrix x y z m n = trifundamentalAction x y z v m := by
  refine Eq.trans ?_ ((sum_mul_quaternionBlockEntries_eq x (fun n => quaternionCoords (y * quaternionBasis n + quaternionBasis n * star z) m) v m).trans ?_)
  · simp only [quaternionBlockDerivMatrix, leftRightMulMatrix_one_one_apply, hx]
  · simp only [trifundamentalAction, hz, mul_neg, ← sub_eq_add_neg]

theorem sum_mul_blockDiagonal_inl {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → ι → ℍ) (D' : κ → κ → ℍ)
    (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) :
    ∑ j, v j * blockDiagonal D D' (.inl i) j = ∑ j, v (.inl j) * D i j := by
  simp [Fintype.sum_sum_type, blockDiagonal]

theorem sum_mul_blockDiagonal_inr {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → ι → ℍ) (D' : κ → κ → ℍ)
    (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) :
    ∑ j, v j * blockDiagonal D D' (.inr i) j = ∑ j, v (.inr j) * D' i j := by
  simp [Fintype.sum_sum_type, blockDiagonal]

end RepresentationMatrixDeriv

open RepresentationMatrixDeriv

theorem bifundamentalRepInfinitesimalActionEq : BifundamentalRepInfinitesimalActionEq := by
  intro ξ v i
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 2 1 => bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) 1 :=
    (differentiable_bifundamentalMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_snd_apply 0)).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 2 1 => bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0))
      (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (bifundamentalDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) ⟨0, ξ (.inr 0)⟩) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_bifundamentalMatrix _ _ _
  exact (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v i).trans (sum_mul_bifundamentalDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 1) (fun j => v j) i)

theorem bifundamentalDoubletFirstRepInfinitesimalActionEq : BifundamentalDoubletFirstRepInfinitesimalActionEq := by
  intro ξ v
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 2 2 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1))) 1 :=
    (differentiable_blockDiagonal (differentiable_bifundamentalMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_snd_apply 0))
      (differentiable_doubletMatrix (differentiable_fst_apply 0) (differentiable_snd_apply 1))).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 2 2 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1))) (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (blockDiagonal (bifundamentalDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) ⟨0, ξ (.inr 0)⟩) (doubletDerivMatrix (ξ.spComponent 0) ⟨0, ξ (.inr 1)⟩)) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_bifundamentalMatrix _ _ _) (hasDerivAt_doubletMatrix _ _)
  refine ⟨fun i => ?_, fun a => ?_⟩
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl]
    exact sum_mul_bifundamentalDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 1) _ i
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inr]
    exact sum_mul_doubletDerivMatrix _ _ (star_spComponent ξ 0) _ a

theorem bifundamentalDoubletSecondRepInfinitesimalActionEq : BifundamentalDoubletSecondRepInfinitesimalActionEq := by
  intro ξ v
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 2 2 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 1) (g.2 1))) 1 :=
    (differentiable_blockDiagonal (differentiable_bifundamentalMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_snd_apply 0))
      (differentiable_doubletMatrix (differentiable_fst_apply 1) (differentiable_snd_apply 1))).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 2 2 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 1) (g.2 1))) (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (blockDiagonal (bifundamentalDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) ⟨0, ξ (.inr 0)⟩) (doubletDerivMatrix (ξ.spComponent 1) ⟨0, ξ (.inr 1)⟩)) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_bifundamentalMatrix _ _ _) (hasDerivAt_doubletMatrix _ _)
  refine ⟨fun i => ?_, fun a => ?_⟩
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl]
    exact sum_mul_bifundamentalDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 1) _ i
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inr]
    exact sum_mul_doubletDerivMatrix _ _ (star_spComponent ξ 1) _ a

theorem bifundamentalTrifundamentalRepInfinitesimalActionEq : BifundamentalTrifundamentalRepInfinitesimalActionEq := by
  intro ξ v
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 3 1 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) 1 :=
    (differentiable_blockDiagonal (differentiable_bifundamentalMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_snd_apply 0))
      (differentiable_trifundamentalHalfMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_fst_apply 2))).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 3 1 =>
      blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (blockDiagonal (bifundamentalDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) ⟨0, ξ (.inr 0)⟩) (quaternionBlockDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2))) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_bifundamentalMatrix _ _ _) (hasDerivAt_trifundamentalHalfMatrix _ _ _)
  refine ⟨fun i => ?_, fun m => ?_⟩
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl]
    exact sum_mul_bifundamentalDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 1) _ i
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inr]
    exact sum_mul_quaternionBlockDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 2) _ m

theorem circleQuaternionRepInfinitesimalActionEq : CircleQuaternionRepInfinitesimalActionEq := by
  intro ξ v i
  have hM : DifferentiableAt ℝ (fun (g : GaugeAmbientAlgebra 0 1) (_ _ : Fin 1) => quaternionMk (g.2 0).re (-(g.2 0).im) 0 0) 1 := by
    refine Differentiable.differentiableAt ?_
    rw [differentiable_pi]; intro _; rw [differentiable_pi]; intro _
    exact conjToQuaternionCLM.differentiable.comp (differentiable_snd_apply 0)
  have hD : HasDerivAt (fun t : ℝ => (fun (g : GaugeAmbientAlgebra 0 1) (_ _ : Fin 1) => quaternionMk (g.2 0).re (-(g.2 0).im) 0 0)
      (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (fun _ _ => conjToQuaternionCLM ⟨0, ξ (.inr 0)⟩) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_snd]
    rw [hasDerivAt_pi]; intro _; rw [hasDerivAt_pi]; intro _
    exact hasDerivAt_quaternionMk_conj_one_add_smul _
  refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v i).trans ?_
  rw [Fin.sum_univ_one, Subsingleton.elim i 0, conjToQuaternionCLM_apply]
  ext <;> simp [imaginaryUnits] <;> ring

instance instFactBifundamentalRepInfinitesimalActionEq : Fact BifundamentalRepInfinitesimalActionEq := ⟨bifundamentalRepInfinitesimalActionEq⟩
instance instFactBifundamentalDoubletFirstRepInfinitesimalActionEq : Fact BifundamentalDoubletFirstRepInfinitesimalActionEq := ⟨bifundamentalDoubletFirstRepInfinitesimalActionEq⟩
instance instFactBifundamentalDoubletSecondRepInfinitesimalActionEq : Fact BifundamentalDoubletSecondRepInfinitesimalActionEq := ⟨bifundamentalDoubletSecondRepInfinitesimalActionEq⟩
instance instFactBifundamentalTrifundamentalRepInfinitesimalActionEq : Fact BifundamentalTrifundamentalRepInfinitesimalActionEq := ⟨bifundamentalTrifundamentalRepInfinitesimalActionEq⟩
instance instFactCircleQuaternionRepInfinitesimalActionEq : Fact CircleQuaternionRepInfinitesimalActionEq := ⟨circleQuaternionRepInfinitesimalActionEq⟩

end MonopoleEquations
