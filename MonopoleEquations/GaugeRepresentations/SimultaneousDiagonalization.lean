import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
open scoped RealInnerProductSpace
open Matrix
noncomputable section
namespace MonopoleEquations
namespace ThreeByThreeOrthogonalDiagonalization

abbrev ThreeByThreeMatrix := Matrix (Fin 3) (Fin 3) ℝ
abbrev ThreeVector := Fin 3 → ℝ

theorem exists_orthonormal_common_eigenbasis (T : Fin 3 → ThreeByThreeMatrix) (hs : ∀ j, (T j).IsSymm) (hc : ∀ i j, T i * T j = T j * T i) :
    ∃ v : Fin 3 → ThreeVector, (∀ a b, v a ⬝ᵥ v b = if a = b then 1 else 0) ∧
      ∀ a j, ∃ c : ℝ, T j *ᵥ v a = c • v a := by
  classical
  let L : Fin 3 → Module.End ℝ (EuclideanSpace ℝ (Fin 3)) := fun j => Matrix.toEuclideanLin (T j)
  have hS : ∀ j, (L j).IsSymmetric := fun j => by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs j
  have hC : Pairwise (Function.onFun Commute L) := fun i j _ => by
    show L i * L j = L j * L i
    ext1 x
    change WithLp.toLp 2 (T i *ᵥ (T j *ᵥ WithLp.ofLp x)) = WithLp.toLp 2 (T j *ᵥ (T i *ᵥ WithLp.ofLp x))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc i j]
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hS hC
  have hO := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hS
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let V : (Fin 3 → ℝ) → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun γ => ⨅ j, Module.End.eigenspace (L j) (γ j)
  letI : Fintype {γ // V γ ≠ ⊥} := hI.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hI' : DirectSum.IsInternal (fun γ : {γ // V γ ≠ ⊥} => V γ) :=
    DirectSum.isInternal_ne_bot_iff.mpr hI
  have hO' := hO.comp (Subtype.val_injective (p := fun γ => V γ ≠ ⊥))
  let b := hI'.subordinateOrthonormalBasis hn hO'
  refine ⟨fun a => WithLp.ofLp (b a), ?_, ?_⟩
  · intro a c
    have h := (orthonormal_iff_ite.mp b.orthonormal) a c
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa using h
  · intro a j
    have hm := hI'.subordinateOrthonormalBasis_subordinate hn a hO'
    rw [Submodule.mem_iInf] at hm
    have h := Module.End.mem_eigenspace_iff.mp (hm j)
    refine ⟨(hI'.subordinateOrthonormalBasisIndex hn a hO').1 j, ?_⟩
    change WithLp.ofLp (L j (b a)) = _
    rw [h]
    rfl

theorem exists_orthonormal_of_pairwise_orthogonal (w : Fin 3 → ThreeVector) (hw : ∀ a b, a ≠ b → w a ⬝ᵥ w b = 0) :
    ∃ u : Fin 3 → ThreeVector, (∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) ∧
      ∀ a, ∃ c : ℝ, w a = c • u a := by
  classical
  let x : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => WithLp.toLp 2 (w a)
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => (‖x a‖⁻¹ : ℝ) • x a
  let s : Set (Fin 3) := {a | w a ≠ 0}
  have hx : ∀ a, a ∈ s → x a ≠ 0 := fun a ha h => ha (by
    have := congrArg WithLp.ofLp h; simpa [x] using this)
  have hon : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · intro i
      exact norm_smul_inv_norm (hx i.1 i.2)
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      show ⟪f i.1, f j.1⟫ = 0
      have h0 := hw j.1 i.1 (Ne.symm hne)
      simp only [f, x, inner_smul_left, inner_smul_right, EuclideanSpace.inner_toLp_toLp]
      simp [h0]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨fun a => WithLp.ofLp (b a), ?_, ?_⟩
  · intro a c
    have h := (orthonormal_iff_ite.mp b.orthonormal) a c
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa using h
  · intro a
    by_cases ha : w a = 0
    · exact ⟨0, by simp [ha]⟩
    · refine ⟨‖x a‖, ?_⟩
      have h1 := hb a ha
      have h2 : ‖x a‖ ≠ 0 := norm_ne_zero_iff.mpr (hx a ha)
      show w a = ‖x a‖ • WithLp.ofLp (b a)
      rw [h1]
      simp only [f, WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ h2, one_smul, x]

theorem mulVec_dotProduct_mulVec (A B : ThreeByThreeMatrix) (x y : ThreeVector) : (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

theorem exists_smul_eq_of_sq_dotProduct_eq (m n : ThreeVector) (hm : m ≠ 0) (h : (m ⬝ᵥ m) * (n ⬝ᵥ n) = (m ⬝ᵥ n) ^ 2) :
    ∃ t : ℝ, n = t • m := by
  have hp : m ⬝ᵥ m ≠ 0 := fun h0 => hm (dotProduct_self_eq_zero.mp h0)
  refine ⟨(m ⬝ᵥ n) / (m ⬝ᵥ m), ?_⟩
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm n m]
  field_simp
  linear_combination h

theorem exists_det_one_diag_of_orthogonal_diag (O O' M N : ThreeByThreeMatrix) (hO : O * Oᵀ = 1) (hO' : O' * O'ᵀ = 1)
    (hM : (O * M * O'ᵀ).IsDiag) (hN : (O * N * O'ᵀ).IsDiag) :
    ∃ O O' : ThreeByThreeMatrix, O * O.transpose = 1 ∧ O.det = 1 ∧ O' * O'.transpose = 1 ∧ O'.det = 1 ∧
      (O * M * O'.transpose).IsDiag ∧ (O * N * O'.transpose).IsDiag := by
  have hd : ∀ P : ThreeByThreeMatrix, P * Pᵀ = 1 → P.det * P.det = 1 := fun P h => by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have horth : ∀ (P : ThreeByThreeMatrix) (f : ThreeVector), P * Pᵀ = 1 → (∀ i, f i * f i = 1) →
      (diagonal f * P) * (diagonal f * P)ᵀ = 1 := by
    intro P f hP hf
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P,
      hP, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      show (fun i => f i * f i) = fun _ => (1 : ℝ) from funext hf, Matrix.diagonal_one]
  have hdet : ∀ (P : ThreeByThreeMatrix), P * Pᵀ = 1 → (diagonal ![P.det, 1, 1] * P).det = 1 := by
    intro P hP
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
    simpa using hd P hP
  have hsq : ∀ (P : ThreeByThreeMatrix), P * Pᵀ = 1 → ∀ i, (![P.det, 1, 1] : ThreeVector) i * ![P.det, 1, 1] i = 1 := by
    intro P hP i
    fin_cases i <;> simp [hd P hP]
  have hdg : ∀ X : ThreeByThreeMatrix, (O * X * O'ᵀ).IsDiag →
      ((diagonal ![O.det, 1, 1] * O) * X * (diagonal ![O'.det, 1, 1] * O')ᵀ).IsDiag := by
    intro X hX i j hij
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    have : diagonal ![O.det, 1, 1] * O * X * (O'ᵀ * diagonal ![O'.det, 1, 1]) =
        diagonal ![O.det, 1, 1] * (O * X * O'ᵀ) * diagonal ![O'.det, 1, 1] := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_diagonal, Matrix.diagonal_mul, hX hij]
    simp
  exact ⟨_, _, horth O _ hO (hsq O hO), hdet O hO, horth O' _ hO' (hsq O' hO'), hdet O' hO',
    hdg M hM, hdg N hN⟩

end ThreeByThreeOrthogonalDiagonalization

open ThreeByThreeOrthogonalDiagonalization in
theorem simultaneousRotationDiagonalizable : SimultaneousRotationDiagonalizable := by
  intro M N h1 h2
  have hP : Nᵀ * M = Mᵀ * N := by
    have := h1
    unfold Matrix.IsSymm at this
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at this
  have hQ : N * Mᵀ = M * Nᵀ := by
    have := h2
    unfold Matrix.IsSymm at this
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at this
  have e1 : Mᵀ * M * (Nᵀ * N) = Mᵀ * N * (Mᵀ * N) := by
    calc Mᵀ * M * (Nᵀ * N) = Mᵀ * (M * Nᵀ) * N := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (N * Mᵀ) * N := by rw [hQ]
      _ = Mᵀ * N * (Mᵀ * N) := by simp only [Matrix.mul_assoc]
  have e2 : Nᵀ * N * (Mᵀ * M) = Mᵀ * N * (Mᵀ * N) := by
    calc Nᵀ * N * (Mᵀ * M) = Nᵀ * (N * Mᵀ) * M := by simp only [Matrix.mul_assoc]
      _ = Nᵀ * (M * Nᵀ) * M := by rw [hQ]
      _ = Nᵀ * M * (Nᵀ * M) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * N * (Mᵀ * N) := by rw [hP]
  have e3 : Mᵀ * M * (Mᵀ * N) = Mᵀ * N * (Mᵀ * M) := by
    calc Mᵀ * M * (Mᵀ * N) = Mᵀ * M * (Nᵀ * M) := by rw [hP]
      _ = Mᵀ * (M * Nᵀ) * M := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (N * Mᵀ) * M := by rw [hQ]
      _ = Mᵀ * N * (Mᵀ * M) := by simp only [Matrix.mul_assoc]
  have e4 : Nᵀ * N * (Mᵀ * N) = Mᵀ * N * (Nᵀ * N) := by
    calc Nᵀ * N * (Mᵀ * N) = Nᵀ * (N * Mᵀ) * N := by simp only [Matrix.mul_assoc]
      _ = Nᵀ * (M * Nᵀ) * N := by rw [hQ]
      _ = Nᵀ * M * (Nᵀ * N) := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * N * (Nᵀ * N) := by rw [hP]
  let T : Fin 3 → ThreeByThreeMatrix := ![Mᵀ * M, Nᵀ * N, Mᵀ * N]
  have hs : ∀ j, (T j).IsSymm := by
    intro j
    fin_cases j
    · show (Mᵀ * M)ᵀ = Mᵀ * M
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    · show (Nᵀ * N)ᵀ = Nᵀ * N
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    · exact h1
  have hc : ∀ i j, T i * T j = T j * T i := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact e1.trans e2.symm
      | exact e2.trans e1.symm
      | exact e3 | exact e3.symm | exact e4 | exact e4.symm
  obtain ⟨v, hv, hev⟩ := exists_orthonormal_common_eigenbasis T hs hc
  choose c hc' using hev
  have hA : ∀ a, (Mᵀ * M) *ᵥ v a = c a 0 • v a := fun a => hc' a 0
  have hB : ∀ a, (Nᵀ * N) *ᵥ v a = c a 1 • v a := fun a => hc' a 1
  have hG : ∀ a, (Mᵀ * N) *ᵥ v a = c a 2 • v a := fun a => hc' a 2
  have hmm : ∀ a b, (M *ᵥ v a) ⬝ᵥ (M *ᵥ v b) = c b 0 * (v a ⬝ᵥ v b) := by
    intro a b; rw [mulVec_dotProduct_mulVec, hA, dotProduct_smul, smul_eq_mul]
  have hnn : ∀ a b, (N *ᵥ v a) ⬝ᵥ (N *ᵥ v b) = c b 1 * (v a ⬝ᵥ v b) := by
    intro a b; rw [mulVec_dotProduct_mulVec, hB, dotProduct_smul, smul_eq_mul]
  have hmn : ∀ a b, (M *ᵥ v a) ⬝ᵥ (N *ᵥ v b) = c b 2 * (v a ⬝ᵥ v b) := by
    intro a b; rw [mulVec_dotProduct_mulVec, hG, dotProduct_smul, smul_eq_mul]
  have hnm : ∀ a b, (N *ᵥ v a) ⬝ᵥ (M *ᵥ v b) = c b 2 * (v a ⬝ᵥ v b) := by
    intro a b; rw [mulVec_dotProduct_mulVec, hP, hG, dotProduct_smul, smul_eq_mul]
  have gram : ∀ a, c a 0 * c a 1 = c a 2 ^ 2 := by
    intro a
    have := congrArg (fun X => v a ⬝ᵥ (X *ᵥ v a)) e1
    simp only [← Matrix.mulVec_mulVec, hA, hB, hG, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, hv a a, if_true] at this
    linear_combination this
  let w : Fin 3 → ThreeVector := fun a => if M *ᵥ v a = 0 then N *ᵥ v a else M *ᵥ v a
  have hdep : ∀ a, ∃ s t : ℝ, M *ᵥ v a = s • w a ∧ N *ᵥ v a = t • w a := by
    intro a
    by_cases h0 : M *ᵥ v a = 0
    · exact ⟨0, 1, by simp [h0], by simp [w, h0]⟩
    · obtain ⟨t, ht⟩ := exists_smul_eq_of_sq_dotProduct_eq (M *ᵥ v a) (N *ᵥ v a) h0 (by
        rw [hmm, hnn, hmn, hv a a, if_pos rfl]; linear_combination gram a)
      exact ⟨1, t, by simp [w, h0], by simp [w, h0, ht]⟩
  have hw : ∀ a b, a ≠ b → w a ⬝ᵥ w b = 0 := by
    intro a b hab
    simp only [w]
    split_ifs <;> simp [hmm, hmn, hnm, hnn, hv, hab]
  obtain ⟨u, hu, huw⟩ := exists_orthonormal_of_pairwise_orthogonal w hw
  let O : ThreeByThreeMatrix := Matrix.of fun a i => u a i
  let O' : ThreeByThreeMatrix := Matrix.of fun a i => v a i
  have hOO : ∀ (x : Fin 3 → ThreeVector), (∀ a b, x a ⬝ᵥ x b = if a = b then 1 else 0) →
      (Matrix.of fun a i => x a i) * (Matrix.of fun a i => x a i)ᵀ = 1 := by
    intro x hx
    ext a b
    have := hx a b
    simp only [dotProduct] at this
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have entry : ∀ (X : ThreeByThreeMatrix) a b, (O * X * O'ᵀ) a b = u a ⬝ᵥ (X *ᵥ v b) := by
    intro X a b
    simp [O, O', Matrix.mul_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  have diag : ∀ X : ThreeByThreeMatrix, (∀ b, ∃ s : ℝ, X *ᵥ v b = s • w b) → (O * X * O'ᵀ).IsDiag := by
    intro X hX a b hab
    rw [entry]
    obtain ⟨s, hs⟩ := hX b
    obtain ⟨k, hk⟩ := huw b
    rw [hs, hk, smul_smul, dotProduct_smul, hu a b, if_neg hab]
    simp
  exact exists_det_one_diag_of_orthogonal_diag O O' M N (hOO u hu) (hOO v hv)
    (diag M fun b => ⟨_, (hdep b).choose_spec.choose_spec.1⟩)
    (diag N fun b => ⟨_, (hdep b).choose_spec.choose_spec.2⟩)

instance instFactSimultaneousRotationDiagonalizable : Fact SimultaneousRotationDiagonalizable := ⟨simultaneousRotationDiagonalizable⟩

end MonopoleEquations
