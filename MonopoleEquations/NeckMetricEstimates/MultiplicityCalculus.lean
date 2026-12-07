import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
import MonopoleEquations.NeckMetricEstimates.OrthogonalComplexStructureInstance
open scoped RealInnerProductSpace ENNReal
open Set
noncomputable section
namespace MonopoleEquations
namespace MultiplicityBounds
open ComplexStructureNormalizer LeftRightQuaternionMul QuaternionStarNorm

theorem realMatrixActionCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (v : RealFourSpace) : realMatrixActionCLM A v = WithLp.toLp 2
    ![A 0 0 * v 0 + A 0 1 * v 2, A 0 0 * v 1 + A 0 1 * v 3,
      A 1 0 * v 0 + A 1 1 * v 2, A 1 0 * v 1 + A 1 1 * v 3] := by
  ext m; fin_cases m <;> simp [realMatrixActionCLM]

theorem realMatrixActionCLM_complexStructure (A : Matrix (Fin 2) (Fin 2) ℝ) (v : RealFourSpace) : realMatrixActionCLM A (complexStructure v) = complexStructure (realMatrixActionCLM A v) := by
  ext m; fin_cases m <;> simp [realMatrixActionCLM_apply, complexStructure_apply] <;> ring

theorem det_realMatrixActionCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : (realMatrixActionCLM A).det = A.det ^ 2 := by
  rw [det_eq_det_matrix_single]
  have hM : (Matrix.of fun m n : Fin 4 => realMatrixActionCLM A (EuclideanSpace.single n 1) m) =
      !![A 0 0, 0, A 0 1, 0; 0, A 0 0, 0, A 0 1; A 1 0, 0, A 1 1, 0; 0, A 1 0, 0, A 1 1] := by
    ext m n
    fin_cases m <;> fin_cases n <;> simp [realMatrixActionCLM_apply]
  rw [hM, Matrix.det_fin_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl,
    show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl]
  ring

theorem realMatrixActionCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) : realMatrixActionCLM (A * B) = realMatrixActionCLM A ∘L realMatrixActionCLM B := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext m; fin_cases m <;> simp [realMatrixActionCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem realMatrixActionCLM_one : realMatrixActionCLM 1 = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext m; fin_cases m <;> simp [realMatrixActionCLM_apply]

theorem isInvertible_realMatrixActionCLM_of_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det ≠ 0) : (realMatrixActionCLM A).IsInvertible := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have h2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
  refine ⟨ContinuousLinearEquiv.equivOfInverse (realMatrixActionCLM A) (realMatrixActionCLM A⁻¹) (fun v => ?_) (fun v => ?_), rfl⟩
  · rw [← ContinuousLinearMap.comp_apply, ← realMatrixActionCLM_mul, h2, realMatrixActionCLM_one]; rfl
  · rw [← ContinuousLinearMap.comp_apply, ← realMatrixActionCLM_mul, h1, realMatrixActionCLM_one]; rfl

theorem realFourSpaceToComplexPair_realMatrixActionCLM (A : Matrix (Fin 2) (Fin 2) ℝ) (v : RealFourSpace) : realFourSpaceToComplexPair (realMatrixActionCLM A v) =
    (A 0 0 * (realFourSpaceToComplexPair v).1 + A 0 1 * (realFourSpaceToComplexPair v).2, A 1 0 * (realFourSpaceToComplexPair v).1 + A 1 1 * (realFourSpaceToComplexPair v).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair, realMatrixActionCLM_apply]

theorem multiplicityLe_card_of_forall_eq_apply {Y κ : Type} (ψ : RealFourSpace → Y) (D : Set RealFourSpace) (T : Finset κ) (t : κ → RealFourSpace → RealFourSpace)
    (h : ∀ x ∈ D, ∀ x' ∈ D, ψ x = ψ x' → ∃ k ∈ T, x' = t k x) : MultiplicityLe ψ D T.card := by
  intro y
  rcases (D ∩ ψ ⁻¹' {y}).eq_empty_or_nonempty with h0 | ⟨x, hxD, hxy⟩
  · simp [h0]
  · have hs : D ∩ ψ ⁻¹' {y} ⊆ (fun k => t k x) '' (T : Set κ) := by
      rintro x' ⟨hx'D, hx'y⟩
      have e0 : ψ x = ψ x' := by
        rw [mem_preimage, mem_singleton_iff] at hxy hx'y
        rw [hxy, hx'y]
      obtain ⟨k, hk, e⟩ := h x hxD x' hx'D e0
      exact ⟨k, hk, e.symm⟩
    calc (D ∩ ψ ⁻¹' {y}).encard ≤ ((fun k => t k x) '' (T : Set κ)).encard := encard_le_encard hs
      _ ≤ (T : Set κ).encard := encard_image_le _ _
      _ = T.card := encard_coe_eq_coe_finsetCard T

theorem mem_Icc_neg_floor_floor_of_abs_le {a : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ a) : m ∈ Finset.Icc (-⌊a⌋) ⌊a⌋ := by
  have h' := abs_le.mp h
  rw [Finset.mem_Icc]
  refine ⟨?_, Int.le_floor.mpr h'.2⟩
  have : -m ≤ ⌊a⌋ := Int.le_floor.mpr (by push_cast; linarith [h'.1])
  linarith

theorem card_Icc_neg_floor_floor_le {a : ℝ} (ha : 0 ≤ a) : ((Finset.Icc (-⌊a⌋) ⌊a⌋).card : ℝ) ≤ 2 * a + 1 := by
  have h0 : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ha
  have h1 : ((Finset.Icc (-⌊a⌋) ⌊a⌋).card : ℤ) = 2 * ⌊a⌋ + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]; ring
  have h2 : ((Finset.Icc (-⌊a⌋) ⌊a⌋).card : ℝ) = 2 * (⌊a⌋ : ℝ) + 1 := by exact_mod_cast h1
  rw [h2]
  linarith [Int.floor_le a]

theorem exists_multiplicityLe_le_card_mul_of_bounded {Y κ : Type} [Fintype κ] (ψ : RealFourSpace → Y) (D : Set RealFourSpace) (a b : ℝ)
    (t : κ → ℤ → ℤ → RealFourSpace → RealFourSpace) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (H : ∀ x ∈ D, ∀ x' ∈ D, ψ x = ψ x' →
      ∃ k, ∃ m n : ℤ, |(m : ℝ)| ≤ a ∧ |(n : ℝ)| ≤ b ∧ x' = t k m n x) :
    ∃ N : ℕ, MultiplicityLe ψ D N ∧ (N : ℝ) ≤ Fintype.card κ * (2 * a + 1) * (2 * b + 1) := by
  classical
  let T : Finset (κ × ℤ × ℤ) :=
    Finset.univ ×ˢ (Finset.Icc (-⌊a⌋) ⌊a⌋ ×ˢ Finset.Icc (-⌊b⌋) ⌊b⌋)
  refine ⟨T.card, multiplicityLe_card_of_forall_eq_apply ψ D T (fun k => t k.1 k.2.1 k.2.2) ?_, ?_⟩
  · intro x hx x' hx' e
    obtain ⟨k, m, n, hm, hn, h⟩ := H x hx x' hx' e
    refine ⟨(k, m, n), ?_, h⟩
    simp only [T, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨mem_Icc_neg_floor_floor_of_abs_le hm, mem_Icc_neg_floor_floor_of_abs_le hn⟩
  · have hc : (T.card : ℝ) = Fintype.card κ * (Finset.Icc (-⌊a⌋) ⌊a⌋).card *
        (Finset.Icc (-⌊b⌋) ⌊b⌋).card := by
      simp only [T, Finset.card_product, Finset.card_univ]
      push_cast; ring
    rw [hc]
    have h1 := card_Icc_neg_floor_floor_le ha
    have h2 := card_Icc_neg_floor_floor_le hb
    have h3 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    gcongr

theorem injOn_iff_multiplicityLe_one {Y : Type} (ψ : RealFourSpace → Y) (D : Set RealFourSpace) : InjOn ψ D ↔ MultiplicityLe ψ D 1 := by
  constructor
  · intro h y
    have : (D ∩ ψ ⁻¹' {y}).encard ≤ 1 := by
      rw [encard_le_one_iff]
      rintro x x' ⟨hx, hy⟩ ⟨hx', hy'⟩
      rw [mem_preimage, mem_singleton_iff] at hy hy'
      exact h hx hx' (hy.trans hy'.symm)
    simpa using this
  · intro h x hx x' hx' e
    have h1 : (D ∩ ψ ⁻¹' {ψ x}).encard ≤ 1 := by simpa using h (ψ x)
    exact encard_le_one_iff.mp h1 x x' ⟨hx, rfl⟩ ⟨hx', by simp [e]⟩

theorem multiplicityLe_comp {Y : Type} (ψ : RealFourSpace → Y) (φ : RealFourSpace → RealFourSpace) (D D' : Set RealFourSpace) (m n : ℕ)
    (hφ : MapsTo φ D D') (hm : MultiplicityLe φ D m) (hn : MultiplicityLe ψ D' n) : MultiplicityLe (ψ ∘ φ) D (m * n) := by
  intro y
  have hA : (D' ∩ ψ ⁻¹' {y}).encard ≤ n := hn y
  have hfin : (D' ∩ ψ ⁻¹' {y}).Finite := finite_of_encard_le_coe hA
  have hs : D ∩ (ψ ∘ φ) ⁻¹' {y} ⊆ ⋃ z ∈ hfin.toFinset, D ∩ φ ⁻¹' {z} := by
    rintro x ⟨hx, hy⟩
    simp only [mem_iUnion]
    exact ⟨φ x, by simpa using ⟨hφ hx, hy⟩, hx, rfl⟩
  calc (D ∩ (ψ ∘ φ) ⁻¹' {y}).encard ≤ (⋃ z ∈ hfin.toFinset, D ∩ φ ⁻¹' {z}).encard :=
        encard_le_encard hs
    _ ≤ ∑ z ∈ hfin.toFinset, (D ∩ φ ⁻¹' {z}).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _z ∈ hfin.toFinset, (m : ℕ∞) := Finset.sum_le_sum fun z _ => hm z
    _ = (hfin.toFinset.card : ℕ∞) * m := by simp
    _ ≤ (n : ℕ∞) * m := by
        have hc : (hfin.toFinset.card : ℕ∞) ≤ n := by
          rw [← encard_coe_eq_coe_finsetCard, hfin.coe_toFinset]
          exact hA
        exact mul_le_mul' hc le_rfl
    _ = ((m * n : ℕ) : ℕ∞) := by push_cast; ring

end MultiplicityBounds
open MultiplicityBounds

theorem multiplicityCalculus_mk : MultiplicityCalculus where
  realMatrixActionCLM_spec := fun A _ => ⟨realMatrixActionCLM_complexStructure A, det_realMatrixActionCLM A, realMatrixActionCLM_mul A _, realMatrixActionCLM_one, isInvertible_realMatrixActionCLM_of_det_ne_zero A, realFourSpaceToComplexPair_realMatrixActionCLM A⟩
  multiplicityLe_card_of_finset_transforms := multiplicityLe_card_of_forall_eq_apply
  multiplicityLe_of_integer_translates := exists_multiplicityLe_le_card_mul_of_bounded
  injOn_iff_multiplicityLe_one := injOn_iff_multiplicityLe_one
  multiplicityLe_comp := multiplicityLe_comp

instance instFactMultiplicityCalculus : Fact MultiplicityCalculus := ⟨multiplicityCalculus_mk⟩

end MonopoleEquations
