import MonopoleEquations.ThickenedFiniteIndexSystems.SmoothSquareRootNearOne
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrthonormalKernelFrame
open ParametrizedGaugeSystem EquivariantKernelBundle

theorem contDiffAt_prod_const {E Λ H F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E → Λ →L[ℝ] H) (Q : Λ →L[ℝ] F) (z : E) (h : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (fun z => (P z).prod Q) z := by
  have : (fun z => (P z).prod Q) = fun z => (ContinuousLinearMap.inl ℝ H F).comp (P z) +
      (ContinuousLinearMap.inr ℝ H F).comp Q := by
    funext z; ext1 v <;> simp
  rw [this]
  exact (contDiffAt_const.clm_comp h).add contDiffAt_const

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (Θ : EquivariantKernelBundle X Y G Λ H)

theorem exists_isOrthonormalKernelFrame (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ} (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {x : X}
    (hx : (t, x) ∈ Θ.domain) : ∃ φ : RealCoordinateSpace r →L[ℝ] Λ, Θ.IsOrthonormalKernelFrame t x φ := by
  obtain ⟨-, hfin, hr⟩ := hΘ.surjective_kernelOperator_and_finrank_ker t x hx
  obtain ⟨w, hwK, hw⟩ := exists_orthonormal_family_mem _ hr (Θ.innerProduct t) (hΘ.innerProduct_comm t) (hΘ.innerProduct_self_pos t)
  have hP : ∀ i, Θ.kernelOperator t x (w i) = 0 := fun i => hwK i
  refine ⟨∑ i, (EuclideanSpace.proj i : RealCoordinateSpace r →L[ℝ] ℝ).smulRight (w i),
    isOrthonormalKernelFrame_of_orthonormal Θ hfin hr ?_ (bilinear_sum_smulRight_eq_inner _ w hw)⟩
  intro v
  simp [map_sum, map_smul, hP]

theorem exists_smooth_local_isOrthonormalKernelFrame [CompleteSpace Λ] [CompleteSpace H] (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ}
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (z₀ : ℝ × X) (hz₀ : z₀ ∈ Θ.domain) :
    ∃ (N : Set (ℝ × X)) (φ : ℝ × X → RealCoordinateSpace r →L[ℝ] Λ), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ Θ.domain ∧
      ContDiffOn ℝ ∞ φ N ∧ ∀ z ∈ N, Θ.IsOrthonormalKernelFrame z.1 z.2 (φ z) := by
  obtain ⟨φe, hφe⟩ := exists_isOrthonormalKernelFrame Θ 𝒢 hΘ (t := z₀.1) (x := z₀.2) hz₀
  set Q := Θ.frameCoordinates z₀.1 φe with hQ
  let T : ℝ × X → Λ →L[ℝ] H × RealCoordinateSpace r := fun z => (Θ.kernelOperator z.1 z.2).prod Q
  have hTd : ∀ z ∈ Θ.domain, ContDiffAt ℝ ∞ T z := fun z hz =>
    contDiffAt_prod_const (fun z : ℝ × X => Θ.kernelOperator z.1 z.2) Q z
      ((hΘ.contDiffOn_kernelOperator z hz).contDiffAt (hΘ.isOpen_domain.mem_nhds hz))
  have hT0 : (T z₀).IsInvertible := isInvertible_prod_kernelOperator_frameCoordinates Θ hφe (hΘ.surjective_kernelOperator_and_finrank_ker _ _ hz₀).1
  set N1 := Θ.domain ∩ T ⁻¹' range ((↑) : (Λ ≃L[ℝ] H × RealCoordinateSpace r) → Λ →L[ℝ] H × RealCoordinateSpace r) with hN1d
  have hN1 : IsOpen N1 := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hTd z hz).continuousAt.continuousWithinAt) hΘ.isOpen_domain ContinuousLinearEquiv.isOpen
  let φ0 : ℝ × X → RealCoordinateSpace r →L[ℝ] Λ := fun z => (T z).inverse ∘L ContinuousLinearMap.inr ℝ H (RealCoordinateSpace r)
  have hφ0 : ∀ z ∈ N1, ∀ a, Θ.kernelOperator z.1 z.2 (φ0 z a) = 0 ∧ Q (φ0 z a) = a := by
    rintro z ⟨-, e, he⟩ a
    have h1 : T z (φ0 z a) = (0, a) := by
      show T z ((T z).inverse (ContinuousLinearMap.inr ℝ H (RealCoordinateSpace r) a)) = (0, a)
      rw [← he, ContinuousLinearMap.inverse_equiv]
      simp
    simpa [T, Prod.ext_iff] using h1
  have hφ0d : ∀ z ∈ N1, ContDiffAt ℝ ∞ φ0 z := by
    rintro z ⟨hz, e, he⟩
    have h1 : ContDiffAt ℝ ∞ (fun z => (T z).inverse) z :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse ⟨e, he⟩).comp z (hTd z hz)
    exact h1.clm_comp contDiffAt_const
  have hφ0z : φ0 z₀ = φe := by
    obtain ⟨e, he⟩ := hT0
    ext1 a
    have h2 : T z₀ (φe a) = (0, a) := by
      simp [T, kernelOperator_apply_frame_eq_zero Θ hφe, hQ, frameCoordinates_apply_frame Θ hφe]
    have h2' : e (φe a) = (0, a) := by rw [← ContinuousLinearEquiv.coe_coe, he]; exact h2
    show (T z₀).inverse (ContinuousLinearMap.inr ℝ H (RealCoordinateSpace r) a) = φe a
    rw [← he, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inr_apply, ← h2']
    simp
  let Gm : ℝ × X → StandardInnerSpaceEnd r := fun z => Θ.frameCoordinates z.1 (φ0 z) ∘L φ0 z
  have hGd : ∀ z ∈ N1, ContDiffAt ℝ ∞ Gm z := fun z hz =>
    ((contDiff_frameCoordinates Θ hΘ.contDiff_innerProduct).contDiffAt.comp z (contDiffAt_fst.prodMk (hφ0d z hz))).clm_comp
      (hφ0d z hz)
  have hGs : ∀ z, star (Gm z) = Gm z := by
    intro z
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro a b
    show ⟪Θ.frameCoordinates z.1 (φ0 z) (φ0 z a), b⟫ = ⟪a, Θ.frameCoordinates z.1 (φ0 z) (φ0 z b)⟫
    rw [real_inner_comm, inner_frameCoordinates, inner_frameCoordinates, hΘ.innerProduct_comm]
  have hG0 : Gm z₀ = 1 := by
    show Θ.frameCoordinates z₀.1 (φ0 z₀) ∘L φ0 z₀ = 1
    rw [hφ0z]; exact frameCoordinates_comp_frame Θ hφe
  obtain ⟨U, hU, h1U, k, hk⟩ := exists_smooth_sqrt_near_one r
  have hN : IsOpen (N1 ∩ Gm ⁻¹' U) := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hGd z hz).continuousAt.continuousWithinAt) hN1 hU
  have hz₀N1 : z₀ ∈ N1 := ⟨hz₀, hT0⟩
  refine ⟨N1 ∩ Gm ⁻¹' U, fun z => φ0 z ∘L Ring.inverse (k (Gm z)), hN,
    ⟨hz₀N1, by simp [hG0, h1U]⟩, fun z hz => hz.1.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzk, -, hu, -⟩ := hk _ hz.2
    obtain ⟨u, hu'⟩ := hu
    have h3 : ContDiffAt ℝ ∞ (fun z => Ring.inverse (k (Gm z))) z := by
      have := contDiffAt_ringInverse (n := ∞) ℝ u
      rw [hu'] at this
      exact this.comp z (hzk.comp z (hGd z hz.1))
    exact ((hφ0d z hz.1).clm_comp h3).contDiffWithinAt
  · intro z hz
    obtain ⟨-, hsq, hu, hsy⟩ := hk _ hz.2
    set S := k (Gm z)
    set B := Ring.inverse S
    have hBS : B * S = 1 := Ring.inverse_mul_cancel S hu
    have hSB : S * B = 1 := Ring.mul_inverse_cancel S hu
    have hSs : star S = S := hsy (hGs z)
    have hBs : star B = B := by
      have h4 : star B * S = 1 := by rw [← hSs, ← star_mul, hSB, star_one]
      calc star B = star B * (S * B) := by rw [hSB, mul_one]
        _ = B := by rw [← mul_assoc, h4, one_mul]
    have hBGB : B * Gm z * B = 1 := by
      rw [← hsq]
      calc B * (S * S) * B = (B * S) * (S * B) := by simp only [mul_assoc]
        _ = 1 := by rw [hBS, hSB, one_mul]
    obtain ⟨-, hfin, hr⟩ := hΘ.surjective_kernelOperator_and_finrank_ker _ _ hz.1.1
    refine isOrthonormalKernelFrame_of_orthonormal Θ hfin hr (fun v => (hφ0 z hz.1 _).1) (fun a b => ?_)
    show Θ.innerProduct z.1 (φ0 z (B a)) (φ0 z (B b)) = ⟪a, b⟫
    calc Θ.innerProduct z.1 (φ0 z (B a)) (φ0 z (B b)) = ⟪B a, Gm z (B b)⟫ := (inner_frameCoordinates Θ _ _ _ _).symm
      _ = ⟪a, (B * Gm z * B) b⟫ := by
        rw [← ContinuousLinearMap.adjoint_inner_right B a (Gm z (B b)),
          ← ContinuousLinearMap.star_eq_adjoint, hBs]
        rfl
      _ = ⟪a, b⟫ := by rw [hBGB]; rfl

end OrthonormalKernelFrame
end MonopoleEquations
