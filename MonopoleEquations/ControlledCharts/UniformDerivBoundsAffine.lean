import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.PotentialComplexSecondDerivBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

abbrev coordProj (i : Fin 4) : RealFourSpace →L[ℝ] ℝ := EuclideanSpace.proj i

lemma coordProj_apply (i : Fin 4) (x : RealFourSpace) : coordProj i x = x i := rfl

lemma norm_coordProj_le_one (i : Fin 4) : ‖coordProj i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, coordProj_apply]; exact PiLp.norm_apply_le x i

lemma abs_apply_lt_two_of_mem_ball {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) (i : Fin 4) : |x i| < 2 := by
  have h1 := PiLp.norm_apply_le x i
  rw [mem_ball_zero_iff] at hx
  rw [← Real.norm_eq_abs]; linarith

lemma abs_mul_mul_apply_le_of_mem_ball {x : RealFourSpace} (hx : x ∈ ball (0 : RealFourSpace) 2) (i : Fin 4) {m r : ℝ} (hm : m ∈ Icc (1 : ℝ) 2)
    (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) : |m * r * x i| ≤ 1 / 10 ^ 5 := by
  have h := abs_apply_lt_two_of_mem_ball hx i
  rw [abs_mul, abs_mul, abs_of_pos (by linarith [hm.1] : 0 < m), abs_of_pos hr]
  have : m * r ≤ 2 * (1 / 10 ^ 6) := mul_le_mul hm.2 hr' hr.le (by norm_num)
  calc m * r * |x i| ≤ (2 * (1 / 10 ^ 6)) * 2 := mul_le_mul this h.le (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 10 ^ 5 := by norm_num

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (v : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair v) = v := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

lemma complexStructure_apply_zero [Fact OrthogonalComplexStructureFacts] (v : RealFourSpace) : (complexStructure v) 0 = -(v 1) := by
  have h := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace (realFourSpaceToComplexPair v)
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
  rw [h]; simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

lemma complexStructure_apply_two [Fact OrthogonalComplexStructureFacts] (v : RealFourSpace) : (complexStructure v) 2 = -(v 3) := by
  have h := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexPairToRealFourSpace (realFourSpaceToComplexPair v)
  rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at h
  rw [h]; simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]

lemma sq_norm_eq_sum_sq_apply (v : RealFourSpace) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

end MonopoleEquations.PotentialComplexSecondDerivBounds

namespace MonopoleEquations.PotentialComplexSecondDerivBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

variable {ι : Type}

abbrev constBallTwo (ι : Type) : ι → Set RealFourSpace := fun _ => ball (0 : RealFourSpace) 2

lemma hasUniformDerivBounds_of_affine [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (g : ι → RealFourSpace → ℝ) (c : ι → ℝ) (L : ι → (RealFourSpace →L[ℝ] ℝ)) (M : ℝ)
    (hg : ∀ i x, g i x = c i + L i x) (hL : ∀ i, ‖L i‖ ≤ M)
    (hc : ∀ i, ∀ x ∈ ball (0 : RealFourSpace) 2, |g i x| ≤ M) : HasUniformDerivBounds k (constBallTwo ι) 1 g := by
  have hA := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have hfun : g = fun i x => c i + L i x := funext fun i => funext fun x => hg i x
  subst hfun
  exact (@hA ι RealFourSpace ℝ ℝ ℝ _ _ _ _ _ _ _ _ k (constBallTwo ι) 1 1).2.1 c L
    ⟨M, fun i => ⟨by simpa using hL i, fun x hx => by simpa [Real.norm_eq_abs] using hc i x hx⟩⟩
    (fun _ => zero_le_one)

lemma hasUniformDerivBounds_comp_affine [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] (k : ℕ) (F : ℝ → ℝ) (K : Set ℝ) (hK : IsCompact K)
    (hF : ∀ y ∈ K, IsSmoothNear F y) (g : ι → RealFourSpace → ℝ) (c : ι → ℝ) (L : ι → (RealFourSpace →L[ℝ] ℝ)) (M : ℝ)
    (hg : ∀ i x, g i x = c i + L i x) (hL : ∀ i, ‖L i‖ ≤ M)
    (hK' : ∀ i, ∀ x ∈ ball (0 : RealFourSpace) 2, g i x ∈ K) : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => F (g i x)) := by
  have hC := @Fact.out UniformDerivBoundsClosedUnderComp _
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hg' : HasUniformDerivBounds k (constBallTwo ι) 1 g := hasUniformDerivBounds_of_affine k g c L (max M R) hg
    (fun i => (hL i).trans (le_max_left _ _))
    (fun i x hx => by
      have := hR _ (hK' i x hx); rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _))
  exact ((@hC ι RealFourSpace ℝ ℝ _ _ _ _ _ _ k (constBallTwo ι) 1).2.1 K F g g hK hF hg' (fun i _ hx => hK' i _ hx)).1

lemma hasUniformDerivBounds_const_mul [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (a : ℝ) (g : ι → RealFourSpace → ℝ) (h : HasUniformDerivBounds k (constBallTwo ι) 1 g) :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => a * g i x) := by
  have hA := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have h1 := (@hA ι RealFourSpace ℝ ℝ ℝ _ _ _ _ _ _ _ _ k (constBallTwo ι) 1 1).2.2.2.2.2.2.2.2.2.2.1 g (fun _ => a) h
  have h2 := (@hA ι RealFourSpace ℝ ℝ ℝ _ _ _ _ _ _ _ _ k (constBallTwo ι) _ 1).2.2.1 _ k (constBallTwo ι) h1 le_rfl
    (fun _ => le_rfl) ⟨|a|, abs_nonneg _, fun _ _ => by simp⟩
  simpa [smul_eq_mul] using h2

lemma hasUniformDerivBounds_add [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (g g' : ι → RealFourSpace → ℝ) (h : HasUniformDerivBounds k (constBallTwo ι) 1 g) (h' : HasUniformDerivBounds k (constBallTwo ι) 1 g') :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => g i x + g' i x) := by
  have hA := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact ((@hA ι RealFourSpace ℝ ℝ ℝ _ _ _ _ _ _ _ _ k (constBallTwo ι) 1 1).2.2.2.2.2.2.2.1 g g' h h').1

lemma hasUniformDerivBounds_congr [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (g g' : ι → RealFourSpace → ℝ) (h : HasUniformDerivBounds k (constBallTwo ι) 1 g)
    (he : ∀ i, ∀ x ∈ ball (0 : RealFourSpace) 2, g' i x = g i x) : HasUniformDerivBounds k (constBallTwo ι) 1 g' := by
  have hA := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  refine (@hA ι RealFourSpace ℝ ℝ ℝ _ _ _ _ _ _ _ _ k (constBallTwo ι) 1 1).2.2.2.1 g g' h fun i x hx => ?_
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => he i y hy

lemma hasUniformDerivBounds_log_affine [Fact UniformDerivBoundsSpecialFunctions] [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (g : ι → RealFourSpace → ℝ) (c : ι → ℝ) (L : ι → (RealFourSpace →L[ℝ] ℝ))
    (M : ℝ) (hg : ∀ i x, g i x = c i + L i x) (hL : ∀ i, ‖L i‖ ≤ M)
    (hc : ∀ i, ∀ x ∈ ball (0 : RealFourSpace) 2, 1 / 2 ≤ g i x ∧ g i x ≤ M) :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => Real.log (g i x)) := by
  have hF := @Fact.out UniformDerivBoundsSpecialFunctions _
  have hg' : HasUniformDerivBounds k (constBallTwo ι) 1 g := hasUniformDerivBounds_of_affine k g c L M hg hL fun i x hx => by
    rw [abs_le]; constructor <;> linarith [(hc i x hx).1, (hc i x hx).2]
  exact ((@hF ι RealFourSpace _ _ k (constBallTwo ι) 1 (1 / 2) (by norm_num)).1 g hg' fun i x hx => (hc i x hx).1).1

lemma isSmoothNear_comp_affine (χ : ℝ → ℝ) (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ) (x : RealFourSpace) (hχ : IsSmoothNear χ (c + L x)) :
    IsSmoothNear (fun y => χ (c + L y)) x := by
  have hℓ : ContDiff ℝ ∞ (fun y : RealFourSpace => c + L y) := contDiff_const.add L.contDiff
  have h1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ χ (c + L y) :=
    (hℓ.continuous.continuousAt (x := x)).eventually hχ
  exact h1.mono fun y hy => hy.comp y (hℓ.contDiffAt)

lemma inner_complexSecondDeriv_comp_affine [Fact ComplexSecondDerivCalculus] (χ : ℝ → ℝ) (ℓ : RealFourSpace → ℝ) (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ) (hℓ : ∀ y, ℓ y = c + L y)
    (x : RealFourSpace) (hχ : IsSmoothNear χ (ℓ x)) : IsSmoothNear (fun y => χ (ℓ y)) x ∧ ∀ v,
      ⟪complexSecondDeriv (fun y => χ (ℓ y)) x v, v⟫ = deriv (deriv χ) (ℓ x) * ((L v) ^ 2 + (L (complexStructure v)) ^ 2) / 2 := by
  have hL : ComplexSecondDerivCalculus := Fact.out
  obtain rfl : ℓ = fun y => c + L y := funext hℓ
  have hsm : IsSmoothNear (fun y => χ (c + L y)) x := isSmoothNear_comp_affine χ c L x hχ
  refine ⟨hsm, fun v => ?_⟩
  have hℓs : IsSmoothNear (fun y : RealFourSpace => c + L y) x :=
    Filter.Eventually.of_forall fun y => (contDiff_const.add L.contDiff).contDiffAt
  have hcomp := hL.complexSecondDeriv_comp (χ := χ) hℓs hχ
  have h0 : complexSecondDeriv (fun y : RealFourSpace => c + L y) x = 0 := hL.complexSecondDeriv_const_add_linear c L x
  have hd : fderiv ℝ (fun y : RealFourSpace => c + L y) x = L := by
    rw [fderiv_const_add]; exact L.fderiv
  have e : complexSecondDeriv (fun y => χ (c + L y)) x = complexSecondDeriv (χ ∘ fun y => c + L y) x := rfl
  rw [e, hcomp, h0, hd, smul_zero, zero_add, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    hL.inner_complexSymmProduct_apply]
  ring

lemma inner_complexSecondDeriv_add [Fact ComplexSecondDerivCalculus] (U U' : RealFourSpace → ℝ) (x : RealFourSpace) (hU : IsSmoothNear U x) (hU' : IsSmoothNear U' x) (v : RealFourSpace) :
    ⟪complexSecondDeriv (fun y => U y + U' y) x v, v⟫ = ⟪complexSecondDeriv U x v, v⟫ + ⟪complexSecondDeriv U' x v, v⟫ := by
  have hL : ComplexSecondDerivCalculus := Fact.out
  rw [(hL.complexSecondDeriv_add_sub hU hU').1, ContinuousLinearMap.add_apply, inner_add_left]

lemma complexSecondDeriv_const [Fact ComplexSecondDerivCalculus] (K : ℝ) (x : RealFourSpace) : complexSecondDeriv (fun _ : RealFourSpace => K) x = 0 := by
  have hL : ComplexSecondDerivCalculus := Fact.out
  have := hL.complexSecondDeriv_const_add_linear K 0 x
  simpa using this

lemma isSmoothNear_add (U U' : RealFourSpace → ℝ) (x : RealFourSpace) (hU : IsSmoothNear U x) (hU' : IsSmoothNear U' x) : IsSmoothNear (fun y => U y + U' y) x :=
  (hU.and hU').mono fun _ h => h.1.add h.2

lemma isSmoothNear_const (K : ℝ) (x : RealFourSpace) : IsSmoothNear (fun _ : RealFourSpace => K) x :=
  Filter.Eventually.of_forall fun _ => contDiffAt_const

end MonopoleEquations.PotentialComplexSecondDerivBounds
