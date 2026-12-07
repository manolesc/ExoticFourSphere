import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivCoordChange
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv
open ContinuousLinearMap

theorem exists_coframeComplexSecondDeriv_eq_complexSecondDeriv {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hu : IsSmoothNear u x) : ∃ ut : RealFourSpace → ℝ, IsSmoothNear ut (Φ x) ∧ u =ᶠ[𝓝 x] ut ∘ Φ ∧ coframeComplexSecondDeriv θ u x = complexSecondDeriv ut (Φ x) ∧
      coframeDeriv θ u x = fderiv ℝ ut (Φ x) := by
  obtain ⟨ut, h1, h2⟩ := exists_smooth_comp_eq_of_isCoordinatePrimitive h hu
  exact ⟨ut, h1, h2, ((eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h h1 h2).1.self_of_nhds).1, ((eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h h1 h2).1.self_of_nhds).2⟩

theorem isSmoothNear_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F} {p : E}
    (hf : IsSmoothNear f (g p)) (hg : IsSmoothNear g p) : IsSmoothNear (f ∘ g) p := by
  filter_upwards [hg, (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hg).continuousAt.tendsto.eventually hf] with y a b
  exact b.comp y a

theorem coframeComplexSecondDeriv_isSymmetric_and_comm_complexStructure {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hu : IsSmoothNear u x) : (∀ v w, ⟪coframeComplexSecondDeriv θ u x v, w⟫ = ⟪v, coframeComplexSecondDeriv θ u x w⟫) ∧
      ∀ v, coframeComplexSecondDeriv θ u x (complexStructure v) = complexStructure (coframeComplexSecondDeriv θ u x v) := by
  obtain ⟨ut, h1, -, h3, -⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h hu
  rw [h3]; exact complexSecondDerivCalculus_holds.complexSecondDeriv_selfAdjoint_complexLinear h1

theorem coframeComplexSecondDeriv_add {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {Φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} {u u' : RealFourSpace → ℝ} (h : IsCoordinatePrimitive θ Φ x)
    (hu : IsSmoothNear u x) (hu' : IsSmoothNear u' x) :
    coframeComplexSecondDeriv θ (fun y => u y + u' y) x = coframeComplexSecondDeriv θ u x + coframeComplexSecondDeriv θ u' x := by
  obtain ⟨ut, h1, h2, h3, -⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h hu
  obtain ⟨ut', h1', h2', h3', -⟩ := exists_coframeComplexSecondDeriv_eq_complexSecondDeriv h hu'
  have hs : IsSmoothNear (fun z => ut z + ut' z) (Φ x) := SecondDerivComplexStructure.isSmoothNear_add h1 h1'
  have he : (fun y => u y + u' y) =ᶠ[𝓝 x] (fun z => ut z + ut' z) ∘ Φ := by
    filter_upwards [h2, h2'] with y a b
    simp only [Function.comp_apply] at a b ⊢
    rw [a, b]
  rw [((eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h hs he).1.self_of_nhds).1, h3, h3', (complexSecondDerivCalculus_holds.complexSecondDeriv_add_sub h1 h1').1]

theorem apply_prod_eq_smul_add_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F) (s t : ℝ) :
    L (s, t) = s • L (1, 0) + t • L (0, 1) := by
  have : ((s, t) : ℝ × ℝ) = s • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul]

section
variable {f1 f2 : RealFourSpace → ℝ} {P : ℝ × ℝ → ℝ}

theorem fderiv_comp_pair {z : RealFourSpace} (hf1 : ContDiffAt ℝ ∞ f1 z) (hf2 : ContDiffAt ℝ ∞ f2 z)
    (hP : ContDiffAt ℝ ∞ P (f1 z, f2 z)) :
    fderiv ℝ (fun y => P (f1 y, f2 y)) z =
      fderiv ℝ P (f1 z, f2 z) (1, 0) • fderiv ℝ f1 z + fderiv ℝ P (f1 z, f2 z) (0, 1) • fderiv ℝ f2 z := by
  have hg : HasFDerivAt (fun y => (f1 y, f2 y)) ((fderiv ℝ f1 z).prod (fderiv ℝ f2 z)) z :=
    (SecondDerivComplexStructure.differentiableAt hf1).hasFDerivAt.prodMk (SecondDerivComplexStructure.differentiableAt hf2).hasFDerivAt
  have := ((SecondDerivComplexStructure.differentiableAt hP).hasFDerivAt.comp z hg).fderiv
  rw [show (fun y => P (f1 y, f2 y)) = P ∘ (fun y => (f1 y, f2 y)) from rfl, this]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [comp_apply, prod_apply, add_apply, smul_apply, smul_eq_mul]
  rw [apply_prod_eq_smul_add_smul (fderiv ℝ P (f1 z, f2 z))]
  simp only [smul_eq_mul]; ring

theorem isSmoothNear_comp_pair {p : RealFourSpace} (h1 : IsSmoothNear f1 p) (h2 : IsSmoothNear f2 p) (hP : IsSmoothNear P (f1 p, f2 p)) :
    IsSmoothNear (fun y => P (f1 y, f2 y)) p := by
  have hc : ContinuousAt (fun y => (f1 y, f2 y)) p :=
    (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h1).continuousAt.prodMk (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h2).continuousAt
  filter_upwards [h1, h2, hc.tendsto.eventually hP] with y a b c
  exact c.comp y (a.prodMk b)

theorem fderiv_fderiv_comp_pair_apply {p : RealFourSpace} (h1 : IsSmoothNear f1 p) (h2 : IsSmoothNear f2 p) (hP : IsSmoothNear P (f1 p, f2 p)) (v w : RealFourSpace) :
    fderiv ℝ (fderiv ℝ (fun y => P (f1 y, f2 y))) p v w =
      fderiv ℝ P (f1 p, f2 p) (1, 0) * fderiv ℝ (fderiv ℝ f1) p v w +
      fderiv ℝ P (f1 p, f2 p) (0, 1) * fderiv ℝ (fderiv ℝ f2) p v w +
      fderiv ℝ (fderiv ℝ P) (f1 p, f2 p) (fderiv ℝ f1 p v, fderiv ℝ f2 p v) (1, 0) * fderiv ℝ f1 p w +
      fderiv ℝ (fderiv ℝ P) (f1 p, f2 p) (fderiv ℝ f1 p v, fderiv ℝ f2 p v) (0, 1) * fderiv ℝ f2 p w := by
  have hc : ContinuousAt (fun y => (f1 y, f2 y)) p :=
    (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h1).continuousAt.prodMk (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h2).continuousAt
  have hev : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ f1 y ∧ ContDiffAt ℝ ∞ f2 y ∧ ContDiffAt ℝ ∞ P (f1 y, f2 y) := by
    filter_upwards [h1, h2, hc.tendsto.eventually hP] with y a b c; exact ⟨a, b, c⟩
  have e : fderiv ℝ (fun y => P (f1 y, f2 y)) =ᶠ[𝓝 p] fun y =>
      fderiv ℝ P (f1 y, f2 y) (1, 0) • fderiv ℝ f1 y + fderiv ℝ P (f1 y, f2 y) (0, 1) • fderiv ℝ f2 y := by
    filter_upwards [hev] with y hy; exact fderiv_comp_pair hy.1 hy.2.1 hy.2.2
  have hg : HasFDerivAt (fun y => (f1 y, f2 y)) ((fderiv ℝ f1 p).prod (fderiv ℝ f2 p)) p :=
    (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h1)).hasFDerivAt.prodMk (SecondDerivComplexStructure.differentiableAt (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h2)).hasFDerivAt
  have hq : ∀ c : ℝ × ℝ, HasFDerivAt (fun y => fderiv ℝ P (f1 y, f2 y) c)
      (((fderiv ℝ (fderiv ℝ P) (f1 p, f2 p)).comp ((fderiv ℝ f1 p).prod (fderiv ℝ f2 p))).flip c) p := by
    intro c
    have := ((SecondDerivComplexStructure.hasFDerivAt_fderiv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear hP)).comp p hg).clm_apply (hasFDerivAt_const c p)
    rw [ContinuousLinearMap.comp_zero, zero_add] at this
    exact this
  have H : HasFDerivAt (fun y => fderiv ℝ P (f1 y, f2 y) (1, 0) • fderiv ℝ f1 y +
      fderiv ℝ P (f1 y, f2 y) (0, 1) • fderiv ℝ f2 y) _ p := ((hq (1, 0)).smul (SecondDerivComplexStructure.hasFDerivAt_fderiv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h1))).add
    ((hq (0, 1)).smul (SecondDerivComplexStructure.hasFDerivAt_fderiv (SecondDerivComplexStructure.contDiffAt_of_isSmoothNear h2)))
  rw [e.fderiv_eq, H.fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, flip_apply, comp_apply, prod_apply]
  ring
end
end CoframeComplexSecondDeriv
end MonopoleEquations
