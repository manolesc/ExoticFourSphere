import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.CoverMapHolomorphicFibreData
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext m; fin_cases m <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem firstComplexCoord_apply (v : RealFourSpace) : firstComplexCoord v = (realFourSpaceToComplexPair v).1 := by
  apply Complex.ext <;> simp [firstComplexCoord, realFourSpaceToComplexPair]

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair]

theorem ofComplexCoords_apply (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : ofComplexCoords l m v = complexPairToRealFourSpace (l v, m v) := by
  ext i; fin_cases i <;> simp [ofComplexCoords, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) (v : RealFourSpace) : realFourSpaceToComplexPair (ofComplexCoords l m v) = (l v, m v) := by
  rw [ofComplexCoords_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

def complexPairToRealFourSpaceCLM : (ℂ × ℂ) →L[ℝ] RealFourSpace :=
  piLpCLM ![Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ,
    Complex.reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ, Complex.imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ]

theorem complexPairToRealFourSpaceCLM_apply (z : ℂ × ℂ) : complexPairToRealFourSpaceCLM z = complexPairToRealFourSpace z := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpaceCLM, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_add (z w : ℂ × ℂ) : complexPairToRealFourSpace (z + w) = complexPairToRealFourSpace z + complexPairToRealFourSpace w := by
  rw [← complexPairToRealFourSpaceCLM_apply, ← complexPairToRealFourSpaceCLM_apply, ← complexPairToRealFourSpaceCLM_apply, map_add]

theorem realFourSpaceToComplexPair_add (u v : RealFourSpace) : realFourSpaceToComplexPair (u + v) = realFourSpaceToComplexPair u + realFourSpaceToComplexPair v := by
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair u, ← complexPairToRealFourSpace_realFourSpaceToComplexPair v, ← complexPairToRealFourSpace_add, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_injective {u v : RealFourSpace} (h : realFourSpaceToComplexPair u = realFourSpaceToComplexPair v) : u = v := by
  rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair u, h, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem continuous_realFourSpaceToComplexPair_snd : Continuous fun y : RealFourSpace => (realFourSpaceToComplexPair y).2 := by
  have e : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = secondComplexCoord := funext fun y => (secondComplexCoord_apply y).symm
  rw [e]; exact secondComplexCoord.continuous

theorem eventually_comp_realFourSpaceToComplexPair_snd {P : ℂ → Prop} {x : RealFourSpace} (h : ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, P w) :
    ∀ᶠ y in 𝓝 x, P (realFourSpaceToComplexPair y).2 :=
  continuous_realFourSpaceToComplexPair_snd.continuousAt.eventually h

theorem isSmoothNear_comp_realFourSpaceToComplexPair_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A} {x : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair x).2) : IsSmoothNear (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) x := by
  have e : (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = g ∘ secondComplexCoord := funext fun y => by simp [secondComplexCoord_apply]
  rw [e]
  filter_upwards [eventually_comp_realFourSpaceToComplexPair_snd h] with y hy
  rw [← secondComplexCoord_apply] at hy
  exact hy.comp y secondComplexCoord.contDiff.contDiffAt

theorem hasFDerivAt_comp_realFourSpaceToComplexPair_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A} {y : RealFourSpace}
    (h : DifferentiableAt ℝ g (realFourSpaceToComplexPair y).2) :
    HasFDerivAt (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) (fderiv ℝ g (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord) y := by
  have e : (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = g ∘ secondComplexCoord := funext fun y => by simp [secondComplexCoord_apply]
  rw [e]; rw [← secondComplexCoord_apply] at h ⊢
  exact h.hasFDerivAt.comp y secondComplexCoord.hasFDerivAt

theorem isInvertible_of_det_ne_zero {H : RealFourSpace →L[ℝ] RealFourSpace} (h : H.det ≠ 0) : H.IsInvertible :=
  ⟨H.toContinuousLinearEquivOfDetNeZero h, H.coe_toContinuousLinearEquivOfDetNeZero h⟩

theorem exists_eventuallyEq_add_const_of_fderiv_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (hf : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y)
    (hg : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y) (h : ∀ᶠ y in 𝓝 z, fderiv ℝ f y = fderiv ℝ g y) :
    ∃ a : ℂ, ∀ᶠ y in 𝓝 z, f y = g y + a := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (hg.and h))
  obtain ⟨a, ha⟩ := (Metric.isOpen_ball (x := z) (ε := ε)).exists_eq_add_of_fderiv_eq
    (convex_ball z ε).isPreconnected (fun y hy => (hb y hy).1.differentiableWithinAt)
    (fun y hy => (hb y hy).2.1.differentiableWithinAt) (fun y hy => (hb y hy).2.2)
  exact ⟨a, Filter.mem_of_superset (Metric.ball_mem_nhds z hε) fun y hy => ha hy⟩

def coverMap (φ : ℂ → ℂ) (a : ℝ) (y : RealFourSpace) : RealFourSpace := BubblingData.baseMapLift φ y + complexPairToRealFourSpace (a * Complex.I, 0)

theorem realFourSpaceToComplexPair_coverMap (φ : ℂ → ℂ) (a : ℝ) (y : RealFourSpace) : realFourSpaceToComplexPair (coverMap φ a y) = ((realFourSpaceToComplexPair y).1 + a * Complex.I, φ (realFourSpaceToComplexPair y).2) := by
  simp [coverMap, BubblingData.baseMapLift, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem coverMap_apply (φ : ℂ → ℂ) (a : ℝ) (y : RealFourSpace) : coverMap φ a y = complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + a * Complex.I, φ (realFourSpaceToComplexPair y).2) := by
  rw [← realFourSpaceToComplexPair_coverMap, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem height_coverMap (φ : ℂ → ℂ) (a : ℝ) (y : RealFourSpace) : BubblingData.height (coverMap φ a y) = BubblingData.height y := by
  have h1 := congrArg (fun w : ℂ × ℂ => w.1.re) (realFourSpaceToComplexPair_coverMap φ a y)
  simp only [realFourSpaceToComplexPair] at h1
  simp [BubblingData.height, h1]

theorem realFourSpaceToComplexPair_coverMap_snd (φ : ℂ → ℂ) (a : ℝ) (y : RealFourSpace) : (realFourSpaceToComplexPair (coverMap φ a y)).2 = φ (realFourSpaceToComplexPair y).2 := by
  rw [realFourSpaceToComplexPair_coverMap]

theorem realFourSpaceToComplexPair_baseMapLift_snd (φ : ℂ → ℂ) (y : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift φ y)).2 = φ (realFourSpaceToComplexPair y).2 := by
  simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem height_baseMapLift (φ : ℂ → ℂ) (y : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift φ y) = BubblingData.height y := by
  have := height_coverMap φ 0 y
  simp only [coverMap, Complex.ofReal_zero, zero_mul] at this
  have e : complexPairToRealFourSpace ((0 : ℂ), (0 : ℂ)) = 0 := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace]
  rw [e, add_zero] at this
  exact this

def fderivCoverMap (b : ℂ →L[ℝ] ℂ) : RealFourSpace →L[ℝ] RealFourSpace := ofComplexCoords firstComplexCoord (b ∘L secondComplexCoord)

theorem hasFDerivAt_coverMap {φ : ℂ → ℂ} (a : ℝ) {y : RealFourSpace} (h : DifferentiableAt ℝ φ (realFourSpaceToComplexPair y).2) :
    HasFDerivAt (coverMap φ a) (fderivCoverMap (fderiv ℝ φ (realFourSpaceToComplexPair y).2)) y := by
  have e : coverMap φ a = fun y => complexPairToRealFourSpaceCLM (firstComplexCoord y + a * Complex.I, φ (realFourSpaceToComplexPair y).2) := by
    funext y; rw [coverMap_apply, complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply]
  have e2 : fderivCoverMap (fderiv ℝ φ (realFourSpaceToComplexPair y).2) = complexPairToRealFourSpaceCLM ∘L (firstComplexCoord.prod (fderiv ℝ φ (realFourSpaceToComplexPair y).2 ∘L secondComplexCoord)) := by
    ext1 v; simp [fderivCoverMap, ofComplexCoords_apply, complexPairToRealFourSpaceCLM_apply]
  rw [e, e2]
  exact complexPairToRealFourSpaceCLM.hasFDerivAt.comp y ((firstComplexCoord.hasFDerivAt.add_const _).prodMk (hasFDerivAt_comp_realFourSpaceToComplexPair_snd h))

theorem isSmoothNear_coverMap {φ : ℂ → ℂ} (a : ℝ) {x : RealFourSpace} (h : IsSmoothNear φ (realFourSpaceToComplexPair x).2) : IsSmoothNear (coverMap φ a) x := by
  have e : coverMap φ a = fun y => complexPairToRealFourSpaceCLM (firstComplexCoord y + a * Complex.I, φ (realFourSpaceToComplexPair y).2) := by
    funext y; rw [coverMap_apply, complexPairToRealFourSpaceCLM_apply, firstComplexCoord_apply]
  rw [e]
  filter_upwards [isSmoothNear_comp_realFourSpaceToComplexPair_snd h] with y hy
  exact complexPairToRealFourSpaceCLM.contDiff.contDiffAt.comp y ((firstComplexCoord.contDiff.contDiffAt.add contDiffAt_const).prodMk hy)

theorem fderivCoverMap_isInvertible {b : ℂ →L[ℝ] ℂ} (hb : b.IsInvertible) : (fderivCoverMap b).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := fderivCoverMap b.inverse) ?_ ?_ <;>
  · ext1 v
    apply realFourSpaceToComplexPair_injective
    simp only [fderivCoverMap, ContinuousLinearMap.comp_apply, realFourSpaceToComplexPair_ofComplexCoords, firstComplexCoord_apply, secondComplexCoord_apply,
      ContinuousLinearMap.id_apply]
    obtain ⟨e, rfl⟩ := hb
    simp

end CoverMap
end MonopoleEquations.BubbleGluing
