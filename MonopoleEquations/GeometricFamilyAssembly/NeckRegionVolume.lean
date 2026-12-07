import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
import MonopoleEquations.GeometricFamilyAssembly.LogisticCurve
import MonopoleEquations.GeometricFamilyAssembly.VolumeBoundOfDetLowerBound
open scoped ContDiff Topology ENNReal Manifold
open Set MeasureTheory Filter
noncomputable section
namespace MonopoleEquations

def neckRegion (A m x : ℝ) : Set RealFourSpace := {u | x < A - u 0 ∧ A - u 0 < m - x ∧ u 1 ∈ Icc (-1 : ℝ) 0 ∧
  u 2 ∈ Icc (0 : ℝ) (1 / 10) ∧ u 3 ∈ Icc (1 : ℝ) (11 / 10)}

def ExistsOrientationReversingLoopOfNeck : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {I : Type} (F : LocalFrameSystem X I)
    (Ω : Set X) (s : ℝ) (ζ : X → ℝ) (K₀ K W' Wn : Set RealFourSpace) (ι ψ : RealFourSpace → X) (e en : Frame) (φ₁ φ₂ : RealFourSpace → RealFourSpace)
    (C A m x : ℝ), 1 ≤ C → 1 ≤ x → 4 * x ≤ m →
    F.IsAdaptedLocalIsometry Ω s W' ι e → K ⊆ W' → (∀ z ∈ W', ι z ∈ Ω) → InjOn ι K →
    (∀ z ∈ K, ζ (ι z) = 1 ∧ ‖e.coframe z‖ ≤ C ∧ 1 ≤ C * e.volumeDensity z) →
    F.IsAdaptedLocalIsometry Ω s Wn ψ en → neckRegion A m x ⊆ Wn → (∀ z ∈ Wn, ψ z ∈ Ω) → InjOn ψ (neckRegion A m x) →
    (∀ u ∈ neckRegion A m x, ζ (ψ u) = 1 ∧
      min (A - u 0) (m - (A - u 0)) * ‖en.coframe u (EuclideanSpace.single 0 1)‖ ≤ C ∧
      1 ≤ C * min (A - u 0) (m - (A - u 0)) ^ 2 * en.volumeDensity u) →
    (∀ u ∈ neckRegion A m x, A - u 0 ≤ 3 * x → φ₁ u ∈ K₀ ∧ IsSmoothNear φ₁ u ∧ ι ∘ φ₁ =ᶠ[𝓝 u] ψ ∧
      complexStructureSign (frameChangeDerivative en e φ₁ u) = 1 ∧ 1 ≤ C * |(fderiv ℝ φ₁ u).det|) →
    (∀ u ∈ neckRegion A m x, m - (A - u 0) ≤ 3 * x → φ₂ u ∈ K₀ ∧ IsSmoothNear φ₂ u ∧ ι ∘ φ₂ =ᶠ[𝓝 u] ψ ∧
      complexStructureSign (frameChangeDerivative en e φ₂ u) = -1 ∧ 1 ≤ C * |(fderiv ℝ φ₂ u).det|) →
  Nonempty (LocalOrientationReversingLoop F Ω s ζ K₀ K (200 * C) (1 / m))

namespace NeckRegionVolume
def diagonalCLM (d : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM fun i => d i • piLpProj ℝ i
theorem det_diagonalCLM (d : Fin 4 → ℝ) : (diagonalCLM d).det = ∏ i, d i := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp [LinearMap.toMatrix_apply, diagonalCLM, Matrix.diagonal_apply]
def neckCoordinateMap (A : ℝ) (a : ℝ → ℝ) (u : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![A - a (u 0), -u 1, u 2 / 10, 1 + u 3 / 10]
theorem contDiff_neckCoordinateMap (A : ℝ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (neckCoordinateMap A a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [neckCoordinateMap] <;> fun_prop
theorem hasFDerivAt_neckCoordinateMap (A : ℝ) {a : ℝ → ℝ} {a' : ℝ} {u : RealFourSpace} (ha : HasDerivAt a a' (u 0)) :
    HasFDerivAt (neckCoordinateMap A a) (diagonalCLM ![-a', -1, 1 / 10, 1 / 10]) u := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  have p : ∀ j : Fin 4, HasFDerivAt (fun v : RealFourSpace => v j) (piLpProj ℝ j) u := fun j => (piLpProj ℝ j).hasFDerivAt
  fin_cases i
  · refine ((ha.comp_hasFDerivAt u (p 0)).const_sub A).congr_fderiv ?_
    ext v; simp [diagonalCLM]
  · refine ((p 1).neg).congr_fderiv ?_
    ext v; simp [diagonalCLM]
  · refine ((p 2).mul_const (10 : ℝ)⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext v; simp [diagonalCLM]
    · simp [neckCoordinateMap, div_eq_mul_inv]
  · refine (((p 3).mul_const (10 : ℝ)⁻¹).const_add 1).congr_fderiv ?_ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
    · ext v; simp [diagonalCLM]
    · simp [neckCoordinateMap, div_eq_mul_inv]
theorem neckCoordinateMap_injective (A : ℝ) {a : ℝ → ℝ} (ha : StrictMono a) : Function.Injective (neckCoordinateMap A a) := by
  intro u v h
  have h0 := congrArg (fun w : RealFourSpace => w 0) h
  have h1 := congrArg (fun w : RealFourSpace => w 1) h
  have h2 := congrArg (fun w : RealFourSpace => w 2) h
  have h3 := congrArg (fun w : RealFourSpace => w 3) h
  simp [neckCoordinateMap] at h0 h1 h2 h3
  ext i
  fin_cases i
  · exact ha.injective h0
  · exact h1
  · simpa using h2
  · simpa using h3
theorem intervalUnitCubeBox_mono {a b a' b' : ℝ} (h : a' ≤ a) (h' : b ≤ b') : intervalUnitCubeBox a b ⊆ intervalUnitCubeBox a' b' :=
  fun _ hu => ⟨Ioo_subset_Ioo h h' hu.1, hu.2⟩
theorem measurableSet_neckRegion (A m x : ℝ) : MeasurableSet (neckRegion A m x) := by
  have ms : ∀ i, Measurable fun u : RealFourSpace => u i := fun i => by fun_prop
  exact (measurableSet_lt measurable_const ((ms 0).const_sub A)).inter
    ((measurableSet_lt ((ms 0).const_sub A) measurable_const).inter ((ms 1 measurableSet_Icc).inter
      ((ms 2 measurableSet_Icc).inter (ms 3 measurableSet_Icc))))
theorem map_comp_clampToBox_prod_eq_map_restrict {a b : ℝ} {φ : RealFourSpace → RealFourSpace} (hφ : AEMeasurable φ (volume.restrict (intervalUnitCubeBox a b))) :
    AEMeasurable (φ ∘ clampToBox) ((volume.restrict (Ioo a b)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) ∧
    Measure.map (φ ∘ clampToBox) ((volume.restrict (Ioo a b)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) =
      Measure.map φ (volume.restrict (intervalUnitCubeBox a b)) := by
  obtain ⟨cj, -, -, hm, -⟩ := intervalUnitCubeBox_properties a b
  rw [← hm] at hφ ⊢
  exact ⟨hφ.comp_measurable cj.measurable, (AEMeasurable.map_map_of_aemeasurable hφ cj.measurable.aemeasurable).symm⟩
theorem map_comp_clampToBox_prod_le_smul_volume {a b c : ℝ} {φ : RealFourSpace → RealFourSpace} (hc : 0 < c) (hi : InjOn φ (intervalUnitCubeBox a b)) (hs : ∀ u ∈ intervalUnitCubeBox a b, IsSmoothNear φ u)
    (hd : ∀ u ∈ intervalUnitCubeBox a b, 1 / c ≤ |(fderiv ℝ φ u).det|) :
    AEMeasurable (φ ∘ clampToBox) ((volume.restrict (Ioo a b)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) ∧
    Measure.map (φ ∘ clampToBox) ((volume.restrict (Ioo a b)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) ≤
      ENNReal.ofReal c • volume := by
  obtain ⟨-, h2, h3⟩ := map_le_of_det_bound φ (intervalUnitCubeBox a b) (fun _ => 1) (1 / c) (by positivity) (intervalUnitCubeBox_properties a b).2.1 hi hs
    (by simpa using hd)
  refine ⟨(map_comp_clampToBox_prod_eq_map_restrict h2).1, ?_⟩
  rw [(map_comp_clampToBox_prod_eq_map_restrict h2).2]
  refine h3.trans ?_
  rw [one_div_one_div, ENNReal.ofReal_one, withDensity_const, one_smul]
  exact Measure.le_iff'.mpr fun T => by
    simp only [Measure.smul_apply, smul_eq_mul]; gcongr; exact Measure.restrict_le_self
end NeckRegionVolume

open NeckRegionVolume in
theorem exists_neckLoop_map_le_volume : ExistsOrientationReversingLoopOfNeck := by
  intro X _ _ I F Ω s ζ K₀ K W' Wn ι ψ e en φ₁ φ₂ C A m x hC hx hm ad sub maps inj hcontrol adn subD mapsn injn neck e1 e2
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * Real.log ((m - x) / x) := ⟨_, rfl⟩
  have est := log_estimates m x hx0 hm
  simp only [← hH] at est
  obtain ⟨H2, sm, mono, zero, est⟩ := est
  set a := logisticCurve m H with ha
  have aH : a H = m - x := by have := (est 0).1; rwa [sub_zero, zero] at this
  have d0 : ∀ u : RealFourSpace, A - neckCoordinateMap A a u 0 = a (u 0) := fun u => by simp [neckCoordinateMap]
  have inD : ∀ u ∈ intervalUnitCubeBox 0 H, neckCoordinateMap A a u ∈ neckRegion A m x := by
    rintro u ⟨⟨h0, h1⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [d0, ← zero]; exact mono h0
    · rw [d0, ← aH]; exact mono h1
    · simp [neckCoordinateMap]; constructor <;> linarith
    · simp [neckCoordinateMap]; constructor <;> linarith
    · simp [neckCoordinateMap]; constructor <;> linarith
  have smP : ∀ u, IsSmoothNear (neckCoordinateMap A a) u := fun u => Eventually.of_forall fun y => (contDiff_neckCoordinateMap A sm).contDiffAt
  have fd : ∀ u : RealFourSpace, HasFDerivAt (neckCoordinateMap A a) (diagonalCLM ![-(a (u 0) * (m - a (u 0)) / m), -1, 1 / 10, 1 / 10]) u :=
    fun u => hasFDerivAt_neckCoordinateMap A (est (u 0)).2.2.2.1
  have pos' : ∀ h, 0 < a h * (m - a h) / m := fun h => by
    have := (est h).2.1; have := (est h).2.2.1
    apply div_pos (mul_pos ‹_› (by linarith)) hm0
  have det : ∀ u : RealFourSpace, |(fderiv ℝ (neckCoordinateMap A a) u).det| = a (u 0) * (m - a (u 0)) / m / 100 := fun u => by
    rw [(fd u).fderiv, det_diagonalCLM, Fin.prod_univ_four]
    have := pos' (u 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [abs_of_pos (by nlinarith)]; ring
  have low : ∀ h, 0 ≤ h → h ≤ H → 1 / 2 ≤ a h * (m - a h) / m := fun h h0 h1 => by
    have := (est h).2.2.2.2.1; have := (est h).2.2.2.2.2.2.1 h0 h1; linarith
  have endwt : ∀ {p q : ℝ} {φ : RealFourSpace → RealFourSpace}, 0 ≤ p → q ≤ H →
      (∀ u ∈ intervalUnitCubeBox p q, IsSmoothNear φ (neckCoordinateMap A a u) ∧ ι ∘ φ =ᶠ[𝓝 (neckCoordinateMap A a u)] ψ ∧ 1 ≤ C * |(fderiv ℝ φ (neckCoordinateMap A a u)).det|) →
      AEMeasurable ((φ ∘ neckCoordinateMap A a) ∘ clampToBox)
        ((volume.restrict (Ioo p q)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) ∧
      Measure.map ((φ ∘ neckCoordinateMap A a) ∘ clampToBox) ((volume.restrict (Ioo p q)).prod (volume.restrict (Icc (0 : Fin 3 → ℝ) 1))) ≤
        ENNReal.ofReal (200 * C) • volume := by
    intro p q φ hp hq h
    refine map_comp_clampToBox_prod_le_smul_volume (by positivity) (fun u hu v hv huv => ?_) (fun u hu => ?_) (fun u hu => ?_)
    · refine neckCoordinateMap_injective A mono (injn (inD u (intervalUnitCubeBox_mono hp hq hu)) (inD v (intervalUnitCubeBox_mono hp hq hv)) ?_)
      rw [← (h u hu).2.1.self_of_nhds, ← (h v hv).2.1.self_of_nhds]
      exact congrArg ι huv
    · exact ((fd u).continuousAt.eventually (h u hu).1).mono fun y hy => hy.comp y (contDiff_neckCoordinateMap A sm).contDiffAt
    · have dφ : DifferentiableAt ℝ φ (neckCoordinateMap A a u) := ((h u hu).1.self_of_nhds).differentiableAt (by simp)
      have dc : (fderiv ℝ φ (neckCoordinateMap A a u) ∘L fderiv ℝ (neckCoordinateMap A a) u).det =
          (fderiv ℝ φ (neckCoordinateMap A a u)).det * (fderiv ℝ (neckCoordinateMap A a) u).det := LinearMap.det_comp _ _
      rw [fderiv_comp u dφ (fd u).differentiableAt, dc, abs_mul]
      have k1 := (h u hu).2.2
      have k2 := det u
      have k3 := low (u 0) (hp.trans hu.1.1.le) (hu.1.2.le.trans hq)
      rw [k2, div_le_iff₀ (by positivity)]
      generalize |(fderiv ℝ φ (neckCoordinateMap A a u)).det| = D at k1
      generalize a (u 0) * (m - a (u 0)) / m = d at k3
      nlinarith [mul_le_mul k1 (by linarith : (1 : ℝ) ≤ 2 * d) zero_le_one (by linarith)]
  obtain ⟨cj, mb, jin, -, prob⟩ := intervalUnitCubeBox_properties 0 H
  have jin1 := (intervalUnitCubeBox_properties 0 1).2.2.1
  have jin2 := (intervalUnitCubeBox_properties (H - 1) H).2.2.1
  have s1 : intervalUnitCubeBox 0 1 ⊆ intervalUnitCubeBox 0 H := intervalUnitCubeBox_mono le_rfl (by linarith)
  have s2 : intervalUnitCubeBox (H - 1) H ⊆ intervalUnitCubeBox 0 H := intervalUnitCubeBox_mono (by linarith) le_rfl
  have E1 := fun u (hu : u ∈ intervalUnitCubeBox 0 1) => e1 _ (inD u (s1 hu))
    (by rw [d0]; exact (est _).2.2.2.2.2.2.2 hu.1.1.le hu.1.2.le)
  have E2 := fun u (hu : u ∈ intervalUnitCubeBox (H - 1) H) => e2 _ (inD u (s2 hu))
    (by rw [d0, ← (est _).1]; exact (est _).2.2.2.2.2.2.2 (by linarith [hu.1.2]) (by linarith [hu.1.1]))
  have W1 := endwt (φ := φ₁) le_rfl (by linarith : (1 : ℝ) ≤ H) fun u hu =>
    ⟨(E1 u hu).2.1, (E1 u hu).2.2.1, (E1 u hu).2.2.2.2⟩
  have W2 := endwt (φ := φ₂) (by linarith : (0 : ℝ) ≤ H - 1) le_rfl fun u hu =>
    ⟨(E2 u hu).2.1, (E2 u hu).2.2.1, (E2 u hu).2.2.2.2⟩
  obtain ⟨-, mP, wP⟩ := map_le_of_det_bound (neckCoordinateMap A a) (intervalUnitCubeBox 0 H) en.volumeDensity (1 / (200 * C * m)) (by positivity) mb
    (neckCoordinateMap_injective A mono).injOn (fun u _ => smP u) (fun u hu => by
      have k := (neck _ (inD u hu)).2.2
      rw [d0] at k
      rw [det]
      have k1 := (est (u 0)).2.2.2.2.1
      have k2 := (est (u 0)).2.2.2.2.2.2.1 hu.1.1.le hu.1.2.le
      have k3 : min (a (u 0)) (m - a (u 0)) ≤ m := (min_le_left _ _).trans (est (u 0)).2.2.1.le
      have hdens : 0 ≤ en.volumeDensity (neckCoordinateMap A a u) := by unfold Frame.volumeDensity; positivity
      generalize min (a (u 0)) (m - a (u 0)) = n at k k1 k2 k3
      generalize a (u 0) * (m - a (u 0)) / m = d at k1
      generalize en.volumeDensity (neckCoordinateMap A a u) = v at k hdens
      rw [div_le_iff₀ (by positivity)]
      have n0 : 0 < n := by linarith
      have t1 : n * n ≤ 2 * d * m := by nlinarith
      have t2 : C * v * (n * n) ≤ C * v * (2 * d * m) := by gcongr
      nlinarith)
  have dl : ∀ h (y : Fin 3 → ℝ), HasDerivAt (fun h => neckCoordinateMap A a (clampToBox (h, y)))
      (-(a h * (m - a h) / m) • EuclideanSpace.single 0 1) h := by
    intro h y
    have e : (fun h => neckCoordinateMap A a (clampToBox (h, y))) = fun h => neckCoordinateMap A (fun _ => 0) (clampToBox (0, y)) +
        (-a h) • (EuclideanSpace.single 0 1 : RealFourSpace) := by
      funext h; ext i; fin_cases i <;> simp [neckCoordinateMap, clampToBox, sub_eq_add_neg]
    rw [e]
    exact ((est h).2.2.2.1.neg.smul_const _).const_add _
  refine ⟨⟨W', ι, e, ad, sub, maps, fun z hz => ⟨(hcontrol z hz).1, by linarith [(hcontrol z hz).2.1], ?_⟩, inj, Wn,
    neckRegion A m x, ψ, en, adn, mapsn, measurableSet_neckRegion A m x, subD, injn, Fin 3 → ℝ, inferInstance,
    volume.restrict (Icc 0 1), prob, H, H2, neckCoordinateMap A a ∘ clampToBox, fun y => ?_, fun h hh y => ?_, (map_comp_clampToBox_prod_eq_map_restrict mP).1, ?_,
    (φ₁ ∘ neckCoordinateMap A a) ∘ clampToBox, (φ₂ ∘ neckCoordinateMap A a) ∘ clampToBox, W1.1, W2.1, W1.2, W2.2, 1, Or.inl rfl, fun h hh y => ?_,
    fun h hh y => ?_⟩⟩
  · have hdens : 0 ≤ e.volumeDensity z := by unfold Frame.volumeDensity; positivity
    nlinarith [(hcontrol z hz).2.2]
  · have : ContDiff ℝ 1 fun h : ℝ => clampToBox (h, y) := by
      rw [contDiff_euclidean]; intro i; fin_cases i <;> simp [clampToBox] <;> fun_prop
    exact (((contDiff_neckCoordinateMap A sm).of_le (by simp)).comp this).contDiffOn
  · have hD := inD _ (jin h hh y)
    refine ⟨hD, (neck _ hD).1, ?_⟩
    have k := (neck _ hD).2.1
    have j0 : clampToBox (h, y) 0 = h := by simp [clampToBox]
    rw [d0, j0] at k
    simp only [Function.comp]
    rw [(dl h y).deriv, map_smul, norm_smul, norm_neg, Real.norm_of_nonneg (pos' h).le]
    have k1 := (est h).2.2.2.2.2.1
    nlinarith [norm_nonneg (en.coframe (neckCoordinateMap A a (clampToBox (h, y))) (EuclideanSpace.single 0 1))]
  · rw [(map_comp_clampToBox_prod_eq_map_restrict mP).2]
    refine wP.trans ?_
    have e : 1 / (1 / (200 * C * m)) = 200 * C / (1 / m) := by field_simp
    rw [e]
    refine Measure.le_iff.mpr fun T hT => ?_
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hT]
    gcongr
    exact image_subset_iff.mpr inD
  · have k := E1 _ (jin1 h hh y)
    exact ⟨k.1, φ₁, rfl, k.2.1, k.2.2.1, k.2.2.2.1⟩
  · have k := E2 _ (jin2 h hh y)
    exact ⟨k.1, φ₂, rfl, k.2.1, k.2.2.1, k.2.2.2.1⟩
end MonopoleEquations
