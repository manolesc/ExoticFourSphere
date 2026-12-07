import MonopoleEquations.QuasiCharts.RadialCutoffBounds
open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace BoundedDerivCutoff

theorem modelCoordDeriv_apply_even_coords (hz : IsRadialChange) (hm : IsModelMetric) (k : ℤ) (x : RealFourSpace) (hx : 1 ≤ ‖evenCoordsToComplex x‖) (v : RealFourSpace) :
    modelCoordDeriv k x v 0 = v 0 ∧ modelCoordDeriv k x v 2 = v 2 := by
  obtain ⟨L, hL, -, -⟩ := hm.exists_clm_eq_projection
  have hpz : evenCoordsToComplex = ⇑L := funext fun y => (hL y).symm
  have hc : Continuous evenCoordsToComplex := hpz ▸ L.continuous
  have hev : ∀ᶠ y in 𝓝 x, modelCoordinate (evenCoordsToComplex y) = evenCoordsToComplex y := by
    filter_upwards [(hc.norm.tendsto x).eventually
      (lt_mem_nhds (show (1 / 4 : ℝ) < ‖evenCoordsToComplex x‖ by linarith))] with y hy
    exact hz.eq_self_of_le_norm _ hy.le
  have h0 : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) x = piLpProj ℝ (0 : Fin 4) := by
    have : (fun y => (modelCoordinate (evenCoordsToComplex y)).re) =ᶠ[𝓝 x] ⇑(piLpProj ℝ (0 : Fin 4)) := by
      filter_upwards [hev] with y hy
      rw [hy]; rfl
    rw [this.fderiv_eq]; exact (piLpProj ℝ (0 : Fin 4)).fderiv
  have h2 : fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) x = piLpProj ℝ (2 : Fin 4) := by
    have : (fun y => (modelCoordinate (evenCoordsToComplex y)).im) =ᶠ[𝓝 x] ⇑(piLpProj ℝ (2 : Fin 4)) := by
      filter_upwards [hev] with y hy
      rw [hy]; rfl
    rw [this.fderiv_eq]; exact (piLpProj ℝ (2 : Fin 4)).fderiv
  constructor
  · show fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).re) x v = v 0
    rw [h0]; rfl
  · show fderiv ℝ (fun y => (modelCoordinate (evenCoordsToComplex y)).im) x v = v 2
    rw [h2]; rfl

theorem adaptedFrame_basisVector_even_coords (hz : IsRadialChange) (hm : IsModelMetric) (hf : AdaptedChartFrameProperties) (k : ℤ) (l ε : ℝ) (x : RealFourSpace)
    (hx : 1 ≤ ‖evenCoordsToComplex x‖) (i : Fin 4) :
    (adaptedFrame k l ε).basisVector i x 0 = (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 0 ∧
    (adaptedFrame k l ε).basisVector i x 2 = (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 2 := by
  have hUA : x ∈ adaptedDomain := by
    show evenCoordsToComplex x ≠ 0
    intro h; rw [h, norm_zero] at hx; linarith
  have hinv := ((hf k).1 x hUA).1
  obtain ⟨-, -, -, hlift⟩ := hm.exists_clm_eq_projection
  have hsg : logConformalFactor (evenCoordsToComplex (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x)))) = 0 := by
    rw [hlift, hz.eq_self_of_le_norm _ (by linarith)]; exact (hm.eq_of_one_le_norm _ hx).1
  set w := scaledModelFrame l ε (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x))) (EuclideanSpace.single i 1) with hw
  have hvec : (adaptedFrame k l ε).basisVector i x = (modelCoordDeriv k x).inverse w := rfl
  have hd := modelCoordDeriv_apply_even_coords hz hm k x hx ((modelCoordDeriv k x).inverse w)
  rw [hinv.self_apply_inverse w] at hd
  have hw0 : w 0 = Real.exp (-logConformalFactor (evenCoordsToComplex (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x))))) * (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 0 := rfl
  have hw2 : w 2 = Real.exp (-logConformalFactor (evenCoordsToComplex (complexToEvenCoords (modelCoordinate (evenCoordsToComplex x))))) * (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 2 := rfl
  rw [hsg, neg_zero, Real.exp_zero, one_mul] at hw0 hw2
  rw [hvec, ← hd.1, ← hd.2, hw0, hw2]
  exact ⟨rfl, rfl⟩

theorem norm_continuousLinearMap_complex_eq_sqrt (D : ℂ →L[ℝ] ℝ) : ‖D‖ = √(D ⟨1, 0⟩ ^ 2 + D ⟨0, 1⟩ ^ 2) := by
  set w := (InnerProductSpace.toDual ℝ ℂ).symm D with hwdef
  have hw : ‖D‖ = ‖w‖ := by simp [w]
  have h1 : D ⟨1, 0⟩ = w.re := by
    rw [← InnerProductSpace.toDual_symm_apply, Complex.inner]; simp [w]
  have h2 : D ⟨0, 1⟩ = w.im := by
    rw [← InnerProductSpace.toDual_symm_apply, Complex.inner]; simp [w]
  rw [hw, h1, h2, Complex.norm_eq_sqrt_sq_add_sq]

theorem norm_covariantDeriv_comp_evenCoordsToComplex (hz : IsRadialChange) (hm : IsModelMetric) (hf : AdaptedChartFrameProperties) (k : ℤ) (l ε : ℝ) (g : ℂ → ℝ) (x : RealFourSpace)
    (hx : 1 ≤ ‖evenCoordsToComplex x‖) (hg : DifferentiableAt ℝ g (evenCoordsToComplex x)) :
    ‖covariantDeriv (adaptedFrame k l ε) (0 : Connection ℝ) (fun y => g (evenCoordsToComplex y)) x‖ = ‖fderiv ℝ g (evenCoordsToComplex x)‖ := by
  obtain ⟨L, hL, -, -⟩ := hm.exists_clm_eq_projection
  have hpz : evenCoordsToComplex = ⇑L := funext fun y => (hL y).symm
  have hfd : fderiv ℝ (fun y => g (evenCoordsToComplex y)) x = (fderiv ℝ g (evenCoordsToComplex x)).comp L := by
    have : (fun y => g (evenCoordsToComplex y)) = g ∘ ⇑L := by rw [hpz]; rfl
    rw [this, fderiv_comp x (by rw [← hpz]; exact hg) L.differentiableAt, L.fderiv, hpz]
  have hc : ∀ i, covariantDeriv (adaptedFrame k l ε) (0 : Connection ℝ) (fun y => g (evenCoordsToComplex y)) x i =
      fderiv ℝ g (evenCoordsToComplex x) ⟨(EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 0,
        (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) 2⟩ := by
    intro i
    have hv := adaptedFrame_basisVector_even_coords hz hm hf k l ε x hx i
    show fderiv ℝ (fun y => g (evenCoordsToComplex y)) x ((adaptedFrame k l ε).basisVector i x) + (0 : Connection ℝ) x i (g (evenCoordsToComplex x)) = _
    rw [hfd, ContinuousLinearMap.comp_apply, hL]
    have h0 : (0 : Connection ℝ) x i (g (evenCoordsToComplex x)) = 0 := rfl
    rw [h0, add_zero]
    congr 1
    apply Complex.ext
    · exact hv.1
    · exact hv.2
  have hz0 : fderiv ℝ g (evenCoordsToComplex x) ⟨0, 0⟩ = 0 := by
    rw [show (⟨0, 0⟩ : ℂ) = 0 from Complex.ext (by simp) (by simp), map_zero]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, hc, hc, hc, hc, norm_continuousLinearMap_complex_eq_sqrt]
  congr 1
  simp [hz0]

theorem hasBoundedChartWithMultiplicity_mono_isQuasiChart {κ Y : Type} (p : RealFourSpace → Y) (U U' : Set RealFourSpace) (e : Frame) (f : RealFourSpace → ℝ)
    (Λ : κ → RealFourSpace → ℝ) (nj : Prop) (u : RealFourSpace) (C ε m : ℝ) (hU : U ⊆ U')
    (h : HasBoundedChartWithMultiplicity p U e f Λ nj u C ε m) : HasBoundedChartWithMultiplicity p U' e f Λ nj u C ε m ∧ IsQuasiChart U' e f Λ nj u C ε m := by
  obtain ⟨φ, e', h0, hs, hmt, he, hL, hF, hf, hK, ⟨n, hn, hnm⟩, hΛ⟩ := h
  refine ⟨⟨φ, e', h0, hs, hmt.mono_right hU, he, hL, hF, hf, hK, ⟨n, hn, hnm⟩, hΛ⟩,
    ⟨φ, e', h0, hs, hmt.mono_right hU, he, hL, hF, hf, hK, ⟨n, fun y => ?_, hnm⟩, fun a => ?_⟩⟩
  · refine le_trans (Set.encard_le_encard ?_) (hn (p y))
    intro x hx
    refine ⟨hx.1, ?_⟩
    have : φ x = y := hx.2
    show p (φ x) = p y
    rw [this]
  · obtain ⟨a1, a2, a3⟩ := hΛ a
    exact ⟨a1, a2, fun x hx => (a3 x hx).trans (by norm_num)⟩

end BoundedDerivCutoff
end TubeModelGeometry
end MonopoleEquations
