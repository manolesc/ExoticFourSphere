import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HalfTubeInvolutionExtension
open TubeModelGeometry

@[simp] theorem negPlaneInvolution_apply_zero (x : RealFourSpace) : negPlaneInvolution x 0 = -x 0 := by simp [negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_one (x : RealFourSpace) : negPlaneInvolution x 1 = x 1 := by simp [negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_two (x : RealFourSpace) : negPlaneInvolution x 2 = -x 2 := by simp [negPlaneInvolution]
@[simp] theorem negPlaneInvolution_apply_three (x : RealFourSpace) : negPlaneInvolution x 3 = x 3 := by simp [negPlaneInvolution]

theorem evenCoordsToComplex_negPlaneInvolution (x : RealFourSpace) : evenCoordsToComplex (negPlaneInvolution x) = -evenCoordsToComplex x := by
  apply Complex.ext <;> simp [evenCoordsToComplex]

theorem branchedCoverMap_negPlaneInvolution (x : RealFourSpace) : branchedCoverMap (negPlaneInvolution x) = branchedCoverMap x := by
  simp [branchedCoverMap, adaptedChartMap, evenCoordsToComplex_negPlaneInvolution, neg_div]

theorem invTubeRadius_pos : (0 : ℝ) < invTubeRadius := by norm_num [invTubeRadius]

theorem continuous_evenCoordsToComplex : Continuous evenCoordsToComplex := by
  have h : evenCoordsToComplex = fun x : RealFourSpace => ((x 0 : ℝ) : ℂ) + ((x 2 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [evenCoordsToComplex]
  rw [h]
  have h0 : Continuous fun x : RealFourSpace => x 0 := (piLpProj ℝ (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous
  have h2 : Continuous fun x : RealFourSpace => x 2 := (piLpProj ℝ (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous
  fun_prop

theorem continuous_apply_two : Continuous fun x : RealFourSpace => x 2 := (piLpProj ℝ (2 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous

theorem isOpen_puncturedTubeDomain (R : ℝ) : IsOpen (puncturedTubeDomain R) :=
  (isOpen_ne_fun continuous_evenCoordsToComplex continuous_const).inter (isOpen_lt (continuous_norm.comp continuous_evenCoordsToComplex) continuous_const)

theorem isOpen_halfPuncturedTubeDomain (R : ℝ) : IsOpen (halfPuncturedTubeDomain R) :=
  (isOpen_ne_fun continuous_evenCoordsToComplex continuous_const).inter
    ((isOpen_lt (continuous_norm.comp continuous_evenCoordsToComplex) continuous_const).inter (isOpen_lt continuous_const continuous_apply_two))

def belowHalfRadiusDomain (R : ℝ) : Set RealFourSpace := {x | evenCoordsToComplex x ≠ 0 ∧ ‖evenCoordsToComplex x‖ < R ∧ x 2 < invTubeRadius / 2}

theorem isOpen_belowHalfRadiusDomain (R : ℝ) : IsOpen (belowHalfRadiusDomain R) :=
  (isOpen_ne_fun continuous_evenCoordsToComplex continuous_const).inter
    ((isOpen_lt (continuous_norm.comp continuous_evenCoordsToComplex) continuous_const).inter (isOpen_lt continuous_apply_two continuous_const))

def nonnegHeightRep (x : RealFourSpace) : RealFourSpace := if 0 ≤ x 2 then x else negPlaneInvolution x

theorem extendByInvolution_apply {X : Type} (πH : RealFourSpace → X) (x : RealFourSpace) : extendByInvolution πH x = πH (nonnegHeightRep x) := by
  unfold extendByInvolution nonnegHeightRep; split_ifs <;> rfl

theorem evenCoordsToComplex_nonnegHeightRep_ne_zero_iff (x : RealFourSpace) : evenCoordsToComplex (nonnegHeightRep x) ≠ 0 ↔ evenCoordsToComplex x ≠ 0 ∧ True := by
  unfold nonnegHeightRep; split_ifs <;> simp [evenCoordsToComplex_negPlaneInvolution]

theorem norm_evenCoordsToComplex_nonnegHeightRep (x : RealFourSpace) : ‖evenCoordsToComplex (nonnegHeightRep x)‖ = ‖evenCoordsToComplex x‖ := by
  unfold nonnegHeightRep; split_ifs <;> simp [evenCoordsToComplex_negPlaneInvolution]

theorem branchedCoverMap_nonnegHeightRep (x : RealFourSpace) : branchedCoverMap (nonnegHeightRep x) = branchedCoverMap x := by
  unfold nonnegHeightRep; split_ifs
  · rfl
  · exact branchedCoverMap_negPlaneInvolution x

theorem nonnegHeightRep_apply_two_nonneg (x : RealFourSpace) : 0 ≤ nonnegHeightRep x 2 := by
  unfold nonnegHeightRep; split_ifs with h
  · exact h
  · simp; linarith

theorem nonnegHeightRep_mem_halfPuncturedTubeDomain {R : ℝ} {x : RealFourSpace} (hx : x ∈ puncturedTubeDomain R) : nonnegHeightRep x ∈ halfPuncturedTubeDomain R :=
  ⟨by simpa using (evenCoordsToComplex_nonnegHeightRep_ne_zero_iff x).2 ⟨hx.1, trivial⟩, by rw [norm_evenCoordsToComplex_nonnegHeightRep]; exact hx.2,
    by linarith [nonnegHeightRep_apply_two_nonneg x, invTubeRadius_pos]⟩

theorem negPlaneInvolution_mem_halfPuncturedTubeDomain {R : ℝ} {x : RealFourSpace} (h1 : evenCoordsToComplex x ≠ 0) (h2 : ‖evenCoordsToComplex x‖ < R) (h3 : x 2 < invTubeRadius / 2) :
    negPlaneInvolution x ∈ halfPuncturedTubeDomain R :=
  ⟨by rw [evenCoordsToComplex_negPlaneInvolution]; exact neg_ne_zero.mpr h1, by rw [evenCoordsToComplex_negPlaneInvolution, norm_neg]; exact h2, by simp; linarith⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}

theorem extendByInvolution_eq_of_mem_halfPuncturedTubeDomain {F : LocalFrameSystem X ι} {Ω : Set X} {s : ℝ} {k : ℤ} {l ε Rm : ℝ} {πH πC : RealFourSpace → X}
    (H : HalfAdaptedTubeCharts F Ω s k l ε Rm πH πC) {x : RealFourSpace} (hx : x ∈ halfPuncturedTubeDomain Rm) : extendByInvolution πH x = πH x := by
  unfold extendByInvolution; split_ifs with h
  · rfl
  · exact (H.adapted_eq_iff _ (negPlaneInvolution_mem_halfPuncturedTubeDomain hx.1 hx.2.1 (by linarith [invTubeRadius_pos])) _ hx).2 (branchedCoverMap_negPlaneInvolution x)

theorem extendByInvolution_eq_negPlaneInvolution_of_mem {F : LocalFrameSystem X ι} {Ω : Set X} {s : ℝ} {k : ℤ} {l ε Rm : ℝ} {πH πC : RealFourSpace → X}
    (H : HalfAdaptedTubeCharts F Ω s k l ε Rm πH πC) {x : RealFourSpace} (hx : x ∈ belowHalfRadiusDomain Rm) :
    extendByInvolution πH x = πH (negPlaneInvolution x) := by
  unfold extendByInvolution; split_ifs with h
  · exact (H.adapted_eq_iff _ ⟨hx.1, hx.2.1, by linarith [invTubeRadius_pos]⟩ _ (negPlaneInvolution_mem_halfPuncturedTubeDomain hx.1 hx.2.1 hx.2.2)).2
      (branchedCoverMap_negPlaneInvolution x).symm
  · rfl

theorem frameRelatedGerms_congr_of_eventuallyEq {Ω : Set X} {ψ ψ' π' : RealFourSpace → X} {e e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω ψ π' e e' u v) (hψ : ψ' =ᶠ[𝓝 u] ψ) : FrameRelatedGerms Ω ψ' π' e e' u v := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  refine ⟨φ, h1, h2, h3.trans hψ.symm, fun s => ?_⟩
  rw [hψ.self_of_nhds]; exact h4 s

end

def negPlaneInvolutionCLM : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM (A := RealFourSpace) (W := ℝ) ![-piLpProj ℝ (0 : Fin 4), piLpProj ℝ (1 : Fin 4), -piLpProj ℝ (2 : Fin 4), piLpProj ℝ (3 : Fin 4)]

theorem coe_negPlaneInvolutionCLM : (negPlaneInvolutionCLM : RealFourSpace → RealFourSpace) = negPlaneInvolution := by
  funext x; ext i; fin_cases i <;> simp [negPlaneInvolutionCLM]

theorem fderiv_negPlaneInvolution (u : RealFourSpace) : fderiv ℝ negPlaneInvolution u = negPlaneInvolutionCLM := by
  rw [← coe_negPlaneInvolutionCLM]; exact negPlaneInvolutionCLM.fderiv

theorem apply_coframe_of_isInvertible {e : Frame} {x : RealFourSpace} (h : (e x).IsInvertible) (z : RealFourSpace) : e x (e.coframe x z) = z := by
  unfold Frame.coframe; rcases h with ⟨A, hA⟩; rw [← hA]; simp

end HalfTubeInvolutionExtension
end MonopoleEquations
