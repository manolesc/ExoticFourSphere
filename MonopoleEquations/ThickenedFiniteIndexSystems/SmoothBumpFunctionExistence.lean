import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace SmoothBumpFunctionExistence

theorem hasSmoothBumpFunction_of_innerProductSpace (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : HasSmoothBumpFunction X := by
  refine ⟨fun x => Real.smoothTransition (1 - ‖x‖ ^ 2), ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  · simp
  · intro x hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    nlinarith

theorem hasSmoothBumpFunction_prod {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (h : HasSmoothBumpFunction X) (h' : HasSmoothBumpFunction X') :
    HasSmoothBumpFunction (X × X') := by
  obtain ⟨β, hβ, h0, h1⟩ := h
  obtain ⟨β', hβ', h0', h1'⟩ := h'
  refine ⟨fun x => β x.1 * β' x.2, ?_, by simp [h0, h0'], ?_⟩
  · exact (hβ.comp contDiff_fst).mul (hβ'.comp contDiff_snd)
  · intro x hx
    rcases le_max_iff.1 (by simpa [Prod.norm_def] using hx : 1 ≤ max ‖x.1‖ ‖x.2‖) with h | h
    · simp [h1 _ h]
    · simp [h1' _ h]

theorem hasSmoothBumpFunction_of_continuousLinearEquiv {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] (e : X ≃L[ℝ] X') (h : HasSmoothBumpFunction X) : HasSmoothBumpFunction X' := by
  obtain ⟨β, hβ, h0, h1⟩ := h
  refine ⟨fun y => β ((‖(e : X →L[ℝ] X')‖ + 1) • e.symm y), ?_, by simp [h0], ?_⟩
  · exact hβ.comp (contDiff_const.smul e.symm.contDiff)
  · intro y hy
    refine h1 _ ?_
    have hn : 0 ≤ ‖(e : X →L[ℝ] X')‖ := norm_nonneg _
    have hle : ‖y‖ ≤ ‖(e : X →L[ℝ] X')‖ * ‖e.symm y‖ := by
      have := (e : X →L[ℝ] X').le_opNorm (e.symm y)
      simpa using this
    have hs : 0 ≤ ‖e.symm y‖ := norm_nonneg _
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith

end SmoothBumpFunctionExistence

theorem smoothBumpFunctionProperties : SmoothBumpFunctionProperties :=
  ⟨fun X _ _ => SmoothBumpFunctionExistence.hasSmoothBumpFunction_of_innerProductSpace X, fun _ _ _ _ _ _ =>
    ⟨SmoothBumpFunctionExistence.hasSmoothBumpFunction_prod, SmoothBumpFunctionExistence.hasSmoothBumpFunction_of_continuousLinearEquiv⟩⟩

instance instFactSmoothBumpFunctionProperties : Fact SmoothBumpFunctionProperties := ⟨smoothBumpFunctionProperties⟩

end MonopoleEquations
