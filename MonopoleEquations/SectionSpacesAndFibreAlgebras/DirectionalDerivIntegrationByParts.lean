import MonopoleEquations.SectionSpacesAndFibreAlgebras.DirectionalDerivCutoffBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace DirectionalDerivIntegration

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def directionalDeriv (g : RealFourSpace → W) (v x : RealFourSpace) : W := fderiv ℝ g x v

theorem contDiffOn_directionalDeriv {g : RealFourSpace → W} {U : Set RealFourSpace} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (v : RealFourSpace) : ContDiffOn ℝ ∞ (directionalDeriv g v) U :=
  (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem integral_mul_inner_directionalDeriv_eq_neg {ψ : RealFourSpace → ℝ} {U K' : Set RealFourSpace} (hU : IsOpen U) (hK' : IsCompact K') (hK'U : K' ⊆ U)
    (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ K') {g h : RealFourSpace → W} (hg : ContDiffOn ℝ ∞ g U)
    (hh : ContDiffOn ℝ ∞ h U) (v : RealFourSpace) :
    ∫ x, ψ x * ⟪directionalDeriv g v x, h x⟫ = - ∫ x, ⟪g x, directionalDeriv (fun y => ψ y • h y) v x⟫ := by
  set G : RealFourSpace → W := fun y => ψ y • h y with hGdef
  have hsU : tsupport ψ ⊆ U := hs.trans hK'U
  have hG : ContDiff ℝ ∞ G := contDiff_smul_of_tsupport_subset hU hψ hsU hh
  have hGs : tsupport G ⊆ tsupport ψ := tsupport_smul_subset_left _ _
  have hT : IsCompact (tsupport ψ) := hK'.of_isClosed_subset (isClosed_tsupport _) hs
  have hG0 : ∀ x, x ∉ tsupport ψ → G x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h' => hx (hGs h'))
  have hG'0 : ∀ x, x ∉ tsupport ψ → directionalDeriv G v x = 0 := fun x hx => by
    simp [directionalDeriv, fderiv_of_notMem_tsupport ℝ (fun h' => hx (hGs h'))]
  have hgc : ContinuousOn g U := hg.continuousOn
  have hdg : ContinuousOn (directionalDeriv g v) U := (contDiffOn_directionalDeriv hU hg v).continuousOn
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (directionalDeriv G v) := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := innerSL ℝ) (f := g) (f' := directionalDeriv g v) (g := G) (g' := directionalDeriv G v) (v := v) ?_ ?_ ?_ ?_ ?_
  · have key' : ∫ x, ⟪g x, directionalDeriv G v x⟫ = -∫ x, ⟪directionalDeriv g v x, G x⟫ := key
    rw [key', neg_neg]
    congr 1; funext x; simp [G, real_inner_smul_right]
  · exact integrable_of_continuousOn_of_eq_zero_off hU hT hsU (hdg.inner hGc.continuousOn) (fun x hx => by simp [hG0 x hx])
  · exact integrable_of_continuousOn_of_eq_zero_off hU hT hsU (hgc.inner hG'c.continuousOn) (fun x hx => by simp [hG'0 x hx])
  · exact integrable_of_continuousOn_of_eq_zero_off hU hT hsU (hgc.inner hGc.continuousOn) (fun x hx => by simp [hG0 x hx])
  · intro x hx
    have hxU : x ∈ U := hsU (hGs hx)
    exact ((hg.differentiableOn (by simp) x hxU).differentiableAt
      (hU.mem_nhds hxU)).hasFDerivAt.hasLineDerivAt v
  · intro x _
    exact (hG.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v

end DirectionalDerivIntegration
end MonopoleEquations
