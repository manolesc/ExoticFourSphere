import MonopoleEquations.ConnectionsAndCurvature.MatrixLeftMultiplication
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CocycleTrivialization

theorem smoothTransition_ray_mem {Ω : Set RealFourSpace} {z : RealFourSpace} (hst : StarConvex ℝ z Ω) {y : RealFourSpace} (hy : y ∈ Ω) (τ : ℝ) :
    z + Real.smoothTransition τ • (y - z) ∈ Ω :=
  hst.add_smul_sub_mem hy (Real.smoothTransition.nonneg τ) (Real.smoothTransition.le_one τ)

theorem differentiable_smoothTransition : Differentiable ℝ Real.smoothTransition :=
  (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).1

theorem contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).2

theorem hasDerivAt_smoothTransition_ray (z y : RealFourSpace) (τ : ℝ) :
    HasDerivAt (fun t => z + Real.smoothTransition t • (y - z))
      (deriv Real.smoothTransition τ • (y - z)) τ :=
  ((differentiable_smoothTransition τ).hasDerivAt.smul_const (y - z)).const_add z

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
  [FiniteDimensional ℝ R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exists_contDiffOn_section_of_projector [Fact LinearODEWellPosed] {Ω : Set RealFourSpace} {z : RealFourSpace} (hΩ : IsOpen Ω) (hst : StarConvex ℝ z Ω)
    {P : RealFourSpace → (ι → R) →L[ℝ] (ι → R)} (hP : ContDiffOn ℝ ∞ P Ω)
    (hPP : ∀ y ∈ Ω, ∀ v, P y (P y v) = P y v) (hPa : ∀ y ∈ Ω, ∀ s t, starDotProduct (P y s) t = starDotProduct s (P y t))
    (e0 : ι → R) (he0 : P z e0 = e0) :
    ∃ S : RealFourSpace → ι → R, ContDiffOn ℝ ∞ S Ω ∧ ∀ y ∈ Ω, P y (S y) = S y ∧ starDotProduct (S y) (S y) = starDotProduct e0 e0 := by
  have hode : LinearODEWellPosed := @Fact.out LinearODEWellPosed _
  set γ : ℝ → RealFourSpace → RealFourSpace := fun τ y => z + Real.smoothTransition τ • (y - z) with hγ
  have hP' := (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).1 hP
  have hγs : ContDiff ℝ ∞ (fun p : ℝ × RealFourSpace => γ p.1 p.2) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (contDiff_snd.sub contDiff_const))
  have hmaps : Set.MapsTo (fun p : ℝ × RealFourSpace => γ p.1 p.2) (Set.univ ×ˢ Ω) Ω :=
    fun p hp => smoothTransition_ray_mem hst hp.2 p.1
  set L : ℝ × RealFourSpace → (ι → R) →L[ℝ] (ι → R) :=
    fun p => fderiv ℝ P (γ p.1 p.2) (deriv Real.smoothTransition p.1 • (p.2 - z)) with hLdef
  have hL : ContDiffOn ℝ ∞ L (Set.univ ×ˢ Ω) :=
    (hP'.2.comp hγs.contDiffOn hmaps).clm_apply
      ((contDiff_deriv_smoothTransition.comp contDiff_fst).smul (contDiff_snd.sub contDiff_const)).contDiffOn
  obtain ⟨⟨s, hs, hs0, hsd⟩, -⟩ := hode hΩ hL (fun _ => e0) contDiffOn_const
  set L2 : ℝ × RealFourSpace → (ι → R) →L[ℝ] (ι → R) := fun p => -((P (γ p.1 p.2)).comp (L p)) with hL2def
  have hL2 : ContDiffOn ℝ ∞ L2 (Set.univ ×ˢ Ω) :=
    ((hP.comp hγs.contDiffOn hmaps).clm_comp hL).neg
  obtain ⟨-, huniq⟩ := hode hΩ hL2 (fun _ => 0) contDiffOn_const
  have h1 : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  refine ⟨fun y => s (1, y), ?_, ?_⟩
  · exact hs.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨h1, hy⟩)
  intro y hy
  have hγ0 : γ 0 y = z := by simp [hγ, Real.smoothTransition.zero]
  have hγ1 : γ 1 y = y := by simp [hγ, Real.smoothTransition.one]
  have key := fixed_and_starDotProduct_eq_of_hasDerivAt (Q := fun τ => P (γ τ y)) (L := fun τ => L (τ, y)) (σ := fun τ => s (τ, y))
    (fun τ => ((hP'.1.differentiableAt (hΩ.mem_nhds (smoothTransition_ray_mem hst hy τ))).hasFDerivAt.comp_hasDerivAt
      τ (hasDerivAt_smoothTransition_ray z y τ)))
    (fun τ v => hPP _ (smoothTransition_ray_mem hst hy τ) v) (fun τ s t => hPa _ (smoothTransition_ray_mem hst hy τ) s t)
    (fun τ hτ => hsd y hy τ hτ) (fun w hw0 hw τ hτ => huniq y hy w hw0 hw τ hτ)
    (by simp only [hs0 y hy, hγ0, he0])
  simp only [hγ1, hs0 y hy] at key
  exact key
end

end CocycleTrivialization
end MonopoleEquations
