import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionJetBounds

section
variable {A A2 A3 : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A2]
  [NormedSpace ℝ A2] [NormedAddCommGroup A3] [NormedSpace ℝ A3]

theorem iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (n : ℕ) (f : RealFourSpace → A) :
    iteratedFDerivWithin ℝ n f U x = iteratedFDeriv ℝ n f x :=
  iteratedFDerivWithin_of_isOpen n hU hx

theorem continuousOn_iteratedFDeriv_of_contDiffOn {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) U :=
  (hf.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx j f).symm

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuousOn_jetNormSq {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U)
    (k : ℕ) : ContinuousOn (jetNormSq k f) U := by
  show ContinuousOn (fun x => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2) U
  exact continuousOn_finsetSum _ fun j _ => ((continuousOn_iteratedFDeriv_of_contDiffOn hU hf j).norm).pow 2

theorem norm_iteratedFDeriv_add_le {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {f g : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y + g y) x‖ ≤ ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  show ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ _
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n (f + g), ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n f, ← iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx n g,
    iteratedFDerivWithin_add_apply ((hf x hx).of_le (mod_cast le_top))
      ((hg x hx).of_le (mod_cast le_top)) hU.uniqueDiffOn hx]
  exact norm_add_le _ _

theorem norm_iteratedFDeriv_bilinear_le (B : A →L[ℝ] A2 →L[ℝ] A3) {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U)
    {f : RealFourSpace → A} {g : RealFourSpace → A2} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hU.uniqueDiffOn hx (n := n)
    (mod_cast le_top)
  simp only [iteratedFDerivWithin_eq_iteratedFDeriv_of_isOpen hU hx] at this
  exact this
end

section
variable {Q W A : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup A] [NormedSpace ℝ A]

def fderivBasePoint (N : Q × RealFourSpace × W → A) (z : Q × RealFourSpace × W) : RealFourSpace →L[ℝ] A :=
  (fderiv ℝ N z).comp ((ContinuousLinearMap.inr ℝ Q (RealFourSpace × W)).comp (ContinuousLinearMap.inl ℝ RealFourSpace W))

def fderivFibre (N : Q × RealFourSpace × W → A) (z : Q × RealFourSpace × W) : W →L[ℝ] A :=
  (fderiv ℝ N z).comp ((ContinuousLinearMap.inr ℝ Q (RealFourSpace × W)).comp (ContinuousLinearMap.inr ℝ RealFourSpace W))

theorem isOpen_univ_prod_prod_univ {U : Set RealFourSpace} (hU : IsOpen U) : IsOpen (univ ×ˢ U ×ˢ (univ : Set W) : Set (Q × RealFourSpace × W)) :=
  isOpen_univ.prod (hU.prod isOpen_univ)

theorem contDiffOn_fderivBasePoint {U : Set RealFourSpace} (hU : IsOpen U) {N : Q × RealFourSpace × W → A}
    (hN : ContDiffOn ℝ ∞ N (univ ×ˢ U ×ˢ univ)) : ContDiffOn ℝ ∞ (fderivBasePoint N) (univ ×ˢ U ×ˢ univ) :=
  (hN.fderiv_of_isOpen (isOpen_univ_prod_prod_univ hU) (by simp)).clm_comp contDiffOn_const

theorem contDiffOn_fderivFibre {U : Set RealFourSpace} (hU : IsOpen U) {N : Q × RealFourSpace × W → A}
    (hN : ContDiffOn ℝ ∞ N (univ ×ˢ U ×ˢ univ)) : ContDiffOn ℝ ∞ (fderivFibre N) (univ ×ˢ U ×ˢ univ) :=
  (hN.fderiv_of_isOpen (isOpen_univ_prod_prod_univ hU) (by simp)).clm_comp contDiffOn_const

theorem contDiffOn_comp_graph {U : Set RealFourSpace} {N : Q × RealFourSpace × W → A} (hN : ContDiffOn ℝ ∞ N (univ ×ˢ U ×ˢ univ))
    (p : Q) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun y => N (p, y, f y)) U :=
  hN.comp (contDiffOn_const.prodMk (contDiffOn_id.prodMk hf)) fun _ hy => ⟨mem_univ _, hy, mem_univ _⟩

theorem fderiv_comp_graph_eq {U : Set RealFourSpace} (hU : IsOpen U) {N : Q × RealFourSpace × W → A}
    (hN : ContDiffOn ℝ ∞ N (univ ×ˢ U ×ˢ univ)) (p : Q) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U)
    {y : RealFourSpace} (hy : y ∈ U) :
    fderiv ℝ (fun y => N (p, y, f y)) y =
      fderivBasePoint N (p, y, f y) + ContinuousLinearMap.compL ℝ RealFourSpace W A (fderivFibre N (p, y, f y)) (fderiv ℝ f y) := by
  have hfd : DifferentiableAt ℝ f y := (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hNd : DifferentiableAt ℝ N (p, y, f y) :=
    (hN.contDiffAt ((isOpen_univ_prod_prod_univ hU).mem_nhds ⟨mem_univ _, hy, mem_univ _⟩)).differentiableAt (by simp)
  have hg : HasFDerivAt (fun y : RealFourSpace => (p, y, f y))
      ((0 : RealFourSpace →L[ℝ] Q).prod ((ContinuousLinearMap.id ℝ RealFourSpace).prod (fderiv ℝ f y))) y :=
    (hasFDerivAt_const p y).prodMk ((hasFDerivAt_id y).prodMk hfd.hasFDerivAt)
  have hc : HasFDerivAt (fun y => N (p, y, f y))
      ((fderiv ℝ N (p, y, f y)).comp
        ((0 : RealFourSpace →L[ℝ] Q).prod ((ContinuousLinearMap.id ℝ RealFourSpace).prod (fderiv ℝ f y)))) y :=
    hNd.hasFDerivAt.comp y hg
  rw [hc.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.compL_apply, fderivBasePoint, fderivFibre, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.id_apply]
  rw [← map_add]
  congr 1
  simp
end

end GraphCompositionJetBounds
end MonopoleEquations
