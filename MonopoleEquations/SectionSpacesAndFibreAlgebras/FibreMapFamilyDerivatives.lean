import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedSolutionsAndRealizations
import MonopoleEquations.SectionSpacesAndFibreAlgebras.HomBundleColumnCocycle

open scoped Topology ContDiff RealInnerProductSpace Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorSmoothness

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def uncurriedFibreMap (n : ℝ → 𝒜.LocalFamily (W → W')) (a : Fin 𝒜.numCharts) (z : ℝ × RealFourSpace × W) : W' := n z.1 a z.2.1 z.2.2

def timeDerivFamily (n : ℝ → 𝒜.LocalFamily (W → W')) : ℝ → 𝒜.LocalFamily (W → W') := fun t a x w => deriv (fun t' => n t' a x w) t

def fibreDeriv (n : ℝ → 𝒜.LocalFamily (W → W')) : ℝ → 𝒜.LocalFamily (W → HomColumns W W') := fun t a x w =>
  toColumns W W' (fderiv ℝ (n t a x) w)

def fibreInclusion : W →L[ℝ] ℝ × RealFourSpace × W := (ContinuousLinearMap.inr ℝ ℝ (RealFourSpace × W)).comp (ContinuousLinearMap.inr ℝ RealFourSpace W)

theorem isOpen_univ_prod_chartTarget_prod_univ (a : Fin 𝒜.numCharts) : IsOpen ((univ : Set ℝ) ×ˢ 𝒜.chartTarget a ×ˢ (univ : Set W)) :=
  isOpen_univ.prod ((𝒜.chart a).open_target.prod isOpen_univ)

variable {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {n : ℝ → 𝒜.LocalFamily (W → W')}

theorem hasFDerivAt_uncurriedFibreMap (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {z : ℝ × RealFourSpace × W} (hz : z.2.1 ∈ 𝒜.chartTarget a) :
    HasFDerivAt (uncurriedFibreMap n a) (fderiv ℝ (uncurriedFibreMap n a) z) z :=
  (((hn.contDiffOn a).differentiableOn (by simp) z ⟨mem_univ _, hz, mem_univ _⟩).differentiableAt
    ((isOpen_univ_prod_chartTarget_prod_univ a).mem_nhds ⟨mem_univ _, hz, mem_univ _⟩)).hasFDerivAt

theorem hasDerivAt_fibreMap_time (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (t : ℝ) (w : W) :
    HasDerivAt (fun t' => n t' a x w) (fderiv ℝ (uncurriedFibreMap n a) (t, x, w) (1, 0, 0)) t := by
  have h1 : HasDerivAt (fun t' : ℝ => (t', x, w)) ((1 : ℝ), (0 : RealFourSpace × W)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, w))
  exact (hasFDerivAt_uncurriedFibreMap hn (z := (t, x, w)) hx).comp_hasDerivAt t h1

theorem hasFDerivAt_fibreMap_fibre (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (t : ℝ) (w : W) :
    HasFDerivAt (n t a x) ((fderiv ℝ (uncurriedFibreMap n a) (t, x, w)).comp fibreInclusion) w := by
  have h := (hasFDerivAt_uncurriedFibreMap hn (z := (t, x, w)) hx).comp w
    ((hasFDerivAt_prodMk_right t (x, w)).comp w (hasFDerivAt_prodMk_right x w))
  exact h

theorem timeDeriv_eq_fderiv_uncurriedFibreMap (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (t : ℝ) (w : W) :
    timeDerivFamily n t a x w = fderiv ℝ (uncurriedFibreMap n a) (t, x, w) (1, 0, 0) :=
  (hasDerivAt_fibreMap_time hn hx t w).deriv

theorem fderiv_fibre_eq_comp_fibreInclusion (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (t : ℝ) (w : W) :
    fderiv ℝ (n t a x) w = (fderiv ℝ (uncurriedFibreMap n a) (t, x, w)).comp fibreInclusion :=
  (hasFDerivAt_fibreMap_fibre hn hx t w).fderiv

theorem fderiv_uncurriedFibreMap_apply_eq_timeDeriv_add (hn : κ.IsSmoothFibreMapFamily κ' n) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (t τ : ℝ) (w h : W) :
    fderiv ℝ (uncurriedFibreMap n a) (t, x, w) (τ, 0, h) = τ • timeDerivFamily n t a x w + fderiv ℝ (n t a x) w h := by
  rw [timeDeriv_eq_fderiv_uncurriedFibreMap hn hx, fderiv_fibre_eq_comp_fibreInclusion hn hx]
  have : ((τ, 0, h) : ℝ × RealFourSpace × W) = τ • ((1 : ℝ), (0 : RealFourSpace), (0 : W)) + fibreInclusion h := by
    simp [fibreInclusion]
  rw [this, map_add, map_smul]
  rfl

theorem isSmoothFibreMapFamily_timeDeriv (hn : κ.IsSmoothFibreMapFamily κ' n) : κ.IsSmoothFibreMapFamily κ' (timeDerivFamily n) where
  contDiffOn a := by
    have hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × W => fderiv ℝ (uncurriedFibreMap n a) z (1, 0, 0))
        (univ ×ˢ 𝒜.chartTarget a ×ˢ univ) :=
      ((hn.contDiffOn a).fderiv_of_isOpen (isOpen_univ_prod_chartTarget_prod_univ a) (by simp)).clm_apply contDiffOn_const
    refine hf.congr fun z hz => ?_
    exact timeDeriv_eq_fderiv_uncurriedFibreMap hn hz.2.1 z.1 z.2.2
  apply_transition_eq t a b x hx v := by
    have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (transition_mem_overlap_symm hx).1
    have hfun : (fun t' => n t' a x (κ a b x v)) = fun t' => κ' a b x (n t' b (𝒜.transition a b x) v) :=
      funext fun t' => hn.apply_transition_eq t' a b x hx v
    have h2 := (κ' a b x).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fibreMap_time hn hxb t v)
    show deriv (fun t' => n t' a x (κ a b x v)) t = κ' a b x (deriv (fun t' => n t' b (𝒜.transition a b x) v) t)
    rw [hfun, (hasDerivAt_fibreMap_time hn hxb t v).deriv]
    exact h2.deriv

theorem isSmoothFibreMapFamily_fibreDeriv (hκ : κ.IsOrthogonalCocycle) (hn : κ.IsSmoothFibreMapFamily κ' n) : κ.IsSmoothFibreMapFamily (homCocycle κ κ') (fibreDeriv n) where
  contDiffOn a := by
    have hf : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × W => toColumns W W' ((fderiv ℝ (uncurriedFibreMap n a) z).comp fibreInclusion))
        (univ ×ˢ 𝒜.chartTarget a ×ˢ univ) :=
      contDiffOn_const.clm_apply
        (((hn.contDiffOn a).fderiv_of_isOpen (isOpen_univ_prod_chartTarget_prod_univ a) (by simp)).clm_comp contDiffOn_const)
    refine hf.congr fun z hz => ?_
    show toColumns W W' (fderiv ℝ (n z.1 a z.2.1) z.2.2) = _
    rw [fderiv_fibre_eq_comp_fibreInclusion hn hz.2.1 z.1 z.2.2]
  apply_transition_eq t a b x hx v := by
    have hxa : x ∈ 𝒜.chartTarget a := hx.1
    have hxb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (transition_mem_overlap_symm hx).1
    refine toColumns_eq_homCocycle_of_comp_eq hκ hx _ _ ?_
    have h1 : HasFDerivAt (fun w => n t a x (κ a b x w))
        ((fderiv ℝ (n t a x) (κ a b x v)).comp (κ a b x)) v :=
      (hasFDerivAt_fibreMap_fibre hn hxa t (κ a b x v)).differentiableAt.hasFDerivAt.comp v
        (κ a b x).hasFDerivAt
    have h2 : HasFDerivAt (fun w => κ' a b x (n t b (𝒜.transition a b x) w))
        ((κ' a b x).comp (fderiv ℝ (n t b (𝒜.transition a b x)) v)) v :=
      (κ' a b x).hasFDerivAt.comp v (hasFDerivAt_fibreMap_fibre hn hxb t v).differentiableAt.hasFDerivAt
    have hfun : (fun w => n t a x (κ a b x w)) = fun w => κ' a b x (n t b (𝒜.transition a b x) w) :=
      funext fun w => hn.apply_transition_eq t a b x hx w
    rw [hfun] at h1
    exact h1.unique h2

end SuperpositionOperatorSmoothness
end MonopoleEquations
