import MonopoleEquations.SectionSpacesAndFibreAlgebras.OperatorPathTimeSpaceDerivatives
open scoped Topology ContDiff
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace OperatorPathDifferentiability

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

def timeDerivFamily (A : ℝ → 𝒜.LocalFamily V) : ℝ → 𝒜.LocalFamily V := fun t a x => timeDeriv (fun z : ℝ × RealFourSpace => A z.1 a z.2) (t, x)

theorem contDiffOn_timeDerivFamily {A : ℝ → 𝒜.LocalFamily V}
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a)) :
    ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => timeDerivFamily A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a) :=
  fun a => contDiffOn_timeDeriv (isOpen_chartTarget a) (hA a)

theorem timeDerivFamily_eq_zero {A : ℝ → 𝒜.LocalFamily V} (h0 : ∀ t, A t = 0) : ∀ t, timeDerivFamily A t = 0 := by
  intro t
  funext a x
  have e : (fun z : ℝ × RealFourSpace => A z.1 a z.2) = fun _ => 0 := funext fun z => by simp [h0]
  simp only [timeDerivFamily, e, timeDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  rfl

theorem isSmooth_apply_of_contDiffOn {A : ℝ → 𝒜.LocalFamily V}
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a)) (t : ℝ) :
    𝒜.IsSmooth (A t) := fun a => contDiffOn_slice (hA a) t

theorem timeIncrementError_eq_zero {A : ℝ → 𝒜.LocalFamily V} (h0 : ∀ t, A t = 0) (a : Fin 𝒜.numCharts) (t h : ℝ) (y : RealFourSpace) :
    timeIncrementError (fun z : ℝ × RealFourSpace => A z.1 a z.2) t h y = 0 := by
  simp [timeIncrementError, timeDeriv, h0]
end

theorem hasDerivAt_apply_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ → E →L[ℝ] F} {c' : E →L[ℝ] F} {t : ℝ}
    (h : HasDerivAt c c' t) (v : E) : HasDerivAt (fun r => c r v) (c' v) t :=
  (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t h

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem firstOrderOp_add {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {f g : RealFourSpace → W} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstOrderOp a b (f + g) x = firstOrderOp a b f x + firstOrderOp a b g x := by
  simp only [firstOrderOp, fderiv_add hf hg, Pi.add_apply, map_add]; abel

theorem firstOrderOp_smul {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {f : RealFourSpace → W} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) : firstOrderOp a b (c • f) x = c • firstOrderOp a b f x := by
  simp only [firstOrderOp, fderiv_const_smul hf c, Pi.smul_apply, map_smul, smul_add]

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a ∧ 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  ⟨hx.1, (𝒜.chart b).map_source hx.2⟩

theorem differentiableAt_smoothSections {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    DifferentiableAt ℝ (u.1 a) x :=
  ((u.2.1.1 a).differentiableOn (by simp) x hx).differentiableAt ((isOpen_chartTarget a).mem_nhds hx)

theorem exists_isFirstOrderRepresentedBy_timeDerivFamily {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {P : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {A : ℝ → 𝒜.LocalFamily ((RealFourSpace →L[ℝ] W) →L[ℝ] W')} {B : ℝ → 𝒜.LocalFamily (W →L[ℝ] W')}
    (hA : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => A z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hB : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => B z.1 a z.2) (univ ×ˢ 𝒜.chartTarget a))
    (hR : ∀ t, IsFirstOrderRepresentedBy (P t) (A t) (B t)) :
    ∃ P' : ℝ → κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ t, IsFirstOrderRepresentedBy (P' t) (timeDerivFamily A t) (timeDerivFamily B t) := by
  have mem : ∀ t (u : κ.smoothSections), 𝒜.indicatorTarget (fun a => firstOrderOp (timeDerivFamily A t a) (timeDerivFamily B t a) (u.1 a)) ∈ κ'.smoothSections := by
    intro t u
    refine ⟨⟨fun a => ?_, fun a b x hx => ?_⟩, fun a x hx => ?_⟩
    · refine ContDiffOn.congr ?_ fun y hy => Set.indicator_of_mem hy _
      exact ((isSmooth_apply_of_contDiffOn (contDiffOn_timeDerivFamily hA) t a).clm_apply (contDiffOn_fderiv_of_isOpen (isOpen_chartTarget a) (u.2.1.1 a))).add
        ((isSmooth_apply_of_contDiffOn (contDiffOn_timeDerivFamily hB) t a).clm_apply (u.2.1.1 a))
    · obtain ⟨hxa, hyb⟩ := mem_chartTarget_of_mem_overlap hx
      simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hxa, Set.indicator_of_mem hyb, firstOrderOp]
      set y := 𝒜.transition a b x
      have key : (fun s => A s a x (fderiv ℝ (u.1 a) x) + B s a x (u.1 a x)) =
          fun s => κ' a b x (A s b y (fderiv ℝ (u.1 b) y) + B s b y (u.1 b y)) := by
        funext s
        have h := (P s u).2.1.2 a b x hx
        rw [hR s u a x hxa, hR s u b y hyb] at h
        exact h
      have hL : HasDerivAt (fun s => A s a x (fderiv ℝ (u.1 a) x) + B s a x (u.1 a x))
          (timeDerivFamily A t a x (fderiv ℝ (u.1 a) x) + timeDerivFamily B t a x (u.1 a x)) t :=
        (hasDerivAt_apply_const (hasDerivAt_timeDeriv (isOpen_chartTarget a) (hA a) hxa t) (fderiv ℝ (u.1 a) x)).add
          (hasDerivAt_apply_const (hasDerivAt_timeDeriv (isOpen_chartTarget a) (hB a) hxa t) (u.1 a x))
      have hRR : HasDerivAt (fun s => κ' a b x (A s b y (fderiv ℝ (u.1 b) y) + B s b y (u.1 b y)))
          (κ' a b x (timeDerivFamily A t b y (fderiv ℝ (u.1 b) y) + timeDerivFamily B t b y (u.1 b y))) t :=
        (κ' a b x).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_apply_const (hasDerivAt_timeDeriv (isOpen_chartTarget b) (hA b) hyb t) (fderiv ℝ (u.1 b) y)).add
            (hasDerivAt_apply_const (hasDerivAt_timeDeriv (isOpen_chartTarget b) (hB b) hyb t) (u.1 b y)))
      rw [key] at hL
      exact hL.unique hRR
    · simp only [FiniteAtlas.indicatorTarget]
      exact Set.indicator_of_notMem hx _
  refine ⟨fun t => { toFun := fun u => ⟨_, mem t u⟩, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro u v
    apply Subtype.ext
    funext a x
    simp only [Submodule.coe_add, Pi.add_apply, FiniteAtlas.indicatorTarget]
    by_cases hx : x ∈ 𝒜.chartTarget a
    · simp only [Set.indicator_of_mem hx]
      exact firstOrderOp_add (differentiableAt_smoothSections u hx) (differentiableAt_smoothSections v hx)
    · simp only [Set.indicator_of_notMem hx, add_zero]
  · intro c u
    apply Subtype.ext
    funext a x
    simp only [Submodule.coe_smul, Pi.smul_apply, FiniteAtlas.indicatorTarget, RingHom.id_apply]
    by_cases hx : x ∈ 𝒜.chartTarget a
    · simp only [Set.indicator_of_mem hx]
      exact firstOrderOp_smul (differentiableAt_smoothSections u hx) c
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  · intro t u a x hx
    show 𝒜.indicatorTarget (fun a => firstOrderOp (timeDerivFamily A t a) (timeDerivFamily B t a) (u.1 a)) a x = _
    simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]
end

end OperatorPathDifferentiability
end MonopoleEquations
