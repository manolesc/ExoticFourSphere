import MonopoleEquations.SectionSpacesAndFibreAlgebras.PointEvaluationAndGeometricSystem
open scoped ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace ChartSectionConstruction
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem mem_chartTarget_of_mem_overlap {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : x ∈ 𝒜.chartTarget a := hx.1
theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2
theorem indicatorTarget_of_mem {α : Type} [Zero α] (f : 𝒜.LocalFamily α) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒜.indicatorTarget f a x = f a x := Set.indicator_of_mem hx _
theorem indicatorTarget_of_notMem {α : Type} [Zero α] (f : 𝒜.LocalFamily α) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∉ 𝒜.chartTarget a) :
    𝒜.indicatorTarget f a x = 0 := Set.indicator_of_notMem hx _

theorem isSmoothSection_and_eq_zero_off_target {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections) :
    κ.IsSmoothSection u.1 ∧ ∀ a x, x ∉ 𝒜.chartTarget a → u.1 a x = 0 := u.2

theorem indicatorTarget_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {f : 𝒜.LocalFamily W} (h : κ.IsSmoothSection f) : 𝒜.indicatorTarget f ∈ κ.smoothSections := by
  refine (show κ.IsSmoothSection (𝒜.indicatorTarget f) ∧ ∀ a x, x ∉ 𝒜.chartTarget a → 𝒜.indicatorTarget f a x = 0 from ⟨⟨fun a => ?_, ?_⟩, ?_⟩)
  · exact (h.1 a).congr fun x hx => indicatorTarget_of_mem f hx
  · intro a b x hx
    rw [indicatorTarget_of_mem f (mem_chartTarget_of_mem_overlap hx), indicatorTarget_of_mem f (transition_mem_chartTarget hx)]
    exact h.2 a b x hx
  · intro a x hx
    exact indicatorTarget_of_notMem f hx

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : 𝒜.EqOnTargets u.1 v.1) : u = v := by
  refine Subtype.ext (funext fun a => funext fun x => ?_)
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a hx
  · rw [(isSmoothSection_and_eq_zero_off_target u).2 a x hx, (isSmoothSection_and_eq_zero_off_target v).2 a x hx]

theorem exists_linearMap_of_local {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (f : 𝒜.LocalFamily W → 𝒜.LocalFamily W')
    (hs : ∀ u : κ.smoothSections, κ'.IsSmoothSection (f u.1))
    (ha : ∀ u v : κ.smoothSections, 𝒜.EqOnTargets (f (u + v).1) (f u.1 + f v.1))
    (hc : ∀ (c : ℝ) (u : κ.smoothSections), 𝒜.EqOnTargets (f (c • u).1) (c • f u.1)) :
    ∃ T : κ.smoothSections →ₗ[ℝ] κ'.smoothSections, ∀ u, 𝒜.EqOnTargets (T u).1 (f u.1) := by
  refine ⟨{ toFun := fun u => ⟨𝒜.indicatorTarget (f u.1), indicatorTarget_mem_smoothSections (hs u)⟩, map_add' := ?_, map_smul' := ?_ },
    fun u a x hx => indicatorTarget_of_mem _ hx⟩
  · intro u v
    refine smoothSections_ext fun a x hx => ?_
    refine (indicatorTarget_of_mem _ hx).trans ((ha u v a hx).trans ?_)
    show f u.1 a x + f v.1 a x = 𝒜.indicatorTarget (f u.1) a x + 𝒜.indicatorTarget (f v.1) a x
    rw [indicatorTarget_of_mem _ hx, indicatorTarget_of_mem _ hx]
  · intro c u
    refine smoothSections_ext fun a x hx => ?_
    refine (indicatorTarget_of_mem _ hx).trans ((hc c u a hx).trans ?_)
    show c • f u.1 a x = c • 𝒜.indicatorTarget (f u.1) a x
    rw [indicatorTarget_of_mem _ hx]

theorem isSmoothSection_map_of_isConstantBundleMap {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (hL : κ.IsConstantBundleMap κ' L) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : κ'.IsSmoothSection fun a x => L (u a x) := by
  refine ⟨fun a => L.contDiff.comp_contDiffOn (hu.1 a), fun a b x hx => ?_⟩
  show L (u a x) = κ' a b x (L (u b (𝒜.transition a b x)))
  rw [hu.2 a b x hx]
  exact (DFunLike.congr_fun (hL a b x hx) _).symm

theorem isSmoothSection_bilinear {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} {β : W →L[ℝ] W' →L[ℝ] W''}
    (hβ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w))
    {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W'} (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) :
    κ''.IsSmoothSection fun a x => β (u a x) (v a x) := by
  refine ⟨fun a => (β.contDiff.comp_contDiffOn (hu.1 a)).clm_apply (hv.1 a), fun a b x hx => ?_⟩
  show β (u a x) (v a x) = κ'' a b x (β (u b (𝒜.transition a b x)) (v b (𝒜.transition a b x)))
  rw [hu.2 a b x hx, hv.2 a b x hx]
  exact hβ a b x hx _ _

theorem exists_bilinearMap_of_local {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''} (β : W →L[ℝ] W' →L[ℝ] W'')
    (hβ : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, β (κ a b x v) (κ' a b x w) = κ'' a b x (β v w)) :
    ∃ Q : κ.smoothSections →ₗ[ℝ] κ'.smoothSections →ₗ[ℝ] κ''.smoothSections, IsPointwiseBilinearRepresentedBy Q fun _ _ => β := by
  let F : κ.smoothSections → κ'.smoothSections → κ''.smoothSections := fun u v =>
    ⟨𝒜.indicatorTarget fun a x => β (u.1 a x) (v.1 a x), indicatorTarget_mem_smoothSections (isSmoothSection_bilinear hβ (isSmoothSection_and_eq_zero_off_target u).1 (isSmoothSection_and_eq_zero_off_target v).1)⟩
  have hF : ∀ u v a x, x ∈ 𝒜.chartTarget a → (F u v).1 a x = β (u.1 a x) (v.1 a x) :=
    fun u v a x hx => indicatorTarget_of_mem (fun a x => β (u.1 a x) (v.1 a x)) hx
  refine ⟨LinearMap.mk₂ ℝ F ?_ ?_ ?_ ?_, fun u v a x hx => hF u v a x hx⟩
  · intro u u' v
    refine smoothSections_ext fun a x hx => ?_
    show (F (u + u') v).1 a x = (F u v).1 a x + (F u' v).1 a x
    rw [hF _ _ _ _ hx, hF _ _ _ _ hx, hF _ _ _ _ hx]
    show β (u.1 a x + u'.1 a x) (v.1 a x) = _
    simp
  · intro c u v
    refine smoothSections_ext fun a x hx => ?_
    show (F (c • u) v).1 a x = c • (F u v).1 a x
    rw [hF _ _ _ _ hx, hF _ _ _ _ hx]
    show β (c • u.1 a x) (v.1 a x) = _
    simp
  · intro u v v'
    refine smoothSections_ext fun a x hx => ?_
    show (F u (v + v')).1 a x = (F u v).1 a x + (F u v').1 a x
    rw [hF _ _ _ _ hx, hF _ _ _ _ hx, hF _ _ _ _ hx]
    show β (u.1 a x) (v.1 a x + v'.1 a x) = _
    simp
  · intro c u v
    refine smoothSections_ext fun a x hx => ?_
    show (F u (c • v)).1 a x = c • (F u v).1 a x
    rw [hF _ _ _ _ hx, hF _ _ _ _ hx]
    show β (u.1 a x) (c • v.1 a x) = _
    simp
end ChartSectionConstruction

open ChartSectionConstruction in
theorem localOperatorsExist : LocalOperatorsExist := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ _ W' _ _ _ κ' _
  refine ⟨fun u v h => smoothSections_ext h, fun f hf => ⟨⟨𝒜.indicatorTarget f, indicatorTarget_mem_smoothSections hf⟩, fun a x hx => indicatorTarget_of_mem f hx⟩,
    fun f hs ha hc => exists_linearMap_of_local f hs ha hc, fun L hL => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := exists_linearMap_of_local (κ := κ) (κ' := κ') (fun u a x => L (u a x))
      (fun u => isSmoothSection_map_of_isConstantBundleMap hL (isSmoothSection_and_eq_zero_off_target u).1)
      (fun u v a x _ => map_add L (u.1 a x) (v.1 a x))
      (fun c u a x _ => map_smul L c (u.1 a x))
    exact ⟨T, fun u a x hx => hT u a hx⟩
  · intro W'' _ _ _ κ'' _ β hβ
    exact exists_bilinearMap_of_local β hβ

instance instFactExistsFibreAlgebraMkCLM : Fact LocalOperatorsExist := ⟨localOperatorsExist⟩
end MonopoleEquations
