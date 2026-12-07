import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.ConnectionsAndCurvature.FrameDirectionalDerivative
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CouplingPathFamily

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isSmoothFamily_comp {N : ℝ → CompatibleMetric B} (hN : CompatibleMetric.IsSmoothFamily N) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    CompatibleMetric.IsSmoothFamily (fun t => N (f t)) := by
  intro a
  have hg : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => (f z.1, z.2)) :=
    (hf.comp contDiff_fst).prodMk contDiff_snd
  exact (hN a).comp hg.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)

theorem isSmoothFamily_of_frame_eq {r' s' : ℕ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {P' : QuaternionicRepresentation r' s' V'} {B' : LiftedPrincipalBundle P' 𝒜} {N : ℝ → CompatibleMetric B'} {N' : ℝ → CompatibleMetric B} (hN : CompatibleMetric.IsSmoothFamily N)
    (h : ∀ t, (N' t).frame = (N t).frame) :
    CompatibleMetric.IsSmoothFamily N' := by
  intro a
  have : (fun z : ℝ × RealFourSpace => (N' z.1).frame a z.2) = fun z => (N z.1).frame a z.2 := by
    funext z; rw [h]
  rw [this]; exact hN a

theorem contDiffOn_comp_one_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set RealFourSpace} {f : ℝ × RealFourSpace → F}
    (h : ContDiffOn ℝ ∞ f (univ ×ˢ U)) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => f (1 - z.1, z.2)) (univ ×ˢ U) := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × RealFourSpace => ((1 : ℝ) - z.1, z.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact h.comp hg.contDiffOn (fun z hz => ⟨mem_univ _, hz.2⟩)

def reverse (𝒟 : DeformationPath B) : DeformationPath B where
  metric t := 𝒟.metric (1 - t)
  coupling t := 𝒟.coupling (1 - t)
  perturbation t := 𝒟.perturbation (1 - t)
  referencePotential t := 𝒟.referencePotential (1 - t)
  isSmoothFamily_metric := isSmoothFamily_comp 𝒟.isSmoothFamily_metric _ (contDiff_const.sub contDiff_id)
  contDiff_coupling := 𝒟.contDiff_coupling.comp (contDiff_const.sub contDiff_id)
  contDiffOn_perturbation a := contDiffOn_comp_one_sub (f := fun z : ℝ × RealFourSpace => 𝒟.perturbation z.1 a z.2) (𝒟.contDiffOn_perturbation a)
  isSmoothSection_perturbation t := 𝒟.isSmoothSection_perturbation (1 - t)
  adjointAction_perturbation_eq t := 𝒟.adjointAction_perturbation_eq (1 - t)
  contDiffOn_referencePotential a := contDiffOn_comp_one_sub (f := fun z : ℝ × RealFourSpace => 𝒟.referencePotential z.1 a z.2) (𝒟.contDiffOn_referencePotential a)
  isConnection_referencePotential t := 𝒟.isConnection_referencePotential (1 - t)
end

theorem fieldStrength_congr_of_eventuallyEq {r s : ℕ} {e : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A =ᶠ[𝓝 x] A') :
    fieldStrength e A x = fieldStrength e A' x := by
  have hx : A x = A' x := h.self_of_nhds
  have hd : ∀ i j, e.directionalDeriv i (fun y => A y j) x = e.directionalDeriv i (fun y => A' y j) x := fun i j =>
    Frame.directionalDeriv_congr (h.mono fun y hy => by simp [hy]) i
  simp only [fieldStrength, hd, hx]

theorem cotangentTensorMap_restrict_congr {r s s' : ℕ} (σ : Fin s' → Fin s) {w w' : CotangentTensor (InfinitesimalGaugeAlgebra r s)}
    (h : ∀ j α, w j (Sum.map id σ α) = w' j (Sum.map id σ α)) :
    pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) w = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict σ) w' := by
  have hj : ∀ j, InfinitesimalGaugeAlgebra.restrict σ (w j) = InfinitesimalGaugeAlgebra.restrict σ (w' j) := fun j => by
    ext α; simp only [InfinitesimalGaugeAlgebra.restrict, piLpCLM_apply, piLpProj_apply]; exact h j α
  ext i α
  simp only [pullbackTensorMap, piLpCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    piLpProj_apply, hj]

theorem selfDualPart_eq_zero_of_forall_eq_zero {r s : ℕ} {F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))} {α : GaugeAlgebraBasisIndex r s} (h : ∀ i j, F i j α = 0) (m : Fin 3) :
    selfDualComponents _ F m α = 0 := by
  fin_cases m <;> simp [selfDualComponents, cotangentTensorEntry, piLpCLM_apply, piLpProj_apply, h]

def jointCouplings (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ) (γ : ℝ → ℝ) (t : ℝ) : GaugeFactor 2 3 → ℝ :=
  Sum.elim (fun i => c₁ (γ t) (.inl i)) ![c₁ (γ t) (.inr 0), c₁ (γ t) (.inr 1), c₂ (γ t) (.inr 1)]

theorem contDiff_jointCouplings {c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ} {γ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂)
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (jointCouplings c₁ c₂ γ) := by
  rw [contDiff_pi]
  rintro (i | b)
  · exact (contDiff_pi.1 h₁ (.inl i)).comp hγ
  · fin_cases b
    · exact (contDiff_pi.1 h₁ (.inr 0)).comp hγ
    · exact (contDiff_pi.1 h₁ (.inr 1)).comp hγ
    · exact (contDiff_pi.1 h₂ (.inr 1)).comp hγ

theorem jointCouplings_pos {c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ} {γ : ℝ → ℝ} (h : ∀ s f, 0 < c₁ s f ∧ 0 < c₂ s f) (t : ℝ)
    (f : GaugeFactor 2 3) : 0 < jointCouplings c₁ c₂ γ t f := by
  rcases f with i | b
  · exact (h _ _).1
  · fin_cases b
    · exact (h _ _).1
    · exact (h _ _).1
    · exact (h _ _).2

theorem jointCouplings_comp_inclusion_zero_one (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    jointCouplings c₁ c₂ γ t ∘ GaugeFactor.inclusion (![0, 1] : Fin 2 → Fin 3) = c₁ (γ t) := by
  funext f
  rcases f with i | b
  · rfl
  · fin_cases b <;> rfl

theorem jointCouplings_comp_inclusion_zero_two {c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ} (γ : ℝ → ℝ) (h : ∀ s f, f ≠ .inr 1 → c₂ s f = c₁ s f) (t : ℝ) :
    jointCouplings c₁ c₂ γ t ∘ GaugeFactor.inclusion (![0, 2] : Fin 2 → Fin 3) = c₂ (γ t) := by
  funext f
  rcases f with i | b
  · exact (h _ _ (by simp)).symm
  · fin_cases b
    · exact (h _ _ (by decide)).symm
    · rfl

end CouplingPathFamily
end MonopoleEquations

namespace MonopoleEquations
open CouplingPathFamily

theorem jointDeformationPath [Fact JointRepresentationAlgebraThreeBlock] [Fact ExistsSmoothFamilyConcat] [Fact MetricJoinedToUnitCurvature] [Fact ExistsDeformationPath] [Fact BundlesRestrictAndExtend]
    [Fact SolutionsRestrictToSubrepresentation] [Fact FlatPhaseFactorsOnSphere] [Fact ConstantCurvatureModels] : ExistsInterpolationPath := by
  intro X _ _ _ _ _ _ _ 𝒜 hT B₁ B₂ M₁ M₂ c₁ c₂ hS B hB A₁ hA₁
  obtain ⟨ι₁, ρ₁, ι₂, ρ₂, ι', ρ', hJ, -⟩ := (@Fact.out JointRepresentationAlgebraThreeBlock _)
  have hvJ : bifundamentalTwoDoubletRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.1
  have hv1 : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := hJ.isQuaternionicUnitary.2.1
  have hsub := hJ.isSubrepresentation_first
  have hRB := @Fact.out BundlesRestrictAndExtend _
  unfold BundlesRestrictAndExtend at hRB
  have hlift := ((hRB hvJ hv1 hsub).2.2 B B₁ hB).2.1
  choose N' hN'e using fun s => hlift (M₁ s)
  have hN' : CompatibleMetric.IsSmoothFamily N' := isSmoothFamily_of_frame_eq (N := M₁) hS.metric_smoothPath fun t => (hN'e t).symm
  obtain ⟨N, hN, hN0, -, hN1⟩ := (@Fact.out MetricJoinedToUnitCurvature _) (N' 0) hvJ hT
  have hNr : CompatibleMetric.IsSmoothFamily (fun τ => N (1 - τ)) := isSmoothFamily_comp hN _ (contDiff_const.sub contDiff_id)
  obtain ⟨L, β, hL, hβ, hβ02, hβ0, hβ1, hβm, hβmid, hLl, hLr⟩ :=
    (@Fact.out ExistsSmoothFamilyConcat _) (fun τ => N (1 - τ)) N' hNr hN'
      (fun a => by simpa using hN0 0 le_rfl a)
  have hL1 : L 1 = N' 1 := by
    rw [hLr 1 (by norm_num), hβ1 1 le_rfl]; norm_num
  have hL0 : L 0 = N 1 := by
    rw [hLl 0 (by norm_num), hβ0 0 le_rfl]; norm_num
  have hRS := @Fact.out SolutionsRestrictToSubrepresentation _
  unfold SolutionsRestrictToSubrepresentation at hRS
  obtain ⟨A, hA, hAres⟩ := ((hRS hvJ hv1 hsub) (N' 1) (M₁ 1) hB (hN'e 1)).2.1 A₁ hA₁
  have hFl := @Fact.out FlatPhaseFactorsOnSphere _
  unfold FlatPhaseFactorsOnSphere at hFl
  obtain ⟨A₂, hA₂, hA₂eq, hA₂F⟩ := (hFl (N' 1) ({2} : Set (Fin 3)) hvJ hT hA).1
  have hγ : ContDiff ℝ ∞ (fun τ => β τ - 1) := hβ.sub contDiff_const
  have hPE := @Fact.out ExistsDeformationPath _
  unfold ExistsDeformationPath at hPE
  obtain ⟨𝒟', hM', hc', hη', hA0, -⟩ := (hPE (fun t => L (1 - t))
    (fun t => jointCouplings c₁ c₂ (fun τ => β τ - 1) (1 - t)) hvJ (isSmoothFamily_comp hL _ (contDiff_const.sub contDiff_id))
    ((contDiff_jointCouplings hS.contDiff_firstCoupling hS.contDiff_secondCoupling hγ).comp (contDiff_const.sub contDiff_id))).1 A₂
    (by simp only [sub_zero]; rw [hL1]; exact hA₂)
  have hDM : ∀ t, (reverse 𝒟').metric t = L t := fun t => by
    show 𝒟'.metric (1 - t) = L t; rw [hM']; simp
  have hDc : ∀ t, (reverse 𝒟').coupling t = jointCouplings c₁ c₂ (fun τ => β τ - 1) t := fun t => by
    show 𝒟'.coupling (1 - t) = _; rw [hc']; simp
  refine ⟨reverse 𝒟', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · funext t; show 𝒟'.perturbation (1 - t) = 0; rw [hη']; rfl
  · intro t f; rw [hDc]; exact jointCouplings_pos hS.coupling_pos t f
  · intro a x hx
    rw [hDM, hL0]
    have := ((@Fact.out ConstantCurvatureModels _).curvatures_of_hasConstSectionalCurvature (hN1 a) x hx).1
    rw [this]; norm_num
  · intro t ht
    have h35 : (3 / 5 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by constructor <;> norm_num
    have hb1 : 1 ≤ β t := by rw [← hβmid _ h35]; exact hβm ht.1
    refine ⟨β t - 1, ⟨by linarith, by linarith [(hβ02 t).2]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hDM, hLr t (by linarith [ht.1]), hN'e]
    · rw [hDc]; exact jointCouplings_comp_inclusion_zero_one c₁ c₂ _ t
    · rw [hDc]; exact jointCouplings_comp_inclusion_zero_two _ hS.secondCoupling_eq_of_ne t
    · intro h; rw [h, hβmid _ h35]; norm_num
    · intro h; rw [h, hβ1 1 le_rfl]; norm_num
  · intro a x hx
    have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
    have hev : 𝒟'.referencePotential 0 a =ᶠ[𝓝 x] A₂ a := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) (hA0 a)
    have hA1 : (reverse 𝒟').referencePotential 1 a = 𝒟'.referencePotential 0 a := by show 𝒟'.referencePotential (1 - 1) a = _; rw [sub_self]
    rw [hA1]
    constructor
    · rw [← hAres a]
      show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict _) (𝒟'.referencePotential 0 a x) = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict _) (A a x)
      rw [hev.self_of_nhds]
      refine cotangentTensorMap_restrict_congr _ fun j α => hA₂eq a x j _ ?_
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      rcases α with i | c
      · simp
      · fin_cases c <;> simp
    · intro m
      rw [hDM, hL1]
      show selfDualComponents _ (fieldStrength _ _ x) m _ = 0
      rw [fieldStrength_congr_of_eventuallyEq hev]
      exact selfDualPart_eq_zero_of_forall_eq_zero (fun i j => hA₂F a x hx i j 2 rfl) m

instance instFactExistsInterpolationPath
    [Fact JointRepresentationAlgebraThreeBlock] [Fact ExistsSmoothFamilyConcat] [Fact MetricJoinedToUnitCurvature] [Fact ExistsDeformationPath] [Fact BundlesRestrictAndExtend]
    [Fact SolutionsRestrictToSubrepresentation] [Fact FlatPhaseFactorsOnSphere] [Fact ConstantCurvatureModels] : Fact ExistsInterpolationPath := ⟨jointDeformationPath⟩

end MonopoleEquations
