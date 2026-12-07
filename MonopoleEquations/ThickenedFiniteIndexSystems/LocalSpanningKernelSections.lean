import MonopoleEquations.ThickenedFiniteIndexSystems.KernelSectionAugmentedOperator
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelSectionSpanning
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]

theorem range_sup_span_perturbation_eq_top [Fact ThickeningIsAdmissible] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (Θ : EquivariantKernelBundle X Y G Λ H) {r : ℕ}
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {a : ℝ} {x₀ : X} (hw : (a, x₀, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) {m : ℕ}
    (ξ : Fin m → Λ) (hξ : ∀ η, Θ.kernelOperator a x₀ η = 0 → η ∈ Submodule.span ℝ (Set.range ξ)) :
    (𝒢.linearizedEquation a x₀).range ⊔ Submodule.span ℝ (Set.range fun j => Θ.perturbation a x₀ (ξ j)) = ⊤ := by
  have hΘx : (a, x₀) ∈ Θ.domain := hw.1
  have hsurj : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation a (x₀, 0)) := hw.2.2
  have hDF := (((Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 hV Λ H Θ r hΘ).2.2.2 a x₀ hΘx).2
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨⟨v, η⟩, hvη⟩ := hsurj (y, 0)
  rw [hDF] at hvη
  have h1 : 𝒢.linearizedEquation a x₀ v - Θ.perturbation a x₀ η = y := congrArg Prod.fst hvη
  have h2 : Θ.kernelOperator a x₀ η = 0 := congrArg Prod.snd hvη
  have hη : Θ.perturbation a x₀ η ∈ Submodule.span ℝ (Set.range fun j => Θ.perturbation a x₀ (ξ j)) := by
    have := Submodule.mem_map_of_mem (f := (Θ.perturbation a x₀ : Λ →ₗ[ℝ] Y)) (hξ η h2)
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  rw [← h1]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right hη)

theorem exists_local_spanning_kernelSections [Fact ExistsKernelSectionThrough] [Fact ThickeningIsAdmissible] [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible)
    (Θ : EquivariantKernelBundle X Y G Λ H) {r : ℕ} (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hA : 𝒢.AdmitsCutoffPerturbation) (a : ℝ)
    (h0 : ∀ x, (a, x) ∈ 𝒢.zeroSet → (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) (z : ℝ × X) :
    ∃ (m : ℕ) (τ : Fin m → ℝ → X → Λ) (O : Set (ℝ × X)) (V : Set X), 𝒢.IsOpenInvariant O ∧ O ⊆ Θ.domain ∧
      𝒢.zeroSet ∩ Θ.domain ⊆ O ∧ (∀ j, Θ.IsEquivariantKernelSection 𝒢 O (τ j)) ∧ IsOpen V ∧ (z ∈ 𝒢.zeroSetOn {a} → z.2 ∈ V) ∧
      ∀ x ∈ V, (a, x) ∈ 𝒢.zeroSet →
        (𝒢.linearizedEquation a x).range ⊔ Submodule.span ℝ (Set.range fun j => Θ.perturbation a x (τ j a x)) = ⊤ := by
  have hOpΘ : 𝒢.IsOpenInvariant Θ.domain := ⟨hΘ.isOpen_domain, hΘ.action_mem_domain⟩
  by_cases hz : z ∈ 𝒢.zeroSetOn {a}
  swap
  · exact ⟨0, fun j => j.elim0, Θ.domain, ∅, hOpΘ, subset_rfl, inter_subset_right, fun j => j.elim0,
      isOpen_empty, fun h => absurd h hz, fun x hx => absurd hx (by simp)⟩
  obtain ⟨t, x₀⟩ := z
  obtain ⟨hZ, ht⟩ := hz
  simp only [mem_singleton_iff] at ht
  subst ht
  have hw := h0 x₀ hZ
  have hΘx : (t, x₀) ∈ Θ.domain := hw.1
  have hΩ : (t, x₀) ∈ 𝒢.domain := hΘ.domain_subset hΘx
  haveI := (hΘ.surjective_kernelOperator_and_finrank_ker t x₀ hΘx).2.1
  set b := Module.finBasis ℝ (Θ.kernelOperator t x₀).ker
  have hb : ∀ j, Θ.kernelOperator t x₀ (b j : Λ) = 0 := fun j => by simpa using (b j).2
  have hc := fun j => (Fact.out : ExistsKernelSectionThrough) X Y L L' G 𝒢 hV Λ H Θ r hΘ hA (t, x₀) ⟨hZ, hΘx⟩ (b j) (hb j)
  choose τ Oj hP hZO hval using hc
  have hOj : ∀ j, (t, x₀) ∈ Oj j := fun j => hZO j ⟨hZ, hΘx⟩
  set O := Θ.domain ∩ ⋂ j, Oj j with hO
  have hOp : 𝒢.IsOpenInvariant O := by
    refine ⟨hΘ.isOpen_domain.inter (isOpen_iInter_of_finite fun j => (hP j).isOpenInvariant.1), ?_⟩
    rintro s x g ⟨h1, h2⟩
    exact ⟨hΘ.action_mem_domain s x g h1, mem_iInter.2 fun j => (hP j).isOpenInvariant.2 s x g (mem_iInter.1 h2 j)⟩
  have hξ : ∀ η, Θ.kernelOperator t x₀ η = 0 → η ∈ Submodule.span ℝ (Set.range fun j => (b j : Λ)) := by
    intro η hη
    have h1 : (⟨η, by simpa using hη⟩ : (Θ.kernelOperator t x₀).ker) ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    have := Submodule.mem_map_of_mem (f := (Θ.kernelOperator t x₀).ker.subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hsp0 := range_sup_span_perturbation_eq_top 𝒢 hV Θ hΘ hw (fun j => (b j : Λ)) hξ
  have hsp0' : (𝒢.linearizedEquation t x₀).range ⊔ Submodule.span ℝ (Set.range fun j => Θ.perturbation t x₀ (τ j t x₀)) = ⊤ := by
    simpa only [hval] using hsp0
  have hDc : ContinuousAt (fun x => 𝒢.linearizedEquation t x) x₀ := by
    have hT := ((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.1
    have h1 : ContinuousAt (fun x : X => 𝒢.deformationOperator t x) x₀ :=
      (hT.continuousAt (hV.isOpen_domain.mem_nhds hΩ)).comp (f := fun x : X => (t, x))
        (continuous_const.prodMk continuous_id).continuousAt
    have h2 := (continuousAt_const (y := ContinuousLinearMap.fst ℝ Y L')).clm_comp h1
    refine h2.congr (Eventually.of_forall fun x => ?_)
    ext v; simp [ParametrizedGaugeSystem.deformationOperator, ParametrizedGaugeSystem.linearizedEquation]
  have hwc : ∀ j, ContinuousAt (fun x => Θ.perturbation t x (τ j t x)) x₀ := by
    intro j
    have he : ContinuousAt (fun x : X => Θ.perturbation t x) x₀ :=
      (hΘ.contDiffOn_perturbation.continuousOn.continuousAt (hΘ.isOpen_domain.mem_nhds hΘx)).comp (f := fun x : X => (t, x))
        (continuous_const.prodMk continuous_id).continuousAt
    have hτ : ContinuousAt (fun x : X => τ j t x) x₀ :=
      ((hP j).contDiffOn.continuousOn.continuousAt ((hP j).isOpenInvariant.1.mem_nhds (hOj j))).comp
        (f := fun x : X => (t, x)) (continuous_const.prodMk continuous_id).continuousAt
    exact he.clm_apply hτ
  have hAc := continuousAt_augmentedOperator hDc hwc
  have hS : Function.Surjective (augmentedOperator (𝒢.linearizedEquation t x₀) fun j => Θ.perturbation t x₀ (τ j t x₀)) :=
    (augmentedOperator_surjective_iff _ _).2 ((exists_sub_sum_eq_iff_range_sup_span_eq_top _ _).2 hsp0')
  obtain ⟨V, hVs, hVo, hxV⟩ := eventually_nhds_iff.1 (hAc.eventually (SurjectiveThickeningExistence.eventually_surjective_nhds _ hS))
  refine ⟨_, τ, O, V, hOp, inter_subset_left, fun w hw => ⟨hw.2, mem_iInter.2 fun j => hZO j hw⟩,
    fun j => isEquivariantKernelSection_of_subset (hP j) hOp (fun w hw => mem_iInter.1 hw.2 j), hVo, fun _ => hxV, ?_⟩
  intro x hx _
  exact (exists_sub_sum_eq_iff_range_sup_span_eq_top _ _).1 ((augmentedOperator_surjective_iff _ _).1 (hVs x hx))

end KernelSectionSpanning
end MonopoleEquations
