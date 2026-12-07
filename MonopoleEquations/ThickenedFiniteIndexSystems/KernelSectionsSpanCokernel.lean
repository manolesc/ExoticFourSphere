import MonopoleEquations.ThickenedFiniteIndexSystems.LocalSpanningKernelSections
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

theorem exists_equivariantKernelSections_surjective [Fact ExistsKernelSectionThrough] [Fact ThickeningIsAdmissible] [Fact OrbitDirectionsEquivariant] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (Θ : EquivariantKernelBundle X Y G Λ H) {r : ℕ} (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hA : 𝒢.AdmitsCutoffPerturbation) (a : ℝ) (hK : IsCompact (𝒢.orbitZeroSetOn {a}))
    (h0 : ∀ x, (a, x) ∈ 𝒢.zeroSet → (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).domain) :
    ∃ (M : ℕ) (τ : Fin M → ℝ → X → Λ) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ Θ.domain ∧ 𝒢.zeroSetOn {a} ⊆ O ∧
      (∀ i, Θ.IsEquivariantKernelSection 𝒢 O (τ i)) ∧ ∀ x, (a, x) ∈ 𝒢.zeroSet → ∀ y, ∃ (v : X) (l : RealCoordinateSpace M),
        𝒢.linearizedEquation a x v - ∑ i, l i • Θ.perturbation a x (τ i a x) = y := by
  have hWV := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hV).1
  obtain ⟨K, hKc, hKsub, hKorb⟩ :=
    (((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hWV {a} isCompact_singleton).1).1 hK
  choose m τ Oz V hOz hOzΘ hZOz hPz hVo hzV hsp using exists_local_spanning_kernelSections 𝒢 hV Θ hΘ hA a h0
  obtain ⟨t, -, hKt⟩ := hKc.elim_nhds_subcover (fun z => Prod.snd ⁻¹' V z)
    (fun z hz => ((hVo z).preimage continuous_snd).mem_nhds (hzV z (hKsub hz)))
  let ι := Σ z : t, Fin (m z.1)
  let e := Fintype.equivFin ι
  set O := Θ.domain ∩ ⋂ z ∈ t, Oz z with hO
  have hOp : 𝒢.IsOpenInvariant O := by
    refine ⟨hΘ.isOpen_domain.inter (isOpen_biInter_finset fun z _ => (hOz z).1), ?_⟩
    rintro s x g ⟨h1, h2⟩
    refine ⟨hΘ.action_mem_domain s x g h1, mem_iInter₂.2 fun z hz => (hOz z).2 s x g (mem_iInter₂.1 h2 z hz)⟩
  have hZO : 𝒢.zeroSetOn {a} ⊆ O := by
    rintro ⟨s, x⟩ ⟨hZ, hs⟩
    simp only [mem_singleton_iff] at hs
    subst hs
    have hΘx : (s, x) ∈ Θ.domain := (h0 x hZ).1
    exact ⟨hΘx, mem_iInter₂.2 fun z _ => hZOz z ⟨hZ, hΘx⟩⟩
  have hP : ∀ k, Θ.IsEquivariantKernelSection 𝒢 O (τ (e.symm k).1.1 (e.symm k).2) := fun k =>
    isEquivariantKernelSection_of_subset (hPz _ _) hOp (fun w hw => mem_iInter₂.1 hw.2 _ (e.symm k).1.2)
  refine ⟨Fintype.card ι, fun k => τ (e.symm k).1.1 (e.symm k).2, O, hOp, inter_subset_left, hZO, hP, ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ := hKorb (a, x) ⟨hx, mem_singleton a⟩
  have hg' : (a, 𝒢.action a g x) ∈ K := hg
  have hZ' : (a, 𝒢.action a g x) ∈ 𝒢.zeroSet := (hKsub hg').1
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hKt hg')
  have h1 := hsp z _ hxz hZ'
  have h2 : (𝒢.linearizedEquation a (𝒢.action a g x)).range ⊔ Submodule.span ℝ (Set.range fun k : Fin (Fintype.card ι) =>
      Θ.perturbation a (𝒢.action a g x) (τ (e.symm k).1.1 (e.symm k).2 a (𝒢.action a g x))) = ⊤ := by
    refine eq_top_iff.2 (le_trans (eq_top_iff.1 h1) (sup_le_sup_left (Submodule.span_mono ?_) _))
    rintro _ ⟨j, rfl⟩
    exact ⟨e ⟨⟨z, hzt⟩, j⟩, by beta_reduce; rw [e.symm_apply_apply]⟩
  have h3 := forall_exists_sub_sum_eq_action 𝒢 hV Θ hΘ hP inter_subset_left (hZO ⟨hZ', mem_singleton a⟩) g⁻¹
    ((exists_sub_sum_eq_iff_range_sup_span_eq_top _ _).2 h2)
  have hx' : 𝒢.action a g⁻¹ (𝒢.action a g x) = x := by
    rw [← hV.act_mul, inv_mul_cancel, hV.act_one]
  rw [hx'] at h3
  exact h3

end KernelSectionSpanning
open KernelSectionSpanning

theorem kernelSectionsSpanCokernel_holds [Fact ExistsKernelSectionThrough] [Fact ThickeningIsAdmissible] [Fact OrbitDirectionsEquivariant] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] :
    KernelSectionsSpanCokernel := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hV Λ H _ _ _ _ _ _ Θ r hΘ hA a hK h0
  exact exists_equivariantKernelSections_surjective 𝒢 hV Θ hΘ hA a hK h0

instance instFactKernelSectionsSpanCokernel
    [Fact ExistsKernelSectionThrough] [Fact ThickeningIsAdmissible] [Fact OrbitDirectionsEquivariant] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] : Fact KernelSectionsSpanCokernel :=
  ⟨kernelSectionsSpanCokernel_holds⟩

end MonopoleEquations
