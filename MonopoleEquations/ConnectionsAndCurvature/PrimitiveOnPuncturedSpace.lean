import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.FrameClosedFormPrimitive
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace RadialHomotopyIntegral

def firstBasisVector : RealFourSpace := EuclideanSpace.single 0 1
def complClosedRayNeg : Set RealFourSpace := {x | x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 ∨ 0 < x 0}
def complClosedRayPos : Set RealFourSpace := {x | x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 ∨ x 0 < 0}

theorem continuous_coord (k : Fin 4) : Continuous fun x : RealFourSpace => x k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous

theorem isOpen_complClosedRayNeg : IsOpen complClosedRayNeg :=
  (isOpen_ne_fun (continuous_coord 1) continuous_const).union
    ((isOpen_ne_fun (continuous_coord 2) continuous_const).union
      ((isOpen_ne_fun (continuous_coord 3) continuous_const).union
        (isOpen_lt continuous_const (continuous_coord 0))))

theorem isOpen_complClosedRayPos : IsOpen complClosedRayPos :=
  (isOpen_ne_fun (continuous_coord 1) continuous_const).union
    ((isOpen_ne_fun (continuous_coord 2) continuous_const).union
      ((isOpen_ne_fun (continuous_coord 3) continuous_const).union
        (isOpen_lt (continuous_coord 0) continuous_const)))

theorem starConvex_complClosedRayNeg : StarConvex ℝ firstBasisVector complClosedRayNeg := by
  intro y hy s t hs ht hst
  by_cases h0 : t = 0
  · subst h0
    simp only [add_zero] at hst
    subst hst
    simp [complClosedRayNeg, firstBasisVector]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [complClosedRayNeg, Set.mem_ofPred_eq] at hy ⊢
    simp [firstBasisVector]
    rcases hy with h | h | h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr (Or.inl ⟨h0, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h⟩))
    · exact Or.inr (Or.inr (Or.inr (by positivity)))

theorem starConvex_complClosedRayPos : StarConvex ℝ (-firstBasisVector) complClosedRayPos := by
  intro y hy s t hs ht hst
  by_cases h0 : t = 0
  · subst h0
    simp only [add_zero] at hst
    subst hst
    simp [complClosedRayPos, firstBasisVector]
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    simp only [complClosedRayPos, Set.mem_ofPred_eq] at hy ⊢
    simp [firstBasisVector]
    rcases hy with h | h | h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr (Or.inl ⟨h0, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h0, h⟩))
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))

theorem ne_zero_of_mem_complClosedRayNeg {x : RealFourSpace} (hx : x ∈ complClosedRayNeg) : x ≠ 0 := by
  rintro rfl; simp [complClosedRayNeg] at hx
theorem ne_zero_of_mem_complClosedRayPos {x : RealFourSpace} (hx : x ∈ complClosedRayPos) : x ≠ 0 := by
  rintro rfl; simp [complClosedRayPos] at hx

theorem mem_complClosedRayNeg_or_mem_complClosedRayPos {x : RealFourSpace} (hx : x ≠ 0) : x ∈ complClosedRayNeg ∨ x ∈ complClosedRayPos := by
  by_contra h
  simp only [complClosedRayNeg, complClosedRayPos, Set.mem_ofPred_eq, not_or, not_lt, ne_eq, not_not] at h
  apply hx
  ext k
  fin_cases k <;> simp <;> linarith [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.2.2.2]

theorem mem_span_firstBasisVector_iff {x : RealFourSpace} : x ∈ (ℝ ∙ firstBasisVector) ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp [firstBasisVector]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x 0, ?_⟩
    ext k
    fin_cases k <;> simp [firstBasisVector, h1, h2, h3]

theorem compl_span_firstBasisVector_eq_inter : ((ℝ ∙ firstBasisVector : Submodule ℝ RealFourSpace) : Set RealFourSpace)ᶜ = complClosedRayNeg ∩ complClosedRayPos := by
  ext x
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_span_firstBasisVector_iff, Set.mem_inter_iff, complClosedRayNeg, complClosedRayPos,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    by_cases h1 : x 1 = 0
    · by_cases h2 : x 2 = 0
      · have h3 : x 3 ≠ 0 := fun h3 => h ⟨h1, h2, h3⟩
        exact ⟨Or.inr (Or.inr (Or.inl h3)), Or.inr (Or.inr (Or.inl h3))⟩
      · exact ⟨Or.inr (Or.inl h2), Or.inr (Or.inl h2)⟩
    · exact ⟨Or.inl h1, Or.inl h1⟩
  · rintro ⟨hp, hm⟩ ⟨h1, h2, h3⟩
    rcases hp with hp | hp | hp | hp
    · exact hp h1
    · exact hp h2
    · exact hp h3
    · rcases hm with hm | hm | hm | hm
      · exact hm h1
      · exact hm h2
      · exact hm h3
      · linarith

theorem one_lt_rank_quotient_span_firstBasisVector : 1 < Module.rank ℝ (RealFourSpace ⧸ (ℝ ∙ firstBasisVector)) := by
  have hb : firstBasisVector ≠ 0 := by
    intro h
    have := congrArg (fun y : RealFourSpace => y 0) h
    simp [firstBasisVector] at this
  have h1 := Submodule.finrank_quotient_add_finrank (ℝ ∙ firstBasisVector)
  rw [finrank_span_singleton hb, finrank_euclideanSpace_fin] at h1
  rw [← Module.finrank_eq_rank]
  have h3 : Module.finrank ℝ (RealFourSpace ⧸ (ℝ ∙ firstBasisVector)) = 3 := by omega
  rw [h3]
  norm_num

theorem isPreconnected_complClosedRayNeg_inter_complClosedRayPos : IsPreconnected (complClosedRayNeg ∩ complClosedRayPos) := by
  rw [← compl_span_firstBasisVector_eq_inter]
  exact (isConnected_compl_of_one_lt_codim one_lt_rank_quotient_span_firstBasisVector).isPreconnected

theorem exists_primitive_of_closed_on_compl_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {e : Frame} {a : RealFourSpace → CotangentTensor W} (he : e.IsSmoothOn {0}ᶜ)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hcl : ∀ x, x ≠ 0 → antisymmetrize W (covariantDeriv e (Connection.cotangentTensor 0 e) a x) = 0) :
    ∃ f : RealFourSpace → W, ContDiffOn ℝ ∞ f {0}ᶜ ∧ ∀ x, x ≠ 0 → covariantDeriv e 0 f x = a x := by
  have hVp : complClosedRayNeg ⊆ {0}ᶜ := fun x hx => ne_zero_of_mem_complClosedRayNeg hx
  have hVm : complClosedRayPos ⊆ {0}ᶜ := fun x hx => ne_zero_of_mem_complClosedRayPos hx
  obtain ⟨f₁, hf₁, hc₁⟩ := exists_covariantDeriv_eq_of_antisymmetrize_eq_zero (he.mono isOpen_complClosedRayNeg hVp) starConvex_complClosedRayNeg (ha.mono hVp)
    (fun x hx => hcl x (hVp hx))
  obtain ⟨f₂, hf₂, hc₂⟩ := exists_covariantDeriv_eq_of_antisymmetrize_eq_zero (he.mono isOpen_complClosedRayPos hVm) starConvex_complClosedRayPos (ha.mono hVm)
    (fun x hx => hcl x (hVm hx))
  have hS : IsOpen (complClosedRayNeg ∩ complClosedRayPos) := isOpen_complClosedRayNeg.inter isOpen_complClosedRayPos
  have hd₁ : DifferentiableOn ℝ f₁ (complClosedRayNeg ∩ complClosedRayPos) := (hf₁.differentiableOn (by simp)).mono
    Set.inter_subset_left
  have hd₂ : DifferentiableOn ℝ f₂ (complClosedRayNeg ∩ complClosedRayPos) := (hf₂.differentiableOn (by simp)).mono
    Set.inter_subset_right
  obtain ⟨C, hC⟩ := hS.exists_eq_add_of_fderiv_eq isPreconnected_complClosedRayNeg_inter_complClosedRayPos hd₁ hd₂ (by
    intro x hx
    have hx0 : x ∈ ({0}ᶜ : Set RealFourSpace) := hVp hx.1
    have h1 : ∀ i, e.directionalDeriv i f₁ x = e.directionalDeriv i f₂ x := fun i => by
      have h := congrArg (fun w : CotangentTensor W => w i) ((hc₁ x hx.1).trans (hc₂ x hx.2).symm)
      simpa [covariantDerivAlong] using h
    ext v
    rw [he.fderiv_eq_sum_directionalDeriv hx0 f₁ v, he.fderiv_eq_sum_directionalDeriv hx0 f₂ v]
    simp [h1])
  classical
  set f : RealFourSpace → W := fun x => if x ∈ complClosedRayNeg then f₁ x else f₂ x + C with hfdef
  have hfp : ∀ x ∈ complClosedRayNeg, f x = f₁ x := fun x hx => if_pos hx
  have hfm : ∀ x ∈ complClosedRayPos, f x = f₂ x + C := fun x hx => by
    by_cases h : x ∈ complClosedRayNeg
    · rw [hfp x h]; exact hC ⟨h, hx⟩
    · exact if_neg h
  have loc : ∀ x, x ≠ 0 → (ContDiffAt ℝ ∞ f x ∧ covariantDeriv e 0 f x = a x) := by
    intro x hx
    rcases mem_complClosedRayNeg_or_mem_complClosedRayPos hx with h | h
    · have heq : f₁ =ᶠ[𝓝 x] f := Filter.eventually_of_mem (isOpen_complClosedRayNeg.mem_nhds h)
        fun y hy => (hfp y hy).symm
      refine ⟨(hf₁.contDiffAt (isOpen_complClosedRayNeg.mem_nhds h)).congr_of_eventuallyEq heq.symm, ?_⟩
      rw [← (covariantDeriv_congr heq).eq_of_nhds]; exact hc₁ x h
    · have heq : (fun y => f₂ y + C) =ᶠ[𝓝 x] f := Filter.eventually_of_mem
        (isOpen_complClosedRayPos.mem_nhds h) fun y hy => (hfm y hy).symm
      refine ⟨((hf₂.add contDiffOn_const).contDiffAt (isOpen_complClosedRayPos.mem_nhds h)).congr_of_eventuallyEq
        heq.symm, ?_⟩
      rw [← (covariantDeriv_congr heq).eq_of_nhds, ← hc₂ x h]
      ext i
      simp [covariantDerivAlong, Frame.directionalDeriv, fderiv_add_const]
  exact ⟨f, fun x hx => (loc x hx).1.contDiffWithinAt, fun x hx => (loc x hx).2⟩

end RadialHomotopyIntegral
open RadialHomotopyIntegral

theorem closedFormsExact : ClosedFormsExact where
  exact_oneForm_of_starConvex := fun he hz ha hcl => exists_covariantDeriv_eq_of_antisymmetrize_eq_zero he hz ha hcl
  exact_twoForm_of_starConvex := fun he hz hB hsk hcl => exists_antisymmetrize_covariantDeriv_eq_of_cyclic_sum he hz hB hsk hcl
  exact_oneForm_of_punctured := fun he ha hcl => exists_primitive_of_closed_on_compl_zero he ha hcl

instance instFactClosedFormsExact : Fact ClosedFormsExact := ⟨closedFormsExact⟩

end MonopoleEquations
