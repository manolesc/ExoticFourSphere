import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Topology
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open ModelDeformationComplex ModelDeformationComplex.CouplingPath

namespace ConstantParameterPath

def constantPath (τ : ℝ) (y : Fin 4 → ℝ) : PlanarFieldEquations.ParameterPath := ⟨τ, y, y⟩

theorem constantPath_tauAt (τ : ℝ) (y : Fin 4 → ℝ) : (constantPath τ y).tauAt 1 = τ := by
  simp [constantPath, PlanarFieldEquations.ParameterPath.tauAt, Real.smoothTransition.one]

theorem constantPath_yAt (τ : ℝ) (y : Fin 4 → ℝ) (s : ℝ) : (constantPath τ y).exponentsAt s = y := by
  simp [constantPath, PlanarFieldEquations.ParameterPath.exponentsAt]

theorem constantPath_isAdmissible {τ : ℝ} {y : Fin 4 → ℝ} (h : AdmissibleExponentsAt τ y) : (constantPath τ y).IsAdmissible := by
  refine ⟨fun s => ?_, fun i _ s n _ => rfl⟩
  rw [constantPath_yAt]
  have hb0 := Real.smoothTransition.nonneg s
  have hb1 := Real.smoothTransition.le_one s
  have hm := h.mem_unitInterval
  have hτ : (constantPath τ y).tauAt s = τ * Real.smoothTransition s := rfl
  have hle : coneExponent ((constantPath τ y).tauAt s) ≤ coneExponent τ := by
    rw [hτ]; unfold coneExponent; nlinarith [hm.1, hm.2]
  refine ⟨?_, fun n s' hs => ?_, h.root_exponents_separated⟩
  · rw [hτ]; exact ⟨mul_nonneg hm.1 hb0, by nlinarith [hm.1, hm.2]⟩
  · obtain ⟨a, b, c, d⟩ := h.spinor_exponents_separated n s' hs
    exact ⟨le_trans (by linarith) a, le_trans (by linarith) b, le_trans (by linarith) c, le_trans (by linarith) d⟩

theorem exists_norm_lt_of_ae {n : ℕ} {P : RealCoordinateSpace n → Prop} (h : ∀ᵐ l : RealCoordinateSpace n, P l) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : RealCoordinateSpace n, ‖l‖ < ε ∧ P l := by
  have hb : volume (Metric.ball (0 : RealCoordinateSpace n) ε) ≠ 0 := (Metric.measure_ball_pos volume 0 hε).ne'
  obtain ⟨l, hl, hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hb (ae_restrict_of_ae h)
  exact ⟨l, by simpa using hl, hP⟩

theorem exists_fin_family_of_finite_union {X ι : Type} (T : Finset ι) (n : ι → ℕ) (f : (y : ι) → Fin (n y) → X) (P : X → Prop)
    (hP : ∀ y ∈ T, ∀ i, P (f y i)) :
    ∃ (N : ℕ) (e : Fin N → X), (∀ j, P (e j)) ∧ ∀ y ∈ T, ∀ i, ∃ j, e j = f y i := by
  classical
  let S : Finset X := T.biUnion fun y => Finset.univ.image (f y)
  refine ⟨S.card, fun j => (S.equivFin.symm j).1, fun j => ?_, fun y hy i => ?_⟩
  · have hm := (S.equivFin.symm j).2
    obtain ⟨y, hy, hm'⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm'
    show P (S.equivFin.symm j).1
    rw [← hi]; exact hP y hy i
  · have hm : f y i ∈ S := Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact ⟨S.equivFin ⟨f y i, hm⟩, by simp⟩

variable {t₀ t' : ℝ}

theorem finiteRegularSolutionList_constantPath_iff {τ : ℝ} {y : Fin 4 → ℝ} {R₁ : ℝ} {e : ℂ → BoundedPolynomialMap} {m : ℕ} {c : Fin m → ℂ → FieldSpace} :
    FiniteRegularSolutionList t₀ t' ((⟨t₀, t', constantPath τ y⟩ : CouplingPath).weightParameter 1) ((⟨t₀, t', constantPath τ y⟩ : CouplingPath).torusParameter 1) R₁ e m c ↔
      FiniteRegularSolutionList t₀ t' τ y R₁ e m c := by
  rw [show (⟨t₀, t', constantPath τ y⟩ : CouplingPath).weightParameter 1 = τ from constantPath_tauAt τ y,
    show (⟨t₀, t', constantPath τ y⟩ : CouplingPath).torusParameter 1 = y from constantPath_yAt τ y 1]

end ConstantParameterPath
open ConstantParameterPath

theorem modTwoSolutionCountInvariant_of_degreeConstant [Fact DegreeConstantAlongPath] [Fact AePerturbationPathRegular] : ModTwoSolutionCountInvariant := by
  intro t₀ t' ht0 ht'
  obtain ⟨R₀d, -, HD⟩ := (Fact.out : DegreeConstantAlongPath) t₀ t'
  obtain ⟨R₀g, -, HG⟩ := (Fact.out : AePerturbationPathRegular) t₀ t'
  choose d hd using HD
  classical
  have ok : ∀ τ y, AdmissibleExponentsAt τ y → (⟨t₀, t', constantPath τ y⟩ : CouplingPath).IsAdmissible := fun τ y h => ⟨ht0, ht', constantPath_isAdmissible h⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have U : ∀ (D₁ : CouplingPath) (h₁ : D₁.IsAdmissible) (a₁ : D₁.firstCoupling = t₀) (b₁ : D₁.secondCoupling = t') (D₂ : CouplingPath) (h₂ : D₂.IsAdmissible)
      (a₂ : D₂.firstCoupling = t₀) (b₂ : D₂.secondCoupling = t') (s₁ s₂ : ℝ), s₁ ∈ Icc (0 : ℝ) 1 → s₂ ∈ Icc (0 : ℝ) 1 →
      D₁.weightParameter s₁ = D₂.weightParameter s₂ → D₁.torusParameter s₁ = D₂.torusParameter s₂ → d D₁ h₁ a₁ b₁ s₁ = d D₂ h₂ a₂ b₂ s₂ := by
    intro D₁ h₁ a₁ b₁ D₂ h₂ a₂ b₂ s₁ s₂ hs₁ hs₂ hτ hy
    obtain ⟨n₀, e₀, hpe, hgen⟩ := HG D₁ h₁ a₁ b₁ s₁ hs₁ (max R₀d R₀g) (le_max_right _ _)
    obtain ⟨ε₃, hε₃, hae⟩ := hgen n₀ e₀ hpe (fun i => ⟨i, rfl⟩)
    obtain ⟨ε₁, hε₁, H₁⟩ := (hd D₁ h₁ a₁ b₁).2 s₁ hs₁ (max R₀d R₀g) (le_max_left _ _) _ n₀ e₀ hpe
    obtain ⟨ε₂, hε₂, H₂⟩ := (hd D₂ h₂ a₂ b₂).2 s₂ hs₂ (max R₀d R₀g) (le_max_left _ _) _ n₀ e₀ hpe
    obtain ⟨l, hl, hP⟩ := exists_norm_lt_of_ae hae (lt_min hε₁ (lt_min hε₂ hε₃))
    obtain ⟨m, c, hfr⟩ := hP (lt_of_lt_of_le hl ((min_le_right _ _).trans (min_le_right _ _)))
    rw [H₁ l (lt_of_lt_of_le hl (min_le_left _ _)) m c hfr,
      H₂ l (lt_of_lt_of_le hl ((min_le_right _ _).trans (min_le_left _ _))) m c (by rw [← hτ, ← hy]; exact hfr)]
  let par : ℝ → (Fin 4 → ℝ) → ZMod 2 := fun τ y =>
    if h : AdmissibleExponentsAt τ y then d ⟨t₀, t', constantPath τ y⟩ (ok τ y h) rfl rfl 1 else 0
  refine ⟨par, max R₀d R₀g, ?_, ?_, ?_⟩
  · intro p hp
    have hP : (⟨t₀, t', p⟩ : CouplingPath).IsAdmissible := ⟨ht0, ht', hp⟩
    have g0 := hp.admissibleAt 0
    have g1 := hp.admissibleAt 1
    simp only [par, dif_pos g0, dif_pos g1]
    calc _ = d ⟨t₀, t', p⟩ hP rfl rfl 0 :=
        U ⟨t₀, t', constantPath (p.tauAt 0) (p.exponentsAt 0)⟩ (ok _ _ g0) rfl rfl ⟨t₀, t', p⟩ hP rfl rfl 1 0 i1 i0 (constantPath_tauAt _ _) (constantPath_yAt _ _ 1)
      _ = d ⟨t₀, t', p⟩ hP rfl rfl 1 := (hd _ hP rfl rfl).1
      _ = _ :=
        U ⟨t₀, t', p⟩ hP rfl rfl ⟨t₀, t', constantPath (p.tauAt 1) (p.exponentsAt 1)⟩ (ok _ _ g1) rfl rfl 1 1 i1 i1 (constantPath_tauAt _ _).symm (constantPath_yAt _ _ 1).symm
  · intro τ y hg R₁ hR₁ R₂ N e hpe
    simp only [par, dif_pos hg]
    obtain ⟨ε, hε, H⟩ := (hd _ (ok τ y hg) rfl rfl).2 1 i1 R₁ ((le_max_left _ _).trans hR₁) R₂ N e hpe
    exact ⟨ε, hε, fun l hl m c hfr => H l hl m c (finiteRegularSolutionList_constantPath_iff.2 hfr)⟩
  · intro τ T hT R₁ hR₁
    have H : ∀ y, ∃ (n₀ : ℕ) (e₀ : Fin n₀ → ℂ → BoundedPolynomialMap), AdmissibleExponentsAt τ y →
        (∀ j, AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) (e₀ j)) ∧ ∀ (n : ℕ) (e : Fin n → ℂ → BoundedPolynomialMap),
          (∀ j, AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) (e j)) → (∀ i, ∃ j, e j = e₀ i) →
          ∃ ε > 0, ∀ᵐ l : RealCoordinateSpace n, ‖l‖ < ε → ∃ m c, FiniteRegularSolutionList t₀ t' τ y R₁ (linearCombination l e) m c := by
      intro y
      by_cases hg : AdmissibleExponentsAt τ y
      · obtain ⟨n₀, e₀, h1, h2⟩ := HG _ (ok τ y hg) rfl rfl 1 i1 R₁ ((le_max_right _ _).trans hR₁)
        refine ⟨n₀, e₀, fun _ => ⟨h1, fun n e he hi => ?_⟩⟩
        obtain ⟨ε, hε, hae⟩ := h2 n e he hi
        refine ⟨ε, hε, hae.mono fun l hl h => ?_⟩
        obtain ⟨m, c, hc⟩ := hl h
        exact ⟨m, c, finiteRegularSolutionList_constantPath_iff.1 hc⟩
      · exact ⟨0, Fin.elim0, fun h => absurd h hg⟩
    choose n f hf using H
    obtain ⟨N, e, hpe, hinc⟩ := exists_fin_family_of_finite_union T n f (fun x => AdmissiblePerturbation R₁ (R₁ + 1) (-Real.pi) x)
      (fun y hy i => ((hf y) (hT y hy)).1 i)
    refine ⟨R₁ + 1, N, e, hpe, fun ε hε => ?_⟩
    have hy : ∀ y ∈ T, ∃ ε' > 0, ∀ᵐ l : RealCoordinateSpace N, ‖l‖ < ε' → ∃ m c, FiniteRegularSolutionList t₀ t' τ y R₁ (linearCombination l e) m c :=
      fun y hy => (hf y (hT y hy)).2 N e hpe (hinc y hy)
    choose! ε' hε' hae using hy
    let F : Finset ℝ := insert ε (T.image ε')
    have hF : F.Nonempty := Finset.insert_nonempty _ _
    have hδ : 0 < F.min' hF := by
      have hm := F.min'_mem hF
      rcases Finset.mem_insert.1 hm with h | h
      · rw [h]; exact hε
      · obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 h
        rw [← hy']; exact hε' y hy
    have hδε : F.min' hF ≤ ε := F.min'_le _ (Finset.mem_insert_self _ _)
    have hδy : ∀ y ∈ T, F.min' hF ≤ ε' y := fun y hy =>
      F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
    obtain ⟨l, hl, hP⟩ := exists_norm_lt_of_ae ((Filter.eventually_all_finset T).2 hae) hδ
    exact ⟨l, lt_of_lt_of_le hl hδε, fun y hy => hP y hy (lt_of_lt_of_le hl (hδy y hy))⟩

instance instFactModTwoSolutionCountInvariant [Fact DegreeConstantAlongPath] [Fact AePerturbationPathRegular] : Fact ModTwoSolutionCountInvariant :=
  ⟨modTwoSolutionCountInvariant_of_degreeConstant⟩
end MonopoleEquations
