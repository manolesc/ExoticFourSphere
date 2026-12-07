import MonopoleEquations.CuspNeckDensities.ThickPuncturedDiscChartData
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

def AdmissiblePair (P : LengthIndependentData) (b : ℝ) : Type := {i : ℝ × ℂ // (0 ≤ i.1 ∧ i.1 ≤ scaleOfModulus P.constants P.baseModulus ∧ i.1 * (P.constants.lengthOffset + b + 1) ≤ 1 / 2) ∧
  i.2 ∈ compactCentreSet P b}

def insertZeroCLM : ℝ × ℂ →L[ℝ] (ℝ × ℝ) × ℂ :=
  ((0 : ℝ × ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)

theorem exists_jetBoundedOn_of_hasUniformDerivBounds {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E} {g : ι → E → A} (h : HasUniformDerivBounds k S 1 g) :
    ∃ C, 0 ≤ C ∧ ∀ i, JetBoundedOn k C (S i) (g i) := by
  obtain ⟨h1, C, hC0, hC⟩ := h
  exact ⟨C, hC0, fun i x hx => ⟨h1 i x hx, fun j hj => by simpa using hC i x hx j hj⟩⟩

theorem jetBoundedOn_mono {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {C C' : ℝ} {S S' : Set E} {g : E → A} (h : JetBoundedOn k C S g) (hC : C ≤ C')
    (hS : S' ⊆ S) : JetBoundedOn k C' S' g := fun x hx => ⟨(h x (hS hx)).1, fun j hj => ((h x (hS hx)).2 j hj).trans hC⟩

theorem hasUniformDerivBounds_clm_add_const {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (hA : UniformDerivBoundsClosedUnderAlgebra) {k : ℕ} {S : ι → Set E}
    {G : ι → E → A} (h : HasUniformDerivBounds k S 1 G) (L : A →L[ℝ] B) (c : ι → B) (hc : ∃ C, ∀ i, ‖c i‖ ≤ C) :
    HasUniformDerivBounds k S 1 (fun i x => L (G i x) + c i) := by
  have h1 := (hA (ι := ι) (E := E) (A := A) (B := B) (D := ℝ) k S (fun _ => 1) (fun _ => 1)).2.2.2.2.2.2.2.2.2.1
    G L h
  obtain ⟨C, hC⟩ := hc
  have h2 := (hA (ι := ι) (E := E) (A := B) (B := ℝ) (D := ℝ) k S (fun _ => 1) (fun _ => 1)).1 c
    ⟨C, fun i => by simpa using hC i⟩ (fun _ => zero_le_one)
  exact ((hA (ι := ι) (E := E) (A := B) (B := ℝ) (D := ℝ) k S (fun _ => 1) (fun _ => 1)).2.2.2.2.2.2.2.1
    _ _ h1 h2).1

theorem hasUniformDerivBounds_congr {ι E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] {k : ℕ} {S : ι → Set E} {g g' : ι → E → A} (h : HasUniformDerivBounds k S 1 g) (e : g = g') :
    HasUniformDerivBounds k S 1 g' := by subst e; exact h

theorem exists_uniform_jetBoundedOn_rescaled_chart_functions (P : LengthIndependentData) (b : ℝ) (hA : UniformDerivBoundsClosedUnderAlgebra) (hC : UniformDerivBoundsClosedUnderComp) (r C₁ : ℝ) (hr : 0 < r) (htl : 0 ≤ scaleOfModulus P.constants P.baseModulus)
    (hq : ∀ q ∈ compactDomain P b, JetBoundedOn 15 C₁ ({q.1} ×ˢ ball 0 1) (fun p => chartParameters P (p.1, q.2 + r * p.2))) :
    ∃ C, 0 ≤ C ∧ ∀ t y₀, (0 ≤ t ∧ t ≤ scaleOfModulus P.constants P.baseModulus ∧ t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2) → y₀ ∈ compactCentreSet P b →
      JetBoundedOn 15 C (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball 0 1)
        (fun p : ℝ × ℂ => basePotentialConj P.constants ((t, p.1), y₀ + r * p.2) + 2 * Real.log r) ∧
      JetBoundedOn 15 C (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball 0 1)
        (fun p : ℝ × ℂ => ((Real.log ‖fibreFactorOfCentre P (y₀ + r * p.2)‖ - Real.log ‖fibreFactorOfCentre P y₀‖ : ℝ) : ℂ)) ∧
      JetBoundedOn 15 C (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball 0 1) (fun p : ℝ × ℂ => endDepthSumConj P.constants (y₀ + r * p.2)) ∧
      JetBoundedOn 15 C (Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball 0 1) (fun p : ℝ × ℂ => p.2) ∧
      JetBoundedOn 15 C (ball 0 1) (fun ξ : ℂ => Real.log (P.constants.lengthOffset + endDepthSumConj P.constants (y₀ + r * ξ)) -
        Real.log (P.constants.lengthOffset + endDepthSumConj P.constants y₀)) := by
  set S' : AdmissiblePair P b → Set ((ℝ × ℝ) × ℂ) := fun i => {p | p.1.1 = i.1.1 ∧ 0 ≤ p.1.2 ∧ p.1.2 ≤ scaleOfModulus P.constants P.baseModulus ∧
    p.2 ∈ ball (0 : ℂ) 1} with hS'
  set F : AdmissiblePair P b → (ℝ × ℝ) × ℂ → ℝ × ℝ × ℝ × ℝ := fun i p => chartParameters P (p.1, i.1.2 + r * p.2) with hFd
  have hF : HasUniformDerivBounds 15 S' 1 F := by
    have hK : ∀ i : AdmissiblePair P b, ∀ p ∈ S' i, ((i.1.1, p.1.2), i.1.2) ∈ compactDomain P b := fun i p hp =>
      ⟨⟨i.2.1.1, i.2.1.2.1, i.2.1.2.2, hp.2.1, hp.2.2.1⟩, i.2.2⟩
    have hmem : ∀ i : AdmissiblePair P b, ∀ p ∈ S' i, p ∈ ({((i.1.1, p.1.2), i.1.2).1} : Set (ℝ × ℝ)) ×ˢ ball (0 : ℂ) 1 :=
      fun i p hp => ⟨by simp only [mem_singleton_iff]; ext <;> simp [hp.1], hp.2.2.2⟩
    refine ⟨fun i p hp => (hq _ (hK i p hp) p (hmem i p hp)).1, max C₁ 0, le_max_right _ _, ?_⟩
    intro i p hp j hj
    have := (hq _ (hK i p hp) p (hmem i p hp)).2 j hj
    simp only [Pi.one_apply, mul_one]
    exact this.trans (le_max_left _ _)
  set S : AdmissiblePair P b → Set (ℝ × ℂ) := fun _ => Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball (0 : ℂ) 1 with hS
  set Am : AdmissiblePair P b → ℝ × ℂ → (ℝ × ℝ) × ℂ := fun i p => ((i.1.1, p.1), p.2) with hAmd
  have hAm : ∀ i p, HasFDerivAt (Am i) insertZeroCLM p := fun i p =>
    HasFDerivAt.prodMk (HasFDerivAt.prodMk (hasFDerivAt_const (i.1.1) p) hasFDerivAt_fst) hasFDerivAt_snd
  have hU14 : HasUniformDerivBounds 14 S 1 (fun i => fderiv ℝ (Am i)) := by
    refine hasUniformDerivBounds_congr ((hA (ι := AdmissiblePair P b) (E := ℝ × ℂ) (A := ℝ × ℂ →L[ℝ] (ℝ × ℝ) × ℂ) (B := ℝ) (D := ℝ) 14 S
      (fun _ => 1) (fun _ => 1)).1 (fun _ => insertZeroCLM) ⟨‖insertZeroCLM‖, fun _ => by simp⟩ (fun _ => zero_le_one)) ?_
    funext i p; exact (hAm i p).fderiv.symm
  have hG : HasUniformDerivBounds 15 S 1 (fun i => F i ∘ Am i) :=
    (hC (ι := AdmissiblePair P b) (E := ℝ × ℂ) (A := (ℝ × ℝ) × ℂ) (B := ℝ × ℝ × ℝ × ℝ) 14 S (fun _ => 1)).1 S' F Am hF
      (fun i p hp => ⟨rfl, hp.1.1, hp.1.2, hp.2⟩)
      (fun i x _ => Eventually.of_forall fun y =>
        (ContDiff.prodMk (ContDiff.prodMk (contDiff_const (c := i.1.1)) contDiff_fst) contDiff_snd).contDiffAt) hU14
  set G : AdmissiblePair P b → ℝ × ℂ → ℝ × ℝ × ℝ × ℝ := fun i => F i ∘ Am i with hGd
  have h00 : ∀ i : AdmissiblePair P b, ((0 : ℝ), (0 : ℂ)) ∈ S i := fun i => ⟨⟨le_rfl, htl⟩, by simp⟩
  obtain ⟨CG, hCG0, hCG⟩ := hG.2
  have hGb : ∀ i : AdmissiblePair P b, ‖G i (0, 0)‖ ≤ CG := fun i => by
    have := hCG i _ (h00 i) 0 (by norm_num)
    simpa [norm_iteratedFDeriv_zero] using this
  have hb2 : ∀ i : AdmissiblePair P b, ‖((-(Real.log ‖fibreFactorOfCentre P i.1.2‖ : ℝ) : ℂ))‖ ≤ CG := fun i => by
    have h := hGb i
    have e : G i (0, 0) = chartParameters P ((i.1.1, 0), i.1.2) := by simp [hGd, hAmd, hFd]
    rw [e] at h
    simp only [chartParameters, norm_neg, Complex.norm_real] at h ⊢
    exact (norm_fst_le _).trans ((norm_snd_le _).trans h)
  have hb4 : ∀ i : AdmissiblePair P b, ‖(-Real.log (P.constants.lengthOffset + endDepthSumConj P.constants i.1.2) : ℝ)‖ ≤ CG := fun i => by
    have h := hGb i
    have e : G i (0, 0) = chartParameters P ((i.1.1, 0), i.1.2) := by simp [hGd, hAmd, hFd]
    rw [e] at h
    simp only [chartParameters, logShiftedDepthSum, norm_neg] at h ⊢
    exact (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans h))
  have hUh := hasUniformDerivBounds_clm_add_const hA hG (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) (fun _ => 2 * Real.log r)
    ⟨‖2 * Real.log r‖, fun _ => le_rfl⟩
  have hph := hasUniformDerivBounds_clm_add_const hA hG (ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) (fun i => ((-(Real.log ‖fibreFactorOfCentre P i.1.2‖ : ℝ) : ℂ))) ⟨CG, hb2⟩
  have hbh := hasUniformDerivBounds_clm_add_const hA hG ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) (fun _ => (0 : ℝ)) ⟨0, fun _ => by simp⟩
  have hZh : HasUniformDerivBounds 15 S 1 (fun _ (p : ℝ × ℂ) => (0 : ℂ) + ContinuousLinearMap.snd ℝ ℝ ℂ p) :=
    (hA (ι := AdmissiblePair P b) (E := ℝ × ℂ) (A := ℂ) (B := ℝ) (D := ℝ) 15 S (fun _ => 1) (fun _ => 1)).2.1 (fun _ => 0)
      (fun _ => ContinuousLinearMap.snd ℝ ℝ ℂ) ⟨max ‖ContinuousLinearMap.snd ℝ ℝ ℂ‖ 1, fun i =>
        ⟨by simp, fun x hx => by
          have := hx.2; simp only [mem_ball, dist_zero_right] at this
          simp only [zero_add, ContinuousLinearMap.coe_snd', mul_one]; exact this.le.trans (le_max_right _ _)⟩⟩
      (fun _ => zero_le_one)
  set B0 : ℂ → ℝ × ℂ := fun ξ => (0, ξ) with hB0d
  have hB0 : ∀ ξ, HasFDerivAt B0 ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) ξ := fun ξ =>
    HasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) ξ) (hasFDerivAt_id ξ)
  have hB14 : HasUniformDerivBounds 14 (fun _ : AdmissiblePair P b => ball (0 : ℂ) 1) 1 (fun _ => fderiv ℝ B0) := by
    refine hasUniformDerivBounds_congr ((hA (ι := AdmissiblePair P b) (E := ℂ) (A := ℂ →L[ℝ] ℝ × ℂ) (B := ℝ) (D := ℝ) 14
      (fun _ => ball (0 : ℂ) 1) (fun _ => 1) (fun _ => 1)).1
      (fun _ => (0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) ⟨‖(0 : ℂ →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ ℂ)‖, fun _ => by simp⟩ (fun _ => zero_le_one)) ?_
    funext i p; exact (hB0 p).fderiv.symm
  have hGB : HasUniformDerivBounds 15 (fun _ : AdmissiblePair P b => ball (0 : ℂ) 1) 1 (fun i => G i ∘ B0) :=
    (hC (ι := AdmissiblePair P b) (E := ℂ) (A := ℝ × ℂ) (B := ℝ × ℝ × ℝ × ℝ) 14 (fun _ => ball (0 : ℂ) 1)
      (fun _ => 1)).1 S G (fun _ => B0) hG (fun i ξ hξ => ⟨⟨le_rfl, htl⟩, hξ⟩)
      (fun i x _ => Eventually.of_forall fun y => (ContDiff.prodMk (contDiff_const (c := (0 : ℝ)))
        contDiff_id).contDiffAt) hB14
  have hlbe := hasUniformDerivBounds_clm_add_const hA hGB ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) (fun i => (-Real.log (P.constants.lengthOffset + endDepthSumConj P.constants i.1.2) : ℝ)) ⟨CG, hb4⟩
  obtain ⟨C1, h1, j1⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hUh
  obtain ⟨C2, h2, j2⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hph
  obtain ⟨C3, h3, j3⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hbh
  obtain ⟨C4, h4, j4⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hZh
  obtain ⟨C5, h5, j5⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds hlbe
  refine ⟨max (max (max C1 C2) (max C3 C4)) C5, by positivity, ?_⟩
  intro t y₀ ht hy
  set i : AdmissiblePair P b := ⟨(t, y₀), ht, hy⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := jetBoundedOn_mono (C' := max (max (max C1 C2) (max C3 C4)) C5) (j1 i) (by simp) subset_rfl
    convert h using 1
    funext p; simp [hGd, hAmd, hFd, i, chartParameters]
  · have h := jetBoundedOn_mono (C' := max (max (max C1 C2) (max C3 C4)) C5) (j2 i) (by simp) subset_rfl
    convert h using 1
    funext p; simp [hGd, hAmd, hFd, i, chartParameters]; ring
  · have h := jetBoundedOn_mono (C' := max (max (max C1 C2) (max C3 C4)) C5) (j3 i) (by simp) subset_rfl
    convert h using 1
    funext p; simp [hGd, hAmd, hFd, i, chartParameters]
  · have h := jetBoundedOn_mono (C' := max (max (max C1 C2) (max C3 C4)) C5) (j4 i) (by simp) subset_rfl
    convert h using 1
    funext p; simp
  · have h := jetBoundedOn_mono (C' := max (max (max C1 C2) (max C3 C4)) C5) (j5 i) (by simp) subset_rfl
    convert h using 1
    funext p; simp [hGd, hAmd, hFd, hB0d, i, chartParameters, logShiftedDepthSum]; ring

end MonopoleEquations.ThickPuncturedDiscCharts
