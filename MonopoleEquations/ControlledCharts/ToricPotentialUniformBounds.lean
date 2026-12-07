import MonopoleEquations.ControlledCharts.ToricCellPotential
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

theorem exists_bound_toricPotential_of_admissible [Fact ToricPotentialBoundedStrictlyPsh] (A r : ℝ) (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t l₁ l₂, AdmissibleToricParams A t l₁ l₂ → IsSmoothWithDerivBound 18 (ball 0 2) (toricPotential A r t l₁ l₂) C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (toricPotential A r t l₁ l₂) x v, v⟫ := by
  obtain ⟨C, hC, hT⟩ := (Fact.out : ToricPotentialBoundedStrictlyPsh) A r hA hr hr'
  refine ⟨C, hC, fun t l₁ l₂ h => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact hT t l₁ l₂ 1 1 true h0 h1 h2 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩ h3 h4 (fun _ => h5)

theorem frameBoundedOn_mono {e : Frame} {S : Set RealFourSpace} {k : ℕ} {C C' : ℝ} (h : FrameBoundedOn e S k C) (hC : C ≤ C') :
    FrameBoundedOn e S k C' := fun x hx => ⟨(h x hx).1.trans hC, fun j hj => ((h x hx).2 j hj).trans hC⟩

theorem iteratedFDerivBoundedOn_mono {f : RealFourSpace → ℝ} {S : Set RealFourSpace} {k : ℕ} {C C' : ℝ} (h : IteratedFDerivBoundedOn f S k C) (hC : C ≤ C') :
    IteratedFDerivBoundedOn f S k C' := fun x hx j hj => (h x hx j hj).trans hC

theorem exists_uniform_bounds_potentialFrame_toricPotential [Fact ToricPotentialBoundedStrictlyPsh] [Fact ComplexSecondDerivCalculus] [hUA : Fact UniformDerivBoundsClosedUnderAlgebra] [hUO : Fact UniformBoundsInvLogDetInvSqrt] [hUF : Fact FrameBoundsOfUniformBounds] (A r c0 : ℝ) (hA : 1 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t l₁ l₂, AdmissibleToricParams A t l₁ l₂ →
      (∀ x ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (toricPotential A r t l₁ l₂) x ∧ ∀ v, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (toricPotential A r t l₁ l₂) x v, v⟫) ∧
      FrameBoundedOn (potentialFrame (toricPotential A r t l₁ l₂)) (ball 0 1) 12 C ∧
      IteratedFDerivBoundedOn (fun y => Real.log ((potentialFrame (toricPotential A r t l₁ l₂)).volumeDensity y) - toricPotential A r t l₁ l₂ y - c0) (ball 0 1) 12 C := by
  obtain ⟨C0, hC0, hT⟩ := exists_bound_toricPotential_of_admissible A r hA hr hr'
  have hLev := (Fact.out : ComplexSecondDerivCalculus)
  let ι := {p : ℝ × ℝ × ℝ // AdmissibleToricParams A p.1 p.2.1 p.2.2}
  let u : ι → RealFourSpace → ℝ := fun i => toricPotential A r i.1.1 i.1.2.1 i.1.2.2
  let S : ι → Set RealFourSpace := fun _ => ball 0 1
  have sub12 : ∀ x ∈ ball (0 : RealFourSpace) 1, x ∈ ball (0 : RealFourSpace) 2 := fun x hx => ball_subset_ball (by norm_num) hx
  have hU : ∀ k ≤ 18, HasUniformDerivBounds k S (fun _ => (1 : ℝ)) u := fun k hk =>
    ⟨fun i x hx => ((hT _ _ _ i.2).1 x (sub12 x hx)).1, C0, by positivity, fun i x hx j hj => by
      rw [mul_one]; exact ((hT _ _ _ i.2).1 x (sub12 x hx)).2 j (hj.trans hk)⟩
  have hlev : HasUniformDerivBounds 12 S (fun _ => (1 : ℝ)) (fun i => complexSecondDeriv (u i)) := hLev.hasUniformDerivBounds_complexSecondDeriv 12 S _ u (hU 14 (by norm_num))
  have hpos : ∀ i, ∀ x ∈ S i, complexSecondDeriv (u i) x ∈ posDefOperators ∧ ∀ v, C0⁻¹ * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (u i) x v, v⟫ := by
    intro i x hx
    have hsm : IsSmoothNear (u i) x := ((hT _ _ _ i.2).1 x (sub12 x hx)).1
    have hlow := (hT _ _ _ i.2).2 x (sub12 x hx)
    refine ⟨⟨(hLev.complexSecondDeriv_selfAdjoint_complexLinear hsm).1, fun v hv => ?_⟩, hlow⟩
    have : 0 < C0⁻¹ * ‖v‖ ^ 2 := by
      have : 0 < ‖v‖ := norm_pos_iff.2 hv
      positivity
    exact this.trans_le (hlow v)
  have hC0' : 0 < C0⁻¹ := inv_pos.2 (by linarith)
  have hunif : UniformBoundsInvLogDetInvSqrt := hUO.out; unfold UniformBoundsInvLogDetInvSqrt at hunif
  have hUBF : FrameBoundsOfUniformBounds := hUF.out; unfold FrameBoundsOfUniformBounds at hUBF
  have hUBA : UniformDerivBoundsClosedUnderAlgebra := hUA.out; unfold UniformDerivBoundsClosedUnderAlgebra at hUBA
  obtain ⟨hisq, ⟨c', hc', hlow⟩, -⟩ := (hunif (ι := ι) (E := RealFourSpace) 12 S (fun _ => (1 : ℝ)) C0⁻¹ (fun i => complexSecondDeriv (u i))
    (fun i => complexSecondDeriv (u i)) hC0' hlev).2 hpos
  have hfr := hUBF (ι := ι) 12 S
  obtain ⟨⟨C1, hC1, hFB⟩, -, hlogvol, -⟩ := hfr.1 (fun i => potentialFrame (u i)) c' hc' hisq hlow
  have hAlg := hUBA (ι := ι) (E := RealFourSpace) (A := ℝ) (B := ℝ) (D := ℝ) 12 S (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  have hconst : HasUniformDerivBounds 12 S (fun _ => (1 : ℝ)) (fun (_ : ι) (_ : RealFourSpace) => c0) :=
    hAlg.1 (fun _ => c0) ⟨|c0|, fun i => by simp⟩ (fun _ => zero_le_one)
  have hf : HasUniformDerivBounds 12 S (fun _ => (1 : ℝ))
      (fun i y => Real.log ((potentialFrame (u i)).volumeDensity y) - u i y - c0) :=
    (hAlg.2.2.2.2.2.2.2.1 _ _ (hAlg.2.2.2.2.2.2.2.1 _ _ hlogvol (hU 12 (by norm_num))).2 hconst).2
  obtain ⟨C2, hC2, hFun⟩ := hfr.2.1 _ hf
  refine ⟨max (max C0 C1) C2, le_max_of_le_left (le_max_of_le_left hC0), fun t l₁ l₂ hadm => ?_⟩
  let i : ι := ⟨(t, l₁, l₂), hadm⟩
  have hCle : C0 ≤ max (max C0 C1) C2 := le_max_of_le_left (le_max_left _ _)
  refine ⟨fun x hx => ⟨((hT _ _ _ hadm).1 x (sub12 x hx)).1, fun v => ?_⟩,
    frameBoundedOn_mono (hFB i) (le_max_of_le_left (le_max_right _ _)), iteratedFDerivBoundedOn_mono (hFun i) (le_max_right _ _)⟩
  refine le_trans ?_ ((hT _ _ _ hadm).2 x (sub12 x hx) v)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact inv_anti₀ (by linarith) hCle

end CellToricPotential
end MonopoleEquations
