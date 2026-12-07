import MonopoleEquations.BubblingCompactness.GaugeTransformedSectionConvergence
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits

theorem exists_frameBoundedOn_of_isCompact {e : Frame} {O K : Set RealFourSpace} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hK : IsCompact K) (hKO : K ⊆ O) (k : ℕ) : ∃ C, FrameBoundedOn e K k C := by
  have hcont : ContinuousOn (fun x => ‖(e x).inverse‖ +
      ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖) O := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.norm ?_
      intro x hx
      obtain ⟨E, hE⟩ := he.isInvertible x hx
      have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
      rw [hE] at h0
      exact (h0.comp (he.contDiffOn.continuousOn.continuousAt (hO.mem_nhds hx))).continuousWithinAt
    · refine continuousOn_finset_sum _ fun j _ => ?_
      exact ((he.contDiffOn.continuousOn_iteratedFDerivWithin (m := j) (WithTop.coe_le_coe.2 le_top)
        hO.uniqueDiffOn).congr fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKO)
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h
  have hs : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn : 0 ≤ ‖(e x).inverse‖ := norm_nonneg _
  refine ⟨(by linarith : ‖(e x).inverse‖ ≤ C), fun j hj => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j e x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith

theorem uniformlyBoundedFrames_of_subset_isCompact {e : Frame} {O K S : Set RealFourSpace} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hS : IsOpen S) (hSK : S ⊆ K) :
    UniformlyBoundedFrames ⊤ (fun _ : Unit => S) (fun _ => e) := by
  intro k
  obtain ⟨C, hC⟩ := exists_frameBoundedOn_of_isCompact hO he hK hKO k
  exact ⟨C, eventually_top.2 fun _ => ⟨Frame.IsSmoothOn.mono he hS (hSK.trans hKO),
    fun x hx => hC x (hSK hx)⟩⟩

theorem le_sum_abs_ofFn_of_length_le (C : List (Fin 4) → ℝ) (k : ℕ) : ∀ I : List (Fin 4), I.length ≤ k →
    C I ≤ ∑ j ∈ Finset.range (k + 1), ∑ J : Fin j → Fin 4, |C (List.ofFn J)| := by
  intro I hI
  have h1 : C I ≤ |C (List.ofFn I.get)| := by rw [List.ofFn_get]; exact le_abs_self _
  have h2 : |C (List.ofFn I.get)| ≤ ∑ J : Fin I.length → Fin 4, |C (List.ofFn J)| :=
    Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => |C (List.ofFn J)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  have h3 : (∑ J : Fin I.length → Fin 4, |C (List.ofFn J)|) ≤
      ∑ j ∈ Finset.range (k + 1), ∑ J : Fin j → Fin 4, |C (List.ofFn J)| :=
    Finset.single_le_sum (f := fun j => ∑ J : Fin j → Fin 4, |C (List.ofFn J)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  linarith

theorem negRay_zero : negRay (0 : RealFourSpace) = {0} := by
  ext y
  simp only [negRay, mem_setOf_eq, smul_zero, neg_zero, mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, le_rfl, h⟩⟩

variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {act : GaugeAmbientAlgebra r s → W →L[ℝ] W}

theorem exists_norm_iteratedFDeriv_le_of_covariant_bound [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundComp] (h : IsSmoothUnitaryAction act) {e : Frame} {A : GaugePotential r s}
    {O : Set RealFourSpace} {z : RealFourSpace} {ψ' : RealFourSpace → W} {ρ : ℝ} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hA : ContDiffOn ℝ ∞ A O) (hψ' : ContDiffOn ℝ ∞ ψ' (O \ {z})) (hρ : 0 < ρ)
    (hBO : closedBall z ρ ⊆ O)
    (hb : ∀ I, ∃ C, ∀ y ∈ ball z ρ \ {z}, ‖iteratedCovariantDerivAlong e (inducedConnection act A) I ψ' y‖ ≤ C) :
    ∀ k, ∃ C, ∀ y ∈ ball z ρ \ {z}, ‖iteratedFDeriv ℝ k ψ' y‖ ≤ C := by
  intro k
  choose C hC using hb
  have hSo : IsOpen (ball z ρ \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hSK : ball z ρ \ {z} ⊆ closedBall z ρ := fun y hy => ball_subset_closedBall hy.1
  have hF := uniformlyBoundedFrames_of_subset_isCompact hO he (isCompact_closedBall z ρ) hBO hSo hSK
  have hΓ : UniformContDiffBound ⊤ (fun _ : Unit => ball z ρ \ {z}) k (fun _ => inducedConnection act A) :=
    ((Fact.out : UniformContDiffBoundComp) Unit RealFourSpace ℝ (Fin 4 → (W →L[ℝ] W)) ⊤ (fun _ => ball z ρ \ {z}) k
      (fun _ _ => (0 : ℝ))).2.2 O (closedBall z ρ) (inducedConnection act A) hO (isCompact_closedBall _ _)
      hBO (contDiffOn_inducedConnection h hA) (eventually_top.2 fun _ => ⟨hSo, hSK⟩)
  have hSU : ball z ρ \ {z} ⊆ O \ {z} := fun y hy => ⟨hBO (hSK hy), hy.2⟩
  obtain ⟨C', hC'⟩ := ((Fact.out : CovariantCoordinateBounds) Unit W ⊤ (fun _ => ball z ρ \ {z}) (fun _ => e) hF).2.1
    k (fun _ => inducedConnection act A) (fun _ => ψ') hΓ
    ⟨_, eventually_top.2 fun _ => ⟨hψ'.mono hSU, fun I hI y hy =>
      (hC I y hy).trans (le_sum_abs_ofFn_of_length_le C (k + 1) I hI)⟩⟩
  exact ⟨C', fun y hy => (eventually_top.1 hC' ()).2.2 k (Nat.le_succ k) y hy⟩

end InducedConnectionSectionLimits
end MonopoleEquations
