import MonopoleEquations.ThinTubeGluing.ModelSolutionData
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace IteratedFDerivBounds

theorem exists_bound_iteratedFDeriv_of_isCompact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) {K : Set E} (hK : IsCompact K) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
  have h : ∀ j : ℕ, ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ M := fun j =>
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using h
  refine ⟨∑ j ∈ Finset.range (k + 1), |M j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro x hx j hj
  calc ‖iteratedFDeriv ℝ j f x‖ ≤ |M j| := (hM j x hx).trans (le_abs_self _)
    _ ≤ _ := Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem exists_bound_iteratedFDeriv_of_eq_zero_of_norm_snd_ge {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × V → F} (hf : ContDiff ℝ ∞ f) (hcut : ∀ p : E × V, 10 ≤ ‖p.2‖ → f p = 0)
    {K : Set E} (hK : IsCompact K) (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ K, ∀ v : V, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (x, v)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDeriv_of_isCompact hf (hK.prod (isCompact_closedBall (0 : V) 10)) k
  refine ⟨M, hM0, fun x hx v j hj => ?_⟩
  by_cases hv : ‖v‖ ≤ 10
  · exact hM (x, v) ⟨hx, mem_closedBall_zero_iff.2 hv⟩ j hj
  · replace hv : 10 < ‖v‖ := not_le.1 hv
    have ho : IsOpen {p : E × V | 10 < ‖p.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
    have hev : f =ᶠ[𝓝 (x, v)] fun _ => 0 := by
      filter_upwards [ho.mem_nhds (show (10 : ℝ) < ‖(x, v).2‖ from hv)] with p hp
      exact hcut p hp.le
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hM0

theorem norm_iteratedFDeriv_le_norm_sub_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (j : ℕ) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ ‖iteratedFDeriv ℝ j (f - g) x‖ + ‖iteratedFDeriv ℝ j g x‖ := by
  rw [iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))]
  calc ‖iteratedFDeriv ℝ j f x‖
      = ‖(iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x) + iteratedFDeriv ℝ j g x‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

theorem norm_iteratedFDeriv_sub_comm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f g : E → F) (x : E) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ = ‖iteratedFDeriv ℝ j (fun y => g y - f y) x‖ := by
  have h : (fun y => f y - g y) = -(fun y => g y - f y) := by
    funext y; simp
  rw [h, iteratedFDeriv_neg_apply, norm_neg]

theorem norm_iteratedFDeriv_clm_comp_le {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ :=
  L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top)

def inj (i : Fin 4) : GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra :=
  piLpCLM fun j => if j = i then ContinuousLinearMap.id ℝ GaugeAlgebra else 0

theorem singleComponent_apply (i j : Fin 4) (w : GaugeAlgebra) : inj i w j = if j = i then w else 0 := by
  simp only [inj, piLpCLM_apply]
  split_ifs <;> simp

def frameComponentsComp : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ((RealFourSpace →L[ℝ] GaugeAlgebra) →L[ℝ] CotangentTensor GaugeAlgebra) :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ (RealFourSpace →L[ℝ] GaugeAlgebra) GaugeAlgebra (CotangentTensor GaugeAlgebra) (inj i)) ∘L
    ((ContinuousLinearMap.apply ℝ GaugeAlgebra) ∘L
      (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))))

def componentwiseBracket : CotangentTensor GaugeAlgebra →L[ℝ] (GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra) :=
  ∑ i : Fin 4, (ContinuousLinearMap.compL ℝ GaugeAlgebra GaugeAlgebra (CotangentTensor GaugeAlgebra) (inj i)) ∘L
    ((InfinitesimalGaugeAlgebra.bracket (r := 2) (s := 2)) ∘L piLpProj GaugeAlgebra i)

theorem derivOnFrame_apply (M : RealFourSpace →L[ℝ] RealFourSpace) (D : RealFourSpace →L[ℝ] GaugeAlgebra) (i : Fin 4) :
    frameComponentsComp M D i = D (M (EuclideanSpace.single i 1)) := by
  simp [frameComponentsComp, singleComponent_apply]

theorem bracketComponents_apply (T : CotangentTensor GaugeAlgebra) (η : GaugeAlgebra) (i : Fin 4) : componentwiseBracket T η i = InfinitesimalGaugeAlgebra.bracket (T i) η := by
  simp [componentwiseBracket, singleComponent_apply]

end IteratedFDerivBounds
open IteratedFDerivBounds

theorem reference_jets_bounded [Fact CoverCoordinateDeckProperties] : ExactZeroUniformBounds := by
  have hC : CoverCoordinateDeckProperties := Fact.out
  obtain ⟨hwf, -, -, -, -, -, -, -, hpz, -, hTT, hbox, -⟩ := hC
  intro y δ R z N₀ θ' hM hθ'
  have hK : IsCompact (box 4 (R + 6)) := (hbox 4 (R + 6)).1
  have hwfs : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 hwf.contDiffOn
  have hup : ContDiff ℝ ∞ (pullback z) := hM.contDiff_field.comp hpz
  obtain ⟨Mw, hMw0, hMw⟩ := exists_bound_iteratedFDeriv_of_isCompact hwfs hK 12
  obtain ⟨Mz, hMz0, hMz⟩ := exists_bound_iteratedFDeriv_of_isCompact hup hK 12
  obtain ⟨MN, hMN0, hMN⟩ := exists_bound_iteratedFDeriv_of_eq_zero_of_norm_snd_ge hM.contDiff_rhs (fun p hp => hM.rhs_eq_zero_of_ten_le_norm p.1 p.2 hp) hK 12
  set D : ℝ := ‖frameComponentsComp‖ + ‖componentwiseBracket‖ * ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ + 1 with hD
  have hD0 : 0 < D := by positivity
  have hDa : ‖frameComponentsComp‖ ≤ D := by
    have h1 := mul_nonneg (norm_nonneg componentwiseBracket) (norm_nonneg (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace))
    rw [hD]; linarith
  have hDb : ‖componentwiseBracket‖ * ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ≤ D := by
    have h1 := norm_nonneg frameComponentsComp
    rw [hD]; linarith
  set θ : ℝ := min 1 (θ' / D) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos hθ' hD0)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθD : D * θ ≤ θ' := by
    calc D * θ ≤ D * (θ' / D) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD0.le
      _ = θ' := mul_div_cancel₀ _ hD0.ne'
  refine ⟨θ, hθ0, 1 + Mw + Mz + MN, fun L ρ e N c hR => ?_⟩
  have hTo : IsOpen (tube ρ) := (hTT ρ).1
  have hsub : box 4 (R + 6) ⊆ tube ρ := fun x hx => lt_of_le_of_lt hx.2.2 hR.add_six_lt_radius
  have he : ContDiffOn ℝ ∞ e (tube ρ) := hR.frame_isSmoothOn.contDiffOn
  have hc : ContDiffOn ℝ ∞ c (tube ρ) := hR.solvesOn.1
  have hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ) := hR.isTubeBackground.contDiffOn_rhs
  have heA : ∀ x ∈ box 4 (R + 6), ContDiffAt ℝ ∞ e x := fun x hx =>
    he.contDiffAt (hTo.mem_nhds (hsub hx))
  have hcA : ∀ x ∈ box 4 (R + 6), ContDiffAt ℝ ∞ c x := fun x hx =>
    hc.contDiffAt (hTo.mem_nhds (hsub hx))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx j hj
    calc ‖iteratedFDeriv ℝ j e x‖
        ≤ ‖iteratedFDeriv ℝ j (e - branchedCoverMetric.orthonormalFrame) x‖ + ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x‖ :=
          norm_iteratedFDeriv_le_norm_sub_add (heA x hx) hwfs.contDiffAt j
      _ ≤ θ + Mw := add_le_add (hR.isCloseToModel.norm_iteratedFDeriv_frame_sub_le x hx j hj) (hMw x hx j hj)
      _ ≤ 1 + Mw + Mz + MN := by linarith
  · intro x hx j hj
    calc ‖iteratedFDeriv ℝ j c x‖
        ≤ ‖iteratedFDeriv ℝ j (c - pullback z) x‖ + ‖iteratedFDeriv ℝ j (pullback z) x‖ :=
          norm_iteratedFDeriv_le_norm_sub_add (hcA x hx) hup.contDiffAt j
      _ ≤ θ + Mz := add_le_add (hR.jetNormLeOn_sub_pullback x hx j hj) (hMz x hx j hj)
      _ ≤ 1 + Mw + Mz + MN := by linarith
  · intro x hx v j hj
    have hNA : ContDiffAt ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v) :=
      hN.contDiffAt ((hTo.prod isOpen_univ).mem_nhds ⟨hsub hx, trivial⟩)
    calc ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v)‖
        ≤ ‖iteratedFDeriv ℝ j ((fun p : RealFourSpace × MatterSpace => N p.1 p.2) - fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2) (x, v)‖ +
          ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2) (x, v)‖ :=
          norm_iteratedFDeriv_le_norm_sub_add hNA hM.contDiff_rhs.contDiffAt j
      _ ≤ θ + MN := add_le_add (hR.isCloseToModel.norm_iteratedFDeriv_rhs_sub_le x hx v j hj) (hMN x hx v j hj)
      _ ≤ 1 + Mw + Mz + MN := by linarith
  · have hfst : ContDiffOn ℝ ∞ (fun x => orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x)) (tube ρ) :=
      (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn (hup.contDiffOn.sub hc)
    refine ⟨fun x => frameComponentsComp (branchedCoverMetric.orthonormalFrame x - e x), fun x => componentwiseBracket (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x)),
      frameComponentsComp.contDiff.comp_contDiffOn (hwfs.contDiffOn.sub he), componentwiseBracket.contDiff.comp_contDiffOn hfst,
      ?_, ?_, ?_⟩
    · intro x hx j hj
      have hA : ContDiffAt ℝ ∞ (fun y => branchedCoverMetric.orthonormalFrame y - e y) x := hwfs.contDiffAt.sub (heA x hx)
      calc ‖iteratedFDeriv ℝ j (fun x => frameComponentsComp (branchedCoverMetric.orthonormalFrame x - e x)) x‖
          ≤ ‖frameComponentsComp‖ * ‖iteratedFDeriv ℝ j (fun y => branchedCoverMetric.orthonormalFrame y - e y) x‖ := norm_iteratedFDeriv_clm_comp_le frameComponentsComp hA j
        _ = ‖frameComponentsComp‖ * ‖iteratedFDeriv ℝ j (fun y => e y - branchedCoverMetric.orthonormalFrame y) x‖ := by rw [norm_iteratedFDeriv_sub_comm]
        _ ≤ ‖frameComponentsComp‖ * θ := mul_le_mul_of_nonneg_left (hR.isCloseToModel.norm_iteratedFDeriv_frame_sub_le x hx j (by omega)) (norm_nonneg _)
        _ ≤ D * θ := mul_le_mul_of_nonneg_right hDa hθ0.le
        _ ≤ θ' := hθD
    · intro x hx j hj
      have hA : ContDiffAt ℝ ∞ (fun y => pullback z y - c y) x := hup.contDiffAt.sub (hcA x hx)
      have hB : ContDiffAt ℝ ∞ (fun y => orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z y - c y)) x :=
        (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.contDiffAt.comp x hA
      calc ‖iteratedFDeriv ℝ j (fun x => componentwiseBracket (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x))) x‖
          ≤ ‖componentwiseBracket‖ * ‖iteratedFDeriv ℝ j (fun y => orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z y - c y)) x‖ := norm_iteratedFDeriv_clm_comp_le componentwiseBracket hB j
        _ ≤ ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * ‖iteratedFDeriv ℝ j (fun y => pullback z y - c y) x‖) :=
          mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_clm_comp_le _ hA j) (norm_nonneg _)
        _ = ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * ‖iteratedFDeriv ℝ j (fun y => c y - pullback z y) x‖) := by
          rw [norm_iteratedFDeriv_sub_comm]
        _ ≤ ‖componentwiseBracket‖ * (‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ * θ) := by
          gcongr
          exact hR.jetNormLeOn_sub_pullback x hx j (by omega)
        _ ≤ D * θ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hDb hθ0.le
        _ ≤ θ' := hθD
    · intro ξ x hx
      refine PiLp.ext fun i => ?_
      have h1 : (firstOrderOp (fun x => frameComponentsComp (branchedCoverMetric.orthonormalFrame x - e x)) (fun x => componentwiseBracket (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x)))
          ξ x) i = fderiv ℝ ξ x ((branchedCoverMetric.orthonormalFrame x - e x) (EuclideanSpace.single i 1)) +
            InfinitesimalGaugeAlgebra.bracket ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace (pullback z x - c x)) i) (ξ x) := by
        simp only [firstOrderOp, PiLp.add_apply, derivOnFrame_apply, bracketComponents_apply]
      rw [PiLp.sub_apply, h1]
      simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, adjointConnection, potentialPart, map_sub, ContinuousLinearMap.sub_apply,
        PiLp.sub_apply, orthogonalSumFst, WithLp.fstL_apply]
      abel

instance instFactExactZeroUniformBounds [Fact CoverCoordinateDeckProperties] : Fact ExactZeroUniformBounds := ⟨reference_jets_bounded⟩

end MonopoleEquations
