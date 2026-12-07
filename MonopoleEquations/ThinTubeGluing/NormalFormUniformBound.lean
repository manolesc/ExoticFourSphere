import MonopoleEquations.ThinTubeGluing.PotentialPartContDiffBound
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

theorem iteratedCovariantDerivAlong_append {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (I J : List (Fin 4)) (u : RealFourSpace → W) :
    iteratedCovariantDerivAlong e Γ I (iteratedCovariantDerivAlong e Γ J u) = iteratedCovariantDerivAlong e Γ (I ++ J) u := by
  induction I with
  | nil => rfl
  | cons i I ih => simp only [iteratedCovariantDerivAlong, List.cons_append, ih]

theorem pow_le_one_add_abs_pow (t : ℝ) {j d : ℕ} (h : j ≤ d) : t ^ j ≤ (1 + |t|) ^ d :=
  calc t ^ j ≤ |t ^ j| := le_abs_self _
    _ = |t| ^ j := abs_pow _ _
    _ ≤ (1 + |t|) ^ j := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
    _ ≤ (1 + |t|) ^ d := pow_le_pow_right₀ (by linarith [abs_nonneg t]) h

theorem uniformContDiffBound_zero_of_norm_le {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {U : Set RealFourSpace}
    (hU : IsOpen U) {s : ι → RealFourSpace → W} {C : ℝ}
    (hs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (s n) U ∧ ∀ x ∈ U, ‖s n x‖ ≤ C) : UniformContDiffBound l (fun _ => U) 0 s := by
  refine ⟨C, ?_⟩
  filter_upwards [hs] with n hn
  refine ⟨hU, hn.1, fun j hj y hy => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]; exact hn.2 y hy

end NormalFormSliceJets

open NormalFormSliceJets RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions in
theorem uniformBoundInNormalForm [Fact CoverCoordinateDeckProperties] [Fact FreeActionNearOrbit] : UniformBoundInNormalForm := by
  obtain ⟨δN, hδN, hlow⟩ := exists_mul_norm_le_norm_infinitesimalAction
  refine ⟨sliceRadius δN, sliceRadius_pos hδN, ?_⟩
  intro ι l ρ c u₀ _ hρ hev hjet J k
  set J₁ := max J (threeHalvesRadius (complexEmbedding u₀) + 1)
  have hJ₁ : threeHalvesRadius (complexEmbedding u₀) < J₁ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hU : IsOpen (tube J₁) := isOpen_tube J₁
  have hopen : ∀ᶠ _ in l, IsOpen (tube J₁) := Eventually.of_forall fun _ => hU
  have hev' : ∀ᶠ n in l, J₁ ≤ ρ n ∧ ContDiffOn ℝ ∞ (c n) (tube (ρ n)) ∧
      IsRadialSliceGauge (ρ n) (sliceRadius δN) u₀ (c n) := by
    filter_upwards [hρ.eventually_ge_atTop J₁, hev] with n h1 h2 using ⟨h1, h2⟩
  have hcs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (c n) (tube J₁) :=
    hev'.mono fun n h => h.2.1.mono (tube_mono h.1)
  have hAs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (potentialPart (c n)) (tube J₁) :=
    hcs.mono fun n h => (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h
  have hΦs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (spinorPart (c n)) (tube J₁) :=
    hcs.mono fun n h => (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h
  have hs := branchedCoverMetric_orthonormalFrame_isSmoothOn
  have hsU : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube J₁) :=
    ⟨hU, hs.contDiffOn.mono (subset_univ _), fun x _ => hs.isInvertible x (mem_univ _)⟩
  have hFr := uniformlyBoundedFrames_orthonormalFrame_tube l J₁
  have hccA := (Fact.out : CovariantCoordinateBounds) ι (InfinitesimalGaugeAlgebra 2 2) l (fun _ => tube J₁) (fun _ => branchedCoverMetric.orthonormalFrame) hFr
  have hccV := (Fact.out : CovariantCoordinateBounds) ι MatterSpace l (fun _ => tube J₁) (fun _ => branchedCoverMetric.orthonormalFrame) hFr
  have hcfun : ∀ᶠ _ in l, ∀ i j m, ContDiffOn ℝ ∞ (branchedCoverMetric.orthonormalFrame.structureCoeff i j m) (tube J₁) := by
    simp only [eventually_all]
    intro i j m
    obtain ⟨_, h⟩ := (hccA.1 0).2.2 i j m
    exact h.mono fun _ h => h.2.1
  have hFs : ∀ i j, ∀ᶠ n in l, ContDiffOn ℝ ∞ (fun y => fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y i j) (tube J₁) :=
    fun i j => by
      filter_upwards [hcfun, hAs] with n hcn hn
      exact contDiffOn_fieldStrength hsU hcn hn i j
  have hΓs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) (tube J₁) := by
    filter_upwards [hAs] with n hn
    exact (ContinuousLinearMap.pi fun i => (bifundamentalDoubletFirstRep.infinitesimalAction).comp (piLpProj (InfinitesimalGaugeAlgebra 2 2) i)).contDiff.comp_contDiffOn hn
  have hLs : ∀ I, ∀ᶠ n in l,
      ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) I (spinorPart (c n))) (tube J₁) := fun I => by
    filter_upwards [hΓs, hΦs] with n hΓ hΦ
    exact ((Fact.out : CovariantDerivCommutatorIdentities) MatterSpace branchedCoverMetric.orthonormalFrame (tube J₁) _ _ hsU hΓ hΦ).1 I
  have hj : ∀ d, ∃ t, ∀ᶠ n in l, ∀ x ∈ tube J₁, (tubeLocalConfiguration (ρ n) (c n)).FieldJetBound bifundamentalDoubletFirstRep d x t := fun d => hjet J₁ d
  have hQ0 : (∀ i j, UniformContDiffBound l (fun _ => tube J₁) 0 fun n y => fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y i j) ∧
      UniformContDiffBound l (fun _ => tube J₁) 0 (fun n => spinorPart (c n)) ∧
      ∀ b, UniformContDiffBound l (fun _ => tube J₁) 0 fun n => covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n)) := by
    obtain ⟨t, ht⟩ := hj 2
    refine ⟨fun i j => uniformContDiffBound_zero_of_norm_le hU (C := (1 + |t|) ^ 2) ?_, uniformContDiffBound_zero_of_norm_le hU (C := (1 + |t|) ^ 2) ?_,
      fun b => uniformContDiffBound_zero_of_norm_le hU (C := (1 + |t|) ^ 2) ?_⟩
    · filter_upwards [ht, hFs i j] with n hn hs'
      exact ⟨hs', fun x hx => ((hn x hx).fieldStrength_jetLe i j [] (by simp)).trans (pow_le_one_add_abs_pow t (by simp))⟩
    · filter_upwards [ht, hΦs] with n hn hs'
      exact ⟨hs', fun x hx => ((hn x hx).spinor_jetLe [] (by simp)).trans (pow_le_one_add_abs_pow t (by simp))⟩
    · filter_upwards [ht, hLs [b]] with n hn hs'
      exact ⟨hs', fun x hx => ((hn x hx).spinor_jetLe [b] (by simp)).trans (pow_le_one_add_abs_pow t (by simp))⟩
  have hQs : ∀ m, UniformContDiffBound l (fun _ => tube J₁) m (fun n => potentialPart (c n)) →
      (∀ i j, UniformContDiffBound l (fun _ => tube J₁) (m + 1) fun n y => fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y i j) ∧
      UniformContDiffBound l (fun _ => tube J₁) (m + 1) (fun n => spinorPart (c n)) ∧
      ∀ b, UniformContDiffBound l (fun _ => tube J₁) (m + 1) fun n =>
        covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n)) := by
    intro m hA
    obtain ⟨t, ht⟩ := hj (m + 3)
    have hΓA : UniformContDiffBound l (fun _ => tube J₁) m fun n => adjointConnection (potentialPart (c n)) := uniformContDiffBound_adjointConnection hA
    have hΓV : UniformContDiffBound l (fun _ => tube J₁) m fun n => bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n)) :=
      uniformContDiffBound_continuousLinearMap_comp (ContinuousLinearMap.pi fun i => (bifundamentalDoubletFirstRep.infinitesimalAction).comp (piLpProj (InfinitesimalGaugeAlgebra 2 2) i)) hA
    refine ⟨fun i j => ?_, ?_, fun b => ?_⟩
    · refine hccA.2.1 m _ (fun n y => fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y i j) hΓA ⟨(1 + |t|) ^ (m + 3), ?_⟩
      filter_upwards [ht, hFs i j] with n hn hs'
      exact ⟨hs', fun I hI x hx => ((hn x hx).fieldStrength_jetLe i j I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))⟩
    · refine hccV.2.1 m _ (fun n => spinorPart (c n)) hΓV ⟨(1 + |t|) ^ (m + 3), ?_⟩
      filter_upwards [ht, hΦs] with n hn hs'
      exact ⟨hs', fun I hI x hx => ((hn x hx).spinor_jetLe I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))⟩
    · refine hccV.2.1 m _ (fun n => covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n))) hΓV
        ⟨(1 + |t|) ^ (m + 3), ?_⟩
      filter_upwards [ht, hLs [b]] with n hn hs'
      refine ⟨hs', fun I hI x hx => ?_⟩
      have e : iteratedCovariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) I
          (covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n))) =
          iteratedCovariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) (I ++ [b]) (spinorPart (c n)) :=
        iteratedCovariantDerivAlong_append branchedCoverMetric.orthonormalFrame _ I [b] (spinorPart (c n))
      rw [e]
      exact ((hn x hx).spinor_jetLe (I ++ [b]) (by simp; omega)).trans (pow_le_one_add_abs_pow t (by simp; omega))
  have hAll : ∀ m, UniformContDiffBound l (fun _ => tube J₁) m (fun n => potentialPart (c n)) := by
    intro m
    induction m with
    | zero => exact uniformContDiffBound_potentialPart_of_fieldStrength hJ₁ hδN hlow hev' 0 hQ0.1 hQ0.2.1 hQ0.2.2
    | succ m ih =>
      have h := hQs m ih
      exact uniformContDiffBound_potentialPart_of_fieldStrength hJ₁ hδN hlow hev' (m + 1) h.1 h.2.1 h.2.2
  have hΦk : UniformContDiffBound l (fun _ => tube J₁) k (fun n => spinorPart (c n)) :=
    ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace MatterSpace MatterSpace MatterSpace l (fun _ => tube J₁)).2.1 (k + 1) k (fun _ => tube J₁) _
      (hQs k (hAll k)).2.1 (Nat.le_succ k) (Eventually.of_forall fun _ => ⟨hU, subset_rfl⟩)
  have hpair : UniformContDiffBound l (fun _ => tube J₁) k fun n x => (potentialPart (c n) x, spinorPart (c n) x) :=
    ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (CotangentTensor GaugeAlgebra) MatterSpace MatterSpace l (fun _ => tube J₁)).2.2.2.2.2.1 k _ _ (hAll k) hΦk
  have hc : UniformContDiffBound l (fun _ => tube J₁) k c :=
    uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap_comp (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.toContinuousLinearMap hpair)
      (Eventually.of_forall fun _ _ _ => rfl)
  exact ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace FieldSpace FieldSpace FieldSpace l (fun _ => tube J₁)).2.1 k k (fun _ => tube J) c hc le_rfl
    (Eventually.of_forall fun _ => ⟨isOpen_tube J, tube_mono (le_max_left _ _)⟩)

instance instFactUniformBoundInNormalForm [Fact CoverCoordinateDeckProperties] [Fact FreeActionNearOrbit] : Fact UniformBoundInNormalForm :=
  ⟨uniformBoundInNormalForm⟩

end MonopoleEquations
