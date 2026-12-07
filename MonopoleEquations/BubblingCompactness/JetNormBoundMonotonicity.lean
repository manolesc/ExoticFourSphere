import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetBounds
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem norm_iteratedCovariantDerivAlong_sq_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (I : List (Fin 4)) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 =>
    ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ I.get)
  simpa [iteratedCovariantDerivNormSq, List.ofFn_get] using h

theorem jetNormSq_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (x : RealFourSpace) : 0 ≤ D.jetNormSq P k x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)
    (iteratedCovariantDerivNormSq_nonneg _ _ _ _ _)

theorem norm_iteratedCovariantDerivAlong_fieldStrength_sq_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i j : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  refine (norm_iteratedCovariantDerivAlong_sq_le _ _ _ _ _).trans ?_
  have h1 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x ≤
      ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h3 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (I.length + 1) D.spinor x
  unfold LocalConfiguration.jetNormSq
  linarith

theorem norm_iteratedCovariantDerivAlong_spinor_sq_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (I : List (Fin 4))
    (hI : I.length = k + 1) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) I D.spinor x‖ ^ 2 ≤ D.jetNormSq P k x := by
  have h := norm_iteratedCovariantDerivAlong_sq_le D.frame (P.gaugeConnection D.potential) I D.spinor x
  rw [hI] at h
  have h3 : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  unfold LocalConfiguration.jetNormSq
  linarith

theorem JetNormBound.mono {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame}
    {Γ : Connection W} {u : RealFourSpace → W} {w d : ℕ} {x : RealFourSpace} {t t' : ℝ} (h : JetsBoundedByScale e Γ u w d x t)
    (h0 : 0 ≤ t) (ht : t ≤ t') : JetsBoundedByScale e Γ u w d x t' := fun I hI =>
  (h I hI).trans (pow_le_pow_left₀ h0 ht _)

theorem backgroundJetBound_mono (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) {D : LocalConfiguration r s V} {d : ℕ} {x : RealFourSpace} {t t' : ℝ}
    (h : D.BackgroundJetBound P τ d x t) (ht : t ≤ t') : D.BackgroundJetBound P τ d x t' :=
  ⟨h.nonneg.trans ht, fun i j k => JetNormBound.mono (h.structureCoeff_jetLe i j k) h.nonneg ht,
    fun a => JetNormBound.mono (h.curvatureResidual_jetLe a) h.nonneg ht, JetNormBound.mono h.chiralSecondOrderResidual_jetLe h.nonneg ht⟩

theorem backgroundJetBound_of_le_order (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) {D : LocalConfiguration r s V} {d d' : ℕ} {x : RealFourSpace} {t : ℝ}
    (h : D.BackgroundJetBound P τ d' x t) (hd : d ≤ d') : D.BackgroundJetBound P τ d x t :=
  ⟨h.nonneg, fun i j k I hI => h.structureCoeff_jetLe i j k I (by omega), fun a I hI => h.curvatureResidual_jetLe a I (by omega),
    fun I hI => h.chiralSecondOrderResidual_jetLe I (by omega)⟩

theorem backgroundJetBoundOn_mono (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) {D : LocalConfiguration r s V} {d : ℕ} {S S' : Set RealFourSpace}
    {t t' : ℝ} (h : D.BackgroundJetBoundOn P τ d S t) (hS : S' ⊆ S) (ht : t ≤ t') : D.BackgroundJetBoundOn P τ d S' t' :=
  fun y hy => ⟨backgroundJetBound_mono P τ (h y (hS hy)).1 ht, (h y (hS hy)).2.trans ht⟩

theorem frameBoundedOn_mono {e : Frame} {S S' : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hS : S' ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e S' k' K :=
  fun y hy => ⟨(h y (hS hy)).1, fun j hj => (h y (hS hy)).2 j (hj.trans hk)⟩

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (h : e.IsSmoothOn U) (hU' : IsOpen U')
    (hs : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem fieldJetBound_of_jetNormSq_le (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (d : ℕ) (x : RealFourSpace) (t : ℝ)
    (ht : 0 ≤ t) (hΦ : ‖D.spinor x‖ ≤ t) (hj : ∀ j, j + 2 ≤ d → D.jetNormSq P j x ≤ t ^ (2 * j + 4)) :
    D.FieldJetBound P d x t := by
  refine ⟨fun i j I hI => ?_, fun I hI => ?_⟩
  · have h1 := norm_iteratedCovariantDerivAlong_fieldStrength_sq_le P D i j I x
    have h2 := hj I.length (by omega)
    have h3 : (t ^ (I.length + 2)) ^ 2 = t ^ (2 * I.length + 4) := by
      rw [← pow_mul]; ring_nf
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg ht _) two_ne_zero).1
      (by rw [h3]; linarith)
  · rcases I with _ | ⟨a, I'⟩
    · simpa [iteratedCovariantDerivAlong] using hΦ
    · have h1 := norm_iteratedCovariantDerivAlong_spinor_sq_le P D I'.length (a :: I') (by simp) x
      have h2 := hj I'.length (by simp at hI; omega)
      have h3 : (t ^ ((a :: I').length + 1)) ^ 2 = t ^ (2 * I'.length + 4) := by
        rw [← pow_mul]; simp only [List.length_cons]; ring_nf
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg ht _) two_ne_zero).1
        (by rw [h3]; linarith)

theorem max_pow_le_pow_add_pow (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (max a b) ^ n ≤ a ^ n + b ^ n := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have := pow_nonneg ha n; linarith
  · rw [max_eq_left h]; have := pow_nonneg hb n; linarith

def nthRoot (n : ℕ) (f : ℝ) : ℝ := f ^ ((n : ℝ)⁻¹)

theorem nthRoot_nonneg (n : ℕ) {f : ℝ} (hf : 0 ≤ f) : 0 ≤ nthRoot n f := Real.rpow_nonneg hf _

theorem nthRoot_pow (n : ℕ) (hn : n ≠ 0) {f : ℝ} (hf : 0 ≤ f) : nthRoot n f ^ n = f :=
  Real.rpow_inv_natCast_pow hf hn

theorem exists_frameBoundedOn_closedBall (e : Frame) (R ρ : ℝ) (he : e.IsSmoothOn (ball 0 R)) (hρ : ρ < R) (k : ℕ) :
    ∃ K, FrameBoundedOn e (closedBall 0 ρ) k K := by
  have hK : IsCompact (closedBall (0 : RealFourSpace) ρ) := isCompact_closedBall 0 ρ
  have hsub : closedBall (0 : RealFourSpace) ρ ⊆ ball 0 R := closedBall_subset_ball hρ
  have hco : ContinuousOn e.coframe (ball 0 R) := by
    intro x hx
    obtain ⟨M, hM⟩ := he.isInvertible x hx
    have h1 : ContinuousAt ContinuousLinearMap.inverse (e x) :=
      hM ▸ (contDiffAt_map_inverse (n := 0) M).continuousAt
    have h2 : ContinuousAt e x := he.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
    exact (h1.comp h2).continuousWithinAt
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hco.mono hsub)
  have hd : ∀ j : ℕ, ∃ C, ∀ x ∈ closedBall (0 : RealFourSpace) ρ, ‖iteratedFDeriv ℝ j e x‖ ≤ C := by
    intro j
    have hc : ContinuousOn (iteratedFDeriv ℝ j e) (ball 0 R) :=
      (he.contDiffOn.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
        isOpen_ball.uniqueDiffOn).congr fun x hx =>
          (iteratedFDerivWithin_of_isOpen j isOpen_ball hx).symm
    exact hK.exists_bound_of_continuousOn (hc.mono hsub)
  have hall : ∀ k : ℕ, ∃ C, ∀ j ≤ k, ∀ x ∈ closedBall (0 : RealFourSpace) ρ,
      ‖iteratedFDeriv ℝ j e x‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      obtain ⟨C, hC⟩ := hd 0
      exact ⟨C, fun j hj x hx => by rw [Nat.le_zero.1 hj]; exact hC x hx⟩
    | succ k ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨C', hC'⟩ := hd (k + 1)
      refine ⟨max C C', fun j hj x hx => ?_⟩
      rcases Nat.le_succ_iff.1 hj with h | h
      · exact (hC j h x hx).trans (le_max_left _ _)
      · subst h; exact (hC' x hx).trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hall k
  exact ⟨max C0 C, fun x hx => ⟨(hC0 x hx).trans (le_max_left _ _),
    fun j hj => (hC j hj x hx).trans (le_max_right _ _)⟩⟩

end PuncturedBallJetBounds
end MonopoleEquations
