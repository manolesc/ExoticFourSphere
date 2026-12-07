import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace TraceSecondDerivWeight

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem differentiableAt_of_contDiffOn_of_isOpen {f : RealFourSpace → W} {U : Set RealFourSpace} (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) {x : RealFourSpace}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem covariantDerivAlong_congr {e : Frame} {Γ : Connection W} {i : Fin 4} {f g : RealFourSpace → W} {U : Set RealFourSpace}
    (hU : IsOpen U) (h : EqOn f g U) {x : RealFourSpace} (hx : x ∈ U) :
    covariantDerivAlong e Γ i f x = covariantDerivAlong e Γ i g x := by
  unfold covariantDerivAlong Frame.directionalDeriv
  rw [(h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq, h hx]

theorem covariantDerivAlong_add_add {e : Frame} {Γ : Connection W} {i : Fin 4} {a b c : RealFourSpace → W} {x : RealFourSpace}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x) :
    covariantDerivAlong e Γ i (fun y => a y + b y + c y) x = covariantDerivAlong e Γ i a x + covariantDerivAlong e Γ i b x + covariantDerivAlong e Γ i c x := by
  unfold covariantDerivAlong Frame.directionalDeriv
  rw [fderiv_fun_add (f := fun y => a y + b y) (ha.add hb) hc, fderiv_fun_add ha hb]
  simp only [add_apply, map_add]
  abel_nf

theorem covariantDerivAlong_sum {e : Frame} {Γ : Connection W} {i : Fin 4} {κ : Type} (S : Finset κ) {g : κ → RealFourSpace → W}
    {x : RealFourSpace} (h : ∀ a ∈ S, DifferentiableAt ℝ (g a) x) :
    covariantDerivAlong e Γ i (fun y => ∑ a ∈ S, g a y) x = ∑ a ∈ S, covariantDerivAlong e Γ i (g a) x := by
  unfold covariantDerivAlong Frame.directionalDeriv
  rw [fderiv_fun_sum h]
  simp only [sum_apply, map_sum, Finset.sum_add_distrib]

end

theorem hasWeight_of_eq {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : FramedScaleFamily ι}
    {Γ : ι → Connection W} {s : ι → RealFourSpace → W} {w d w' d' : ℕ} (h : F.HasWeight Γ s w d) (hw : w = w')
    (hd : d = d') : F.HasWeight Γ s w' d' := by
  subst hw hd; exact h

section
variable {ι R W : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sumCovariantDerivSq_covariantDerivAlong_eq [Fact CovariantDerivCommutatorIdentities] (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (B : R →L[ℝ] W →L[ℝ] W)
    (f : Fin 4 → Fin 4 → RealFourSpace → R) (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hcurv : ∀ x ∈ U, ∀ i j, curvature e Γ x i j = B (f i j x))
    (hf : ∀ i j, ContDiffOn ℝ ∞ (f i j) U) (hc : ∀ i j k, ContDiffOn ℝ ∞ (e.structureCoeff i j k) U)
    (v : RealFourSpace → W) (hv : ContDiffOn ℝ ∞ v U) (j : Fin 4) (x : RealFourSpace) (hx : x ∈ U) :
    sumCovariantDerivSq e Γ (covariantDerivAlong e Γ j v) x =
      covariantDerivAlong e Γ j (sumCovariantDerivSq e Γ v) x + ∑ i, B (f i j x) (covariantDerivAlong e Γ i v x) +
      ∑ i, ∑ k, e.structureCoeff i j k x • covariantDerivAlong e Γ k (covariantDerivAlong e Γ i v) x +
      ∑ i, covariantDerivAlong e Γ i (fun z => B (f i j z) (v z)) x +
      ∑ i, covariantDerivAlong e Γ i (fun z => ∑ k, e.structureCoeff i j k z • covariantDerivAlong e Γ k v z) x := by
  have hU : IsOpen U := he.isOpen
  obtain ⟨sm1, comm1, -⟩ := (Fact.out : CovariantDerivCommutatorIdentities) W e U Γ v he hΓ hv
  have hi : ∀ i, covariantDerivAlong e Γ i (covariantDerivAlong e Γ i (covariantDerivAlong e Γ j v)) x =
      covariantDerivAlong e Γ j (covariantDerivAlong e Γ i (covariantDerivAlong e Γ i v)) x + B (f i j x) (covariantDerivAlong e Γ i v x) +
      ∑ k, e.structureCoeff i j k x • covariantDerivAlong e Γ k (covariantDerivAlong e Γ i v) x +
      covariantDerivAlong e Γ i (fun z => B (f i j z) (v z)) x +
      covariantDerivAlong e Γ i (fun z => ∑ k, e.structureCoeff i j k z • covariantDerivAlong e Γ k v z) x := by
    intro i
    have e1 : EqOn (covariantDerivAlong e Γ i (covariantDerivAlong e Γ j v)) (fun y => covariantDerivAlong e Γ j (covariantDerivAlong e Γ i v) y +
        B (f i j y) (v y) + ∑ k, e.structureCoeff i j k y • covariantDerivAlong e Γ k v y) U := by
      intro y hy
      have h := comm1 y hy i j
      rw [hcurv y hy, sub_eq_iff_eq_add] at h
      rw [h]; abel_nf
    obtain ⟨-, comm2, -⟩ := (Fact.out : CovariantDerivCommutatorIdentities) W e U Γ (covariantDerivAlong e Γ i v) he hΓ (sm1 [i])
    have h2 := comm2 x hx i j
    rw [hcurv x hx, sub_eq_iff_eq_add] at h2
    rw [covariantDerivAlong_congr hU e1 hx]
    rw [covariantDerivAlong_add_add (differentiableAt_of_contDiffOn_of_isOpen (f := covariantDerivAlong e Γ j (covariantDerivAlong e Γ i v)) (sm1 [j, i]) hU hx)
      (differentiableAt_of_contDiffOn_of_isOpen (f := fun z => B (f i j z) (v z))
        (((B.contDiff.comp_contDiffOn (hf i j)).clm_apply hv)) hU hx)
      (differentiableAt_of_contDiffOn_of_isOpen (f := fun y => ∑ k, e.structureCoeff i j k y • covariantDerivAlong e Γ k v y)
        (ContDiffOn.sum fun k _ => (hc i j k).smul (sm1 [k])) hU hx)]
    rw [h2]; abel_nf
  have hl : sumCovariantDerivSq e Γ v = fun y => ∑ i, covariantDerivAlong e Γ i (covariantDerivAlong e Γ i v) y := rfl
  rw [hl, covariantDerivAlong_sum (g := fun i => covariantDerivAlong e Γ i (covariantDerivAlong e Γ i v)) Finset.univ
    (fun i _ => differentiableAt_of_contDiffOn_of_isOpen (f := covariantDerivAlong e Γ i (covariantDerivAlong e Γ i v)) (sm1 [i, i]) hU hx)]
  unfold sumCovariantDerivSq
  rw [Finset.sum_congr rfl (fun i _ => hi i)]
  simp only [Finset.sum_add_distrib]

end

section
variable {ι R W : Type} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem hasWeight_sumCovariantDerivSq_covariantDerivAlong [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (F : FramedScaleFamily ι) (ΓR : ι → Connection R)
    (Γ : ι → Connection W) (B : R →L[ℝ] W →L[ℝ] W) (f : Fin 4 → Fin 4 → ι → RealFourSpace → R)
    (hB : ∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v))
    (hcurv : ∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x))
    (hf : ∀ i j, F.HasWeight ΓR (f i j) 2 2)
    (hc : ∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1)
    (u : ι → RealFourSpace → W) (w : ℕ) (hw : 1 ≤ w) (hu : F.HasWeight Γ u w w)
    (hL : F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (u n)) (w + 2) (w + 1)) (j : Fin 4) :
    F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (covariantDerivAlong (F.frame n) (Γ n) j (u n))) (w + 3) (w + 2) := by
  obtain ⟨hcongr, hmono, hadd, hsum, -, hcov⟩ := (Fact.out : HasWeightLinearityRules) ι W W F Γ Γ
  have hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n) := hu.contDiffOn_connection
  have monoR := ((Fact.out : HasWeightLinearityRules) ι R R F ΓR ΓR).2.1
  have monoC := ((Fact.out : HasWeightLinearityRules) ι ℝ ℝ F (fun _ => (0 : Connection ℝ)) (fun _ => 0)).2.1
  have hmul := (Fact.out : HasWeightBilinearRule) ι R W W F ΓR Γ Γ B hΓ hB
  have hsm := (Fact.out : HasWeightBilinearRule) ι ℝ W W F (fun _ => 0) Γ Γ (ContinuousLinearMap.lsmul ℝ ℝ) hΓ
    (by intro n x i a v; simp)
  have hsm' : ∀ (c : ι → RealFourSpace → ℝ) (g : ι → RealFourSpace → W) a b d, F.HasWeight (fun _ => 0) c a d →
      F.HasWeight Γ g b d → F.HasWeight Γ (fun n y => c n y • g n y) (a + b) d := by
    intro c g a b d h1 h2
    exact hcongr _ _ _ _ (hsm c g a b d h1 h2) (fun n y _ => by simp)
  have wA : F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) j (sumCovariantDerivSq (F.frame n) (Γ n) (u n))) (w + 3) (w + 2) :=
    hasWeight_of_eq (hcov _ _ _ j hL) (by omega) (by omega)
  have w2 : ∀ i, F.HasWeight Γ (fun n y => B (f i j n y) (covariantDerivAlong (F.frame n) (Γ n) i (u n) y)) (w + 3) (w + 2) :=
    fun i => hasWeight_of_eq (hmul (f i j) (fun n => covariantDerivAlong (F.frame n) (Γ n) i (u n)) 2 (w + 1) (w + 2)
      (monoR _ _ _ (w + 2) (hf i j) (by omega)) (hmono _ _ _ (w + 2) (hcov _ _ _ i hu) (by omega)))
      (by omega) rfl
  have w3 : ∀ i k, F.HasWeight Γ (fun n y => (F.frame n).structureCoeff i j k y •
      covariantDerivAlong (F.frame n) (Γ n) k (covariantDerivAlong (F.frame n) (Γ n) i (u n)) y) (w + 3) (w + 2) :=
    fun i k => hasWeight_of_eq (hsm' (fun n => (F.frame n).structureCoeff i j k)
      (fun n => covariantDerivAlong (F.frame n) (Γ n) k (covariantDerivAlong (F.frame n) (Γ n) i (u n))) 1 (w + 2) (w + 2)
      (monoC _ _ _ (w + 2) (hc i j k) (by omega)) (hasWeight_of_eq (hcov _ _ _ k (hcov _ _ _ i hu)) rfl rfl))
      (by omega) rfl
  have w4 : ∀ i, F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (fun z => B (f i j n z) (u n z)))
      (w + 3) (w + 2) :=
    fun i => hasWeight_of_eq (hcov _ _ _ i (hmul (f i j) u 2 w (w + 1)
      (monoR _ _ _ (w + 1) (hf i j) (by omega)) (hmono _ _ _ (w + 1) hu (by omega))))
      (by omega) rfl
  have w5 : ∀ i, F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i
      (fun z => ∑ k, (F.frame n).structureCoeff i j k z • covariantDerivAlong (F.frame n) (Γ n) k (u n) z)) (w + 3) (w + 2) := by
    intro i
    have h := hsum (Fin 4) Finset.univ
      (fun k n z => (F.frame n).structureCoeff i j k z • covariantDerivAlong (F.frame n) (Γ n) k (u n) z) (w + 2) (w + 1) hΓ
      (fun k _ => hasWeight_of_eq (hsm' (fun n => (F.frame n).structureCoeff i j k) (fun n => covariantDerivAlong (F.frame n) (Γ n) k (u n))
        1 (w + 1) (w + 1) (monoC _ _ _ (w + 1) (hc i j k) (by omega)) (hcov _ _ _ k hu))
        (by omega) rfl)
    exact hasWeight_of_eq (hcov _ _ _ i h) rfl rfl
  have wG := hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ wA
    (hsum _ Finset.univ _ _ _ hΓ (fun i _ => w2 i)))
    (hsum _ Finset.univ _ _ _ hΓ (fun i _ => hsum _ Finset.univ _ _ _ hΓ (fun k _ => w3 i k))))
    (hsum _ Finset.univ _ _ _ hΓ (fun i _ => w4 i)))
    (hsum _ Finset.univ _ _ _ hΓ (fun i _ => w5 i))
  refine hcongr _ _ _ _ wG (fun n x hx => ?_)
  exact sumCovariantDerivSq_covariantDerivAlong_eq (F.frame n) (F.domain n) (Γ n) B (fun i j => f i j n) (F.frame_isSmoothOn n) (hΓ n) (hcurv n)
    (fun i j => (hf i j).contDiffOn_section n) (fun i j k => (hc i j k).contDiffOn_section n) (u n) (hu.contDiffOn_section n) j x hx

end

theorem hasWeightTraceSecondDerivRule_holds [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] : HasWeightTraceSecondDerivRule := by
  intro ι R W _ _ _ _ F ΓR Γ B f hB hcurv hf hc s w hw hs hL I
  obtain ⟨-, -, -, -, -, hcov⟩ := (Fact.out : HasWeightLinearityRules) ι W W F Γ Γ
  have key : ∀ I : List (Fin 4),
      F.HasWeight Γ (fun n => iteratedCovariantDerivAlong (F.frame n) (Γ n) I (s n)) (w + I.length) (w + I.length) ∧
      F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (iteratedCovariantDerivAlong (F.frame n) (Γ n) I (s n)))
        (w + I.length + 2) (w + I.length + 1) := by
    intro I
    induction I with
    | nil => exact ⟨hs, hL⟩
    | cons i I ih =>
      obtain ⟨h1, h2⟩ := ih
      exact ⟨hasWeight_of_eq (hcov _ _ _ i h1) (by simp; omega) (by simp; omega),
        hasWeight_of_eq (hasWeight_sumCovariantDerivSq_covariantDerivAlong F ΓR Γ B f hB hcurv hf hc _ _ (by omega) h1 h2 i) (by simp; omega)
          (by simp; omega)⟩
  exact (key I).2

end TraceSecondDerivWeight

instance instFactHasWeightTraceSecondDerivRule [Fact CovariantDerivCommutatorIdentities] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] :
    Fact HasWeightTraceSecondDerivRule := ⟨TraceSecondDerivWeight.hasWeightTraceSecondDerivRule_holds⟩

end MonopoleEquations
