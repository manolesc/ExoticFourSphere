import MonopoleEquations.BubblingCompactness.SlitBallGeometry
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SlitBallExtension
variable {ι : Type} {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {l : Ultrafilter ι} {U : Set RealFourSpace}

theorem tendstoSmoothLocally_congr_limit [Fact TendstoSmoothLocallyProperties] {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (hg : EqOn g g' U) : TendstoSmoothLocally (l : Filter ι) U f g' :=
  SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto h.isOpen (SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h) (fun x hx => by
    rw [← hg hx]; exact SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h x hx)

theorem tendstoSmoothLocally_const [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {h : RealFourSpace → W} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) : TendstoSmoothLocally (l : Filter ι) U (fun _ => h) h := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun _ _ => tendsto_const_nhds)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨ρ / 2, by linarith, ?_⟩
  exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W (l : Filter ι) (fun _ => ball x (ρ / 2)) k
    (fun _ => h)).2.2 U (closedBall x (ρ / 2)) h hU (isCompact_closedBall _ _)
    ((closedBall_subset_ball (by linarith)).trans hsub) hh
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
end

theorem tendstoSmoothLocally_mul_right [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {l : Ultrafilter ι} {U : Set RealFourSpace}
    {f : ι → RealFourSpace → GaugeAmbientAlgebra r s} {g h : RealFourSpace → GaugeAmbientAlgebra r s} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (hh : ContDiffOn ℝ ∞ h U) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x * h x) (fun x => g x * h x) :=
  (hf.bilinear (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (tendstoSmoothLocally_const hf.isOpen hh)).congr_of_forall_eq
    (fun _ _ => by simp) (fun _ => by simp)

theorem convergesAfterGauge_congr [Fact TendstoSmoothLocallyProperties] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {l : Ultrafilter ι}
    {D : ι → LocalConfiguration r s V} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} {e : Frame} {A A' : GaugePotential r s}
    {Φ Φ' : RealFourSpace → V} (h : ConvergesAfterGauge P (l : Filter ι) D g ⟨U, e, A, Φ⟩) (hA : EqOn A A' U)
    (hΦ : EqOn Φ Φ' U) : ConvergesAfterGauge P (l : Filter ι) D g ⟨U, e, A', Φ'⟩ :=
  ⟨h.frame_isSmoothOn, h.eventuallySmoothLocally, h.eventuallyUnitaryLocally, h.tendsto_frame, tendstoSmoothLocally_congr_limit h.tendsto_potential hA, tendstoSmoothLocally_congr_limit h.tendsto_spinor hΦ⟩

section
theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_iteratedCovariantDerivAlong_sq_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (I : List (Fin 4)) :
    ‖iteratedCovariantDerivAlong e Γ I u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ I.length u x := by
  have h := Finset.single_le_sum (f := fun J : Fin I.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn J) u x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I.get)
  simp only [List.ofFn_get] at h
  exact h

variable (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V)

theorem iteratedCovariantDerivAlong_fieldStrength_sq_le_jetNormSq (I : List (Fin 4)) (i j : Fin 4) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) I (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  unfold LocalConfiguration.jetNormSq
  have h1 := norm_iteratedCovariantDerivAlong_sq_le D.frame (adjointConnection D.potential) (D.fieldStrengthComponent i j) x I
  have h2 : iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j) x ≤
      ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x :=
    Finset.single_le_sum (f := fun j' => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x)
      (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h3 : ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i j') x ≤
      ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.single_le_sum (f := fun i' => ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x)
      (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h4 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (I.length + 1) D.spinor x
  linarith

theorem iteratedCovariantDerivAlong_cons_spinor_sq_le_jetNormSq (i : Fin 4) (I : List (Fin 4)) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (i :: I) D.spinor x‖ ^ 2 ≤ D.jetNormSq P I.length x := by
  unfold LocalConfiguration.jetNormSq
  have h1 := norm_iteratedCovariantDerivAlong_sq_le D.frame (P.gaugeConnection D.potential) D.spinor x (i :: I)
  have h2 : 0 ≤ ∑ i', ∑ j', iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) I.length (D.fieldStrengthComponent i' j') x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  simp only [List.length_cons] at h1
  linarith

def jetNormSqBound (k : ℕ) (t : ℝ) : ℝ :=
  ∑ _i : Fin 4, ∑ _j : Fin 4, ∑ _I : Fin k → Fin 4, (t ^ (k + 2)) ^ 2 +
    ∑ _I : Fin (k + 1) → Fin 4, (t ^ (k + 2)) ^ 2

theorem jetNormSq_le_of_fieldJetBound (k : ℕ) (x : RealFourSpace) (t : ℝ) (h : D.FieldJetBound P (k + 2) x t) : D.jetNormSq P k x ≤ jetNormSqBound k t := by
  unfold LocalConfiguration.jetNormSq iteratedCovariantDerivNormSq jetNormSqBound
  have hF : ∀ i j (I : Fin k → Fin 4),
      ‖iteratedCovariantDerivAlong D.frame (adjointConnection D.potential) (List.ofFn I) (D.fieldStrengthComponent i j) x‖ ^ 2 ≤ (t ^ (k + 2)) ^ 2 := by
    intro i j I
    have := h.fieldStrength_jetLe i j (List.ofFn I) (by simp)
    have e : (List.ofFn I).length + 2 = k + 2 := by simp
    rw [e] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hΦ : ∀ I : Fin (k + 1) → Fin 4,
      ‖iteratedCovariantDerivAlong D.frame (P.gaugeConnection D.potential) (List.ofFn I) D.spinor x‖ ^ 2 ≤ (t ^ (k + 2)) ^ 2 := by
    intro I
    have := h.spinor_jetLe (List.ofFn I) (by simp)
    have e : (List.ofFn I).length + 1 = k + 2 := by simp
    rw [e] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  exact add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun I _ => hF i j I) (Finset.sum_le_sum fun I _ => hΦ I)
end

theorem exists_jet_bound_of_convergesAfterGauge [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (τ : GaugeFactor r s → ℝ) (hP : P.IsQuaternionicUnitary) {l : Ultrafilter ι} {D : ι → LocalConfiguration r s V}
    {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {D' : LocalConfiguration r s V} (hG : ConvergesAfterGauge P (l : Filter ι) D g D')
    (hJ : ∀ d, ∃ t, ∀ y ∈ D'.domain, ∀ᶠ n in (l : Filter ι), (D n).FieldJetBound P d y t) :
    ∀ k, ∃ C, ∀ I : List (Fin 4), I.length ≤ k → ∀ x ∈ D'.domain,
      (∀ i j, ‖iteratedCovariantDerivAlong D'.frame (adjointConnection D'.potential) I (D'.fieldStrengthComponent i j) x‖ ≤ C) ∧
        ‖iteratedCovariantDerivAlong D'.frame (P.gaugeConnection D'.potential) I D'.spinor x‖ ≤ C := by
  have hInv := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g D' hG
  have hbd : ∀ m, ∃ C, ∀ x ∈ D'.domain, D'.jetNormSq P m x ≤ C := by
    intro m
    obtain ⟨t, ht⟩ := hJ (m + 2)
    exact ⟨jetNormSqBound m t, fun x hx => le_of_tendsto (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hInv.2.2.2.2.1 m) x hx)
      ((ht x hx).mono fun n hn => jetNormSq_le_of_fieldJetBound P (D n) m x t hn)⟩
  have hΦ0 : ∃ C, ∀ x ∈ D'.domain, ‖D'.spinor x‖ ≤ C := by
    obtain ⟨t, ht⟩ := hJ 1
    exact ⟨t, fun x hx => le_of_tendsto ((hInv.2.2.2.2.2.2.2 x hx).1)
      ((ht x hx).mono fun n hn => by simpa [iteratedCovariantDerivAlong] using hn.spinor_jetLe [] (by simp))⟩
  choose C hC using hbd
  obtain ⟨C0, hC0⟩ := hΦ0
  intro k
  refine ⟨|C0| + ∑ m ∈ Finset.range (k + 1), √(C m), fun I hI x hx => ?_⟩
  have hsum : ∀ m ≤ k, √(C m) ≤ ∑ m ∈ Finset.range (k + 1), √(C m) := fun m hm =>
    Finset.single_le_sum (f := fun m => √(C m)) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hs0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), √(C m) :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have key : ∀ (a : ℝ) (m : ℕ), m ≤ k → 0 ≤ a → a ^ 2 ≤ C m →
      a ≤ |C0| + ∑ m ∈ Finset.range (k + 1), √(C m) := by
    intro a m hm ha0 h
    have := Real.abs_le_sqrt h
    rw [abs_of_nonneg ha0] at this
    linarith [hsum m hm, abs_nonneg C0]
  refine ⟨fun i j => key _ _ hI (norm_nonneg _) ((iteratedCovariantDerivAlong_fieldStrength_sq_le_jetNormSq P D' I i j x).trans (hC _ x hx)), ?_⟩
  cases I with
  | nil =>
    simp only [iteratedCovariantDerivAlong]
    linarith [hC0 x hx, le_abs_self C0]
  | cons i I' =>
    exact key _ I'.length (by simp at hI; omega) (norm_nonneg _)
      ((iteratedCovariantDerivAlong_cons_spinor_sq_le_jetNormSq P D' i I' x).trans (hC _ x hx))

end SlitBallExtension
end MonopoleEquations
