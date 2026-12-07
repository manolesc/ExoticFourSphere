import MonopoleEquations.BubbleTreeModels.LocalDistControlConditions
open scoped ContDiff Topology RealInnerProductSpace NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.WeightDistControl

variable {A Θ : Type} [PseudoMetricSpace A]

def BoundedWithLinearDistBoundWhere {W : Type} [SeminormedAddCommGroup W] (U : Set A) (G : A → Θ → Prop) (f : A → Θ → W) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ θ, ∀ x ∈ U, ∀ x' ∈ U, G x θ → G x' θ →
    ‖f x θ‖ ≤ M ∧ ‖f x θ - f x' θ‖ ≤ L * dist x x'

variable {W W' W'' : Type} [SeminormedAddCommGroup W] [SeminormedAddCommGroup W']
  [SeminormedAddCommGroup W''] {U : Set A} {G : A → Θ → Prop}

theorem BoundedWithLinearDistBoundWhere.mk {f : A → Θ → W} (M L : ℝ) (hb : ∀ θ, ∀ x ∈ U, G x θ → ‖f x θ‖ ≤ M)
    (hl : ∀ θ, ∀ x ∈ U, ∀ x' ∈ U, G x θ → G x' θ → ‖f x θ - f x' θ‖ ≤ L * dist x x') : BoundedWithLinearDistBoundWhere U G f :=
  ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, fun θ x hx x' hx' q q' =>
    ⟨(hb θ x hx q).trans (le_max_left _ _),
      (hl θ x hx x' hx' q q').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩⟩

theorem BoundedWithLinearDistBoundWhere.mono {f : A → Θ → W} {U' : Set A} {G' : A → Θ → Prop} (h : BoundedWithLinearDistBoundWhere U G f) (hU : U' ⊆ U)
    (hG : ∀ x θ, x ∈ U' → G' x θ → G x θ) : BoundedWithLinearDistBoundWhere U' G' f := by
  obtain ⟨M, L, hM, hL, h⟩ := h
  exact ⟨M, L, hM, hL, fun θ x hx x' hx' q q' => h θ x (hU hx) x' (hU hx') (hG x θ hx q) (hG x' θ hx' q')⟩

theorem BoundedWithLinearDistBoundWhere.exists_norm_le {f : A → Θ → W} (h : BoundedWithLinearDistBoundWhere U G f) : ∃ M, 0 ≤ M ∧ ∀ θ, ∀ x ∈ U, G x θ → ‖f x θ‖ ≤ M := by
  obtain ⟨M, L, hM, hL, h⟩ := h
  exact ⟨M, hM, fun θ x hx q => (h θ x hx x hx q q).1⟩

theorem BoundedWithLinearDistBoundWhere.congr_of_forall_eq {f f' : A → Θ → W} (h : BoundedWithLinearDistBoundWhere U G f) (he : ∀ θ, ∀ x ∈ U, G x θ → f x θ = f' x θ) :
    BoundedWithLinearDistBoundWhere U G f' := by
  obtain ⟨M, L, hM, hL, h⟩ := h
  exact ⟨M, L, hM, hL, fun θ x hx x' hx' q q' => by
    rw [← he θ x hx q, ← he θ x' hx' q']; exact h θ x hx x' hx' q q'⟩

theorem boundedWithLinearDistBoundWhere_const (c : W) : BoundedWithLinearDistBoundWhere U G (fun _ _ => c) :=
  BoundedWithLinearDistBoundWhere.mk ‖c‖ 0 (fun _ _ _ _ => le_rfl) fun _ _ _ _ _ _ _ => by simp

theorem boundedWithLinearDistBoundWhere_of_forall_norm_le {f : Θ → W} (M : ℝ) (hb : ∀ θ, ∀ x ∈ U, G x θ → ‖f θ‖ ≤ M) :
    BoundedWithLinearDistBoundWhere U G (fun _ θ => f θ) :=
  BoundedWithLinearDistBoundWhere.mk M 0 hb fun _ _ _ _ _ _ _ => by simp

theorem boundedWithLinearDistBoundWhere_of_linearDistBound_on {f : A → W} (M : ℝ) (K : ℝ≥0) (hb : ∀ x ∈ U, ‖f x‖ ≤ M) (hl : LipschitzOnWith K f U) :
    BoundedWithLinearDistBoundWhere U G (fun x _ => f x) :=
  BoundedWithLinearDistBoundWhere.mk M K (fun _ x hx _ => hb x hx) fun _ x hx x' hx' _ _ => by
    rw [← dist_eq_norm]; exact hl.dist_le_mul x hx x' hx'

theorem BoundedWithLinearDistBoundWhere.add {f g : A → Θ → W} (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) : BoundedWithLinearDistBoundWhere U G (fun x θ => f x θ + g x θ) := by
  obtain ⟨M, L, -, -, hf⟩ := hf
  obtain ⟨M', L', -, -, hg⟩ := hg
  refine BoundedWithLinearDistBoundWhere.mk (M + M') (L + L') (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · exact (norm_add_le _ _).trans (add_le_add (hf θ x hx x hx q q).1 (hg θ x hx x hx q q).1)
  · have e : f x θ + g x θ - (f x' θ + g x' θ) = (f x θ - f x' θ) + (g x θ - g x' θ) := by abel
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf θ x hx x' hx' q q').2 (hg θ x hx x' hx' q q').2)

theorem BoundedWithLinearDistBoundWhere.neg {f : A → Θ → W} (hf : BoundedWithLinearDistBoundWhere U G f) : BoundedWithLinearDistBoundWhere U G (fun x θ => -f x θ) := by
  obtain ⟨M, L, -, -, hf⟩ := hf
  refine BoundedWithLinearDistBoundWhere.mk M L (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · rw [norm_neg]; exact (hf θ x hx x hx q q).1
  · rw [show -f x θ - -f x' θ = -(f x θ - f x' θ) by abel, norm_neg]; exact (hf θ x hx x' hx' q q').2

theorem BoundedWithLinearDistBoundWhere.sub {f g : A → Θ → W} (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) : BoundedWithLinearDistBoundWhere U G (fun x θ => f x θ - g x θ) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem BoundedWithLinearDistBoundWhere.sum {ι : Type} (s : Finset ι) {f : ι → A → Θ → W} (h : ∀ i ∈ s, BoundedWithLinearDistBoundWhere U G (f i)) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => ∑ i ∈ s, f i x θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedWithLinearDistBoundWhere_const (U := U) (G := G) (0 : W)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem BoundedWithLinearDistBoundWhere.bilinear {E F : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℝ W] (B : E →L[ℝ] F →L[ℝ] W) {f : A → Θ → E} {g : A → Θ → F}
    (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) : BoundedWithLinearDistBoundWhere U G (fun x θ => B (f x θ) (g x θ)) := by
  obtain ⟨M, L, hM, hL, hf⟩ := hf
  obtain ⟨M', L', hM', hL', hg⟩ := hg
  refine BoundedWithLinearDistBoundWhere.mk (‖B‖ * M * M') (‖B‖ * (L * M' + M * L')) (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · refine (B.le_opNorm₂ _ _).trans ?_
    have := (hf θ x hx x hx q q).1; have := (hg θ x hx x hx q q).1
    gcongr
  · have e : B (f x θ) (g x θ) - B (f x' θ) (g x' θ) = B (f x θ - f x' θ) (g x θ) + B (f x' θ) (g x θ - g x' θ) := by
      rw [map_sub, map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := B.le_opNorm₂ (f x θ - f x' θ) (g x θ)
    have h2 := B.le_opNorm₂ (f x' θ) (g x θ - g x' θ)
    have a1 := (hf θ x hx x' hx' q q').2; have a2 := (hg θ x hx x hx q q).1
    have a3 := (hf θ x' hx' x' hx' q' q').1; have a4 := (hg θ x hx x' hx' q q').2
    have hB := norm_nonneg B
    have hd := (dist_nonneg : 0 ≤ dist x x')
    calc _ ≤ ‖B‖ * ‖f x θ - f x' θ‖ * ‖g x θ‖ + ‖B‖ * ‖f x' θ‖ * ‖g x θ - g x' θ‖ := add_le_add h1 h2
      _ ≤ ‖B‖ * (L * dist x x') * M' + ‖B‖ * M * (L' * dist x x') := by gcongr
      _ = _ := by ring

theorem BoundedWithLinearDistBoundWhere.mul {f g : A → Θ → ℝ} (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) : BoundedWithLinearDistBoundWhere U G (fun x θ => f x θ * g x θ) :=
  hf.bilinear (ContinuousLinearMap.mul ℝ ℝ) hg

theorem BoundedWithLinearDistBoundWhere.smul [NormedSpace ℝ W] {f : A → Θ → ℝ} {g : A → Θ → W} (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => f x θ • g x θ) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem BoundedWithLinearDistBoundWhere.apply [NormedSpace ℝ W] [NormedSpace ℝ W'] {f : A → Θ → (W →L[ℝ] W')} {g : A → Θ → W}
    (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) : BoundedWithLinearDistBoundWhere U G (fun x θ => f x θ (g x θ)) :=
  hf.bilinear (ContinuousLinearMap.apply ℝ W' |>.flip) hg

theorem BoundedWithLinearDistBoundWhere.prod {ι : Type} (s : Finset ι) {f : ι → A → Θ → ℝ} (h : ∀ i ∈ s, BoundedWithLinearDistBoundWhere U G (f i)) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => ∏ i ∈ s, f i x θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedWithLinearDistBoundWhere_const (U := U) (G := G) (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem BoundedWithLinearDistBoundWhere.prodMk {f : A → Θ → W} {g : A → Θ → W'} (hf : BoundedWithLinearDistBoundWhere U G f) (hg : BoundedWithLinearDistBoundWhere U G g) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => (f x θ, g x θ)) := by
  obtain ⟨M, L, hM, hL, hf⟩ := hf
  obtain ⟨M', L', hM', hL', hg⟩ := hg
  refine BoundedWithLinearDistBoundWhere.mk (M + M') (L + L') (fun θ x hx q => ?_) fun θ x hx x' hx' q q' => ?_
  · rw [Prod.norm_def]
    exact max_le ((hf θ x hx x hx q q).1.trans (by linarith)) ((hg θ x hx x hx q q).1.trans (by linarith))
  · rw [Prod.norm_def]
    have hd := (dist_nonneg : 0 ≤ dist x x')
    exact max_le ((hf θ x hx x' hx' q q').2.trans (by nlinarith)) ((hg θ x hx x' hx' q q').2.trans (by nlinarith))

theorem BoundedWithLinearDistBoundWhere.comp_of_linearDistBound_on {f : A → Θ → W} {φ : W → W'} {S : Set W} {K : ℝ≥0} {Mφ : ℝ} (hf : BoundedWithLinearDistBoundWhere U G f)
    (hφ : LipschitzOnWith K φ S) (hb : ∀ w ∈ S, ‖φ w‖ ≤ Mφ) (hS : ∀ θ, ∀ x ∈ U, G x θ → f x θ ∈ S) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => φ (f x θ)) := by
  obtain ⟨M, L, hM, hL, hf⟩ := hf
  refine BoundedWithLinearDistBoundWhere.mk Mφ (K * L) (fun θ x hx q => hb _ (hS θ x hx q)) fun θ x hx x' hx' q q' => ?_
  rw [← dist_eq_norm]
  refine (hφ.dist_le_mul _ (hS θ x hx q) _ (hS θ x' hx' q')).trans ?_
  rw [dist_eq_norm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf θ x hx x' hx' q q').2 K.2

theorem BoundedWithLinearDistBoundWhere.comp_of_linearDistBound {f : A → Θ → W} {φ : W → W'} {K : ℝ≥0} (hf : BoundedWithLinearDistBoundWhere U G f) (hφ : LipschitzWith K φ) :
    BoundedWithLinearDistBoundWhere U G (fun x θ => φ (f x θ)) := by
  obtain ⟨M, L, hM, hL, hf'⟩ := id hf
  refine BoundedWithLinearDistBoundWhere.comp_of_linearDistBound_on hf (S := closedBall 0 M) (hφ.lipschitzOnWith) (Mφ := ‖φ 0‖ + K * M) (fun w hw => ?_)
    fun θ x hx q => mem_closedBall_zero_iff.2 (hf' θ x hx x hx q q).1
  have := hφ.dist_le_mul w 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
  have h2 : ‖φ w‖ ≤ ‖φ w - φ 0‖ + ‖φ 0‖ := norm_le_norm_sub_add _ _
  have h3 : (K : ℝ) * ‖w‖ ≤ K * M := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) K.2
  linarith

end MonopoleEquations.WeightDistControl
