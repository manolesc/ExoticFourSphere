import MonopoleEquations.ControlledCharts.BasePotentialSecondDerivTraceBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem hasUniformDerivBounds_const [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A)
    (h : ∃ C, ∀ i, ‖c i‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) : HasUniformDerivBounds k S w fun i _ => c i := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w).1 c h hw
theorem hasUniformDerivBounds_const_add_clm [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (c : ι → A) (L : ι → (E →L[ℝ] A))
    (h : ∃ C, ∀ i, ‖L i‖ ≤ C * w i ∧ ∀ x ∈ S i, ‖c i + L i x‖ ≤ C * w i) (hw : ∀ i, 0 ≤ w i) :
    HasUniformDerivBounds k S w fun i x => c i + L i x := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.1 c L h hw
theorem hasUniformDerivBounds_mono [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w w' : ι → ℝ) (g : ι → E → A) (k' : ℕ)
    (S' : ι → Set E) (hg : HasUniformDerivBounds k S w g) (hk : k' ≤ k) (hS : ∀ i, S' i ⊆ S i)
    (hw : ∃ C, 0 ≤ C ∧ ∀ i, (S' i).Nonempty → w i ≤ C * w' i) : HasUniformDerivBounds k' S' w' g := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w').2.2.1 g k' S' hg hk hS hw
theorem hasUniformDerivBounds_congr [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g g' : ι → E → A) (hg : HasUniformDerivBounds k S w g)
    (h : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _; exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.1 g g' hg h
theorem hasUniformDerivBounds_add [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g g' : ι → E → A) (hg : HasUniformDerivBounds k S w g)
    (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact ((@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.1 g g' hg hg').1
theorem hasUniformDerivBounds_sub [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g g' : ι → E → A) (hg : HasUniformDerivBounds k S w g)
    (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x - g' i x) := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact ((@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.1 g g' hg hg').2
theorem hasUniformDerivBounds_sum [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (n : ℕ) (g : Fin n → ι → E → A)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ a, HasUniformDerivBounds k S w (g a)) : HasUniformDerivBounds k S w fun i x => ∑ a, g a i x := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.1 n g hw h
theorem hasUniformDerivBounds_clm_comp [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A) (L : A →L[ℝ] B)
    (hg : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S w fun i x => L (g i x) := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact (@U ι E A B A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.1 g L hg
theorem hasUniformDerivBounds_smul [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A) (c : ι → ℝ)
    (hg : HasUniformDerivBounds k S w g) : HasUniformDerivBounds k S (fun i => |c i| * w i) fun i x => c i • g i x := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact (@U ι E A A A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.2.1 g c hg
theorem hasUniformDerivBounds_prod [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A) (h : ι → E → B)
    (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w h) : HasUniformDerivBounds k S w fun i x => (g i x, h i x) := by
  have U := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  exact (@U ι E A B A _ _ _ _ _ _ _ _ k S w w).2.2.2.2.2.2.2.2.2.2.2.1 g h hg hh
theorem hasUniformDerivBounds_comp_of_isCompact [Fact UniformDerivBoundsClosedUnderComp] [FiniteDimensional ℝ A] (k : ℕ) (S : ι → Set E) (K : Set A) (F : A → B)
    (g : ι → E → A) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y) (hg : HasUniformDerivBounds k S 1 g)
    (hm : ∀ i, MapsTo (g i) (S i) K) : HasUniformDerivBounds k S 1 fun i => F ∘ g i := by
  have C := @Fact.out UniformDerivBoundsClosedUnderComp _
  exact ((@C ι E A B _ _ _ _ _ _ k S 1).2.1 K F g g hK hF hg hm).1
theorem hasUniformDerivBounds_comp_sub_comp [Fact UniformDerivBoundsClosedUnderComp] [FiniteDimensional ℝ A] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (K : Set A)
    (F : A → B) (g g' : ι → E → A) (hK : IsCompact K) (hF : ∀ y ∈ K, IsSmoothNear F y) (hg : HasUniformDerivBounds k S 1 g)
    (hm : ∀ i, MapsTo (g i) (S i) K) (hg' : HasUniformDerivBounds k S 1 g') (hm' : ∀ i, MapsTo (g' i) (S i) K)
    (hd : HasUniformDerivBounds k S w fun i x => g i x - g' i x) : HasUniformDerivBounds k S w fun i x => F (g i x) - F (g' i x) := by
  have C := @Fact.out UniformDerivBoundsClosedUnderComp _
  exact ((@C ι E A B _ _ _ _ _ _ k S w).2.1 K F g g' hK hF hg hm).2 hg' hm' hd
theorem hasUniformDerivBounds_log [Fact UniformDerivBoundsSpecialFunctions] (k : ℕ) (S : ι → Set E) (g : ι → E → ℝ) (c : ℝ) (hc : 0 < c)
    (hg : HasUniformDerivBounds k S 1 g) (h : ∀ i, ∀ x ∈ S i, c ≤ g i x) : HasUniformDerivBounds k S 1 fun i x => Real.log (g i x) := by
  have F := @Fact.out UniformDerivBoundsSpecialFunctions _
  exact ((@F ι E _ _ k S 1 c hc).1 g hg h).1
theorem exists_norm_iteratedFDeriv_le_of_hasUniformDerivBounds {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A} (h : HasUniformDerivBounds k S w g) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ S i, IsSmoothNear (g i) x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C * w i := by
  obtain ⟨C, hC0, hC⟩ := h.2
  exact ⟨C, hC0, fun i x hx => ⟨h.1 i x hx, hC i x hx⟩⟩
end

structure CompactBoundConstants (c : ConstantChoice) (K K1 : Set ℂ) (β T1 S1 Gmax Bmax : ℝ) : Prop where
  admissible : AdmissibleConstants c
  isCompact_baseSet : IsCompact K
  isCompact_enlargedSet : IsCompact K1
  ne_zero_and_ne_one_of_mem_enlargedSet : ∀ w ∈ K1, w ≠ 0 ∧ w ≠ 1
  add_mul_snd_mem_enlargedSet : ∀ w0 ∈ K, ∀ x ∈ ball (0 : RealFourSpace) 2, w0 + β * (realFourSpaceToComplexPair x).2 ∈ K1
  scale_pos : 0 < β
  scale_le_one : β ≤ 1
  correctionBound_nonneg : 0 ≤ Gmax
  abs_rampedDepthCorrection_le : ∀ d, ∀ w ∈ K1, |rampedDepthCorrection c.initialDepth d w| ≤ Gmax
  neighbourBound_nonneg : 0 ≤ Bmax
  neighbourDepth_le : ∀ d j, ∀ w ∈ K1, c.neighbourDepth d j w ≤ Bmax
  timeBound_pos : 0 < T1
  timeBound_mul_le : T1 * (c.lengthOffset + 3 * Bmax) ≤ 1 / 100
  hundred_mul_correctionBound_add_one_le : 100 * (Gmax + 1) ≤ S1

structure DeepPointIndex (c : ConstantChoice) (K : Set ℂ) (T1 S1 : ℝ) where
  face : TubeFace
  time : ℝ
  point : ComplexTwoSpace
  time_nonneg : 0 ≤ time
  time_le : time ≤ T1
  mem_deepLocus : point ∈ c.deepLocus face
  point_snd_mem : point.2 ∈ K
  le_tubeLogWeight : S1 ≤ tubeLogWeight c.initialDepth face point
  time_mul_lt : time * (c.lengthOffset + tubeLogWeight c.initialDepth face point) < 4 / 5

theorem faceMultiplicity_eq_one_or_two (D : TubeFace) : faceMultiplicity D = 1 ∨ faceMultiplicity D = 2 := by
  unfold faceMultiplicity; split <;> simp
theorem one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  rcases faceMultiplicity_eq_one_or_two D with h | h <;> rw [h] <;> norm_num

def firstCoordinateCLM : RealFourSpace →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
theorem firstCoordinateCLM_apply (x : RealFourSpace) : firstCoordinateCLM x = x 0 := rfl

section
variable [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] {c : ConstantChoice} {K K1 : Set ℂ} {β T1 S1 Gmax Bmax : ℝ}

def DeepPointIndex.shiftedDepth (i : DeepPointIndex c K T1 S1) : ℝ := c.lengthOffset + tubeLogWeight c.initialDepth i.face i.point

theorem CompactBoundConstants.point_snd_mem (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) : i.point.2 ∈ K1 := by
  have := h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem 0 (by simp)
  simpa [show realFourSpaceToComplexPair (0 : RealFourSpace) = 0 from rfl] using this

theorem CompactBoundConstants.le_shiftedDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) : c.lengthOffset + S1 ≤ i.shiftedDepth ∧ 100 ≤ i.shiftedDepth := by
  have := i.le_tubeLogWeight; have := h.admissible.one_le_lengthOffset; have := h.hundred_mul_correctionBound_add_one_le; have := h.correctionBound_nonneg
  refine ⟨by unfold DeepPointIndex.shiftedDepth; linarith, by unfold DeepPointIndex.shiftedDepth; linarith⟩

theorem hasUniformDerivBounds_snd_add_smul (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => i.point.2 + (β : ℂ) * (realFourSpaceToComplexPair x).2) := by
  obtain ⟨RK, hRK⟩ := h.isCompact_baseSet.isBounded.exists_norm_le
  set L : RealFourSpace →L[ℝ] ℂ := β • secondComplexCoord
  have := hasUniformDerivBounds_const_add_clm k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i => i.point.2) (fun _ => L)
    ⟨max RK 0 + 3 * ‖L‖, fun i => ⟨by simp only [Pi.one_apply, mul_one]; nlinarith [le_max_right RK 0, norm_nonneg L],
      fun x hx => by
        simp only [Pi.one_apply, mul_one]
        have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx
        calc ‖i.point.2 + L x‖ ≤ ‖i.point.2‖ + ‖L‖ * ‖x‖ := (norm_add_le _ _).trans (by gcongr; exact L.le_opNorm x)
          _ ≤ max RK 0 + ‖L‖ * 2 := by gcongr; exact (hRK _ i.point_snd_mem).trans (le_max_left _ _)
          _ ≤ _ := by nlinarith [norm_nonneg L]⟩⟩ (fun _ => zero_le_one)
  convert this using 3 with i x
  simp [L, secondComplexCoord_apply, Complex.real_smul]

theorem hasUniformDerivBounds_comp_snd_add_smul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ)
    (F : TubeFace → ℂ → X) (hF : ∀ d, ∀ w ∈ K1, IsSmoothNear (F d) w) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => F i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2)) :=
  hasUniformDerivBounds_indexedComp_of_isCompact k _ (fun i : DeepPointIndex c K T1 S1 => i.face) F _ K1 h.isCompact_enlargedSet hF (hasUniformDerivBounds_snd_add_smul h k) (fun i x hx => h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx)

theorem CompactBoundConstants.isSmoothNear_rampedDepthCorrection (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (w : ℂ) (hw : w ∈ K1) :
    IsSmoothNear (rampedDepthCorrection c.initialDepth d) w := (h.admissible.isSmoothNear_rampedDepthCorrection d c.initialDepth h.admissible.one_le_initialDepth w (h.ne_zero_and_ne_one_of_mem_enlargedSet w hw).1 (h.ne_zero_and_ne_one_of_mem_enlargedSet w hw).2).1
theorem CompactBoundConstants.isSmoothNear_neighbourDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (d : TubeFace) (j : Fin 3) (w : ℂ) (hw : w ∈ K1) :
    IsSmoothNear (c.neighbourDepth d j) w := (h.admissible.isSmoothNear_rampedDepthCorrection d c.initialDepth h.admissible.one_le_initialDepth w (h.ne_zero_and_ne_one_of_mem_enlargedSet w hw).1 (h.ne_zero_and_ne_one_of_mem_enlargedSet w hw).2).2 j

theorem hasUniformDerivBounds_normalizedScaledDepth (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2) 1 (fun i x => normalizedScaledDepth c i.face i.point β x) := by
  set SB := fun _ : DeepPointIndex c K T1 S1 => ball (0 : RealFourSpace) 2
  have hA := hasUniformDerivBounds_const_add_clm k SB 1 (fun _ => (1 : ℝ)) (fun i => (-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM)
    ⟨1 + 6 * ‖firstCoordinateCLM‖, fun i => by
      have hm := one_le_faceMultiplicity_and_le_two i.face; have hr := h.admissible.radius_pos; have hr1 := h.admissible.radius_le
      have h1 : ‖(-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM‖ ≤ 2 * ‖firstCoordinateCLM‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos (by linarith) hr)]
        gcongr; nlinarith
      refine ⟨by simp only [Pi.one_apply, mul_one]; nlinarith [norm_nonneg firstCoordinateCLM], fun x hx => ?_⟩
      simp only [Pi.one_apply, mul_one]
      have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx
      calc ‖(1 : ℝ) + ((-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM) x‖ ≤ ‖(1 : ℝ)‖ + ‖(-(faceMultiplicity i.face * c.radius)) • firstCoordinateCLM‖ * ‖x‖ :=
            (norm_add_le _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ x)
        _ ≤ 1 + 2 * ‖firstCoordinateCLM‖ * 2 := by
            rw [norm_one]; gcongr
        _ ≤ _ := by nlinarith [norm_nonneg firstCoordinateCLM]⟩ (fun _ => zero_le_one)
  have hG := hasUniformDerivBounds_comp_snd_add_smul h k (fun d => rampedDepthCorrection c.initialDepth d) (fun d w hw => h.isSmoothNear_rampedDepthCorrection d w hw)
  have hG0 := hasUniformDerivBounds_const k SB 1 (fun i : DeepPointIndex c K T1 S1 => rampedDepthCorrection c.initialDepth i.face i.point.2)
    ⟨Gmax, fun i => by simpa [Real.norm_eq_abs] using h.abs_rampedDepthCorrection_le i.face _ (h.point_snd_mem i)⟩ (fun _ => zero_le_one)
  have hB0 := hasUniformDerivBounds_sub k SB 1 _ _ hG hG0
  have hB1 := hasUniformDerivBounds_smul k SB 1 _ (fun i : DeepPointIndex c K T1 S1 => faceMultiplicity i.face / i.shiftedDepth) hB0
  have hB := hasUniformDerivBounds_mono k SB _ 1 _ k SB hB1 le_rfl (fun _ => subset_rfl) ⟨2, by norm_num, fun i _ => by
    have hm := one_le_faceMultiplicity_and_le_two i.face; have ha := (h.le_shiftedDepth i).2
    rw [abs_of_pos (div_pos (by linarith) (by linarith))]; simp only [Pi.one_apply, mul_one]
    rw [div_le_iff₀ (by linarith)]; nlinarith⟩
  have := hasUniformDerivBounds_add k SB 1 _ _ hA hB
  convert this using 3 with i x
  simp only [normalizedScaledDepth, firstCoordinateCLM_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, DeepPointIndex.shiftedDepth]; ring

theorem normalizedScaledDepth_bounds (h : CompactBoundConstants c K K1 β T1 S1 Gmax Bmax) (i : DeepPointIndex c K T1 S1) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    |normalizedScaledDepth c i.face i.point β x - 1| ≤ 1 / 20 := by
  have hx2 : ‖x‖ < 2 := mem_ball_zero_iff.1 hx
  have h0 := abs_apply_zero_le_norm x
  have hm := one_le_faceMultiplicity_and_le_two i.face; have hr := h.admissible.radius_pos; have hr1 := h.admissible.radius_le
  have ha := h.le_shiftedDepth i
  have hg1 := h.abs_rampedDepthCorrection_le i.face _ (h.add_mul_snd_mem_enlargedSet _ i.point_snd_mem x hx)
  have hg2 := h.abs_rampedDepthCorrection_le i.face _ (h.point_snd_mem i)
  have hS := h.hundred_mul_correctionBound_add_one_le; have hG := h.correctionBound_nonneg; have hA1 := h.admissible.one_le_lengthOffset
  have e1 : |faceMultiplicity i.face * c.radius * x 0| ≤ 4 / 10 ^ 6 := by
    rw [abs_mul, abs_of_pos (mul_pos (by linarith) hr : 0 < faceMultiplicity i.face * c.radius)]
    calc faceMultiplicity i.face * c.radius * |x 0| ≤ 2 * (1 / 10 ^ 6) * 2 := by gcongr <;> linarith
      _ = 4 / 10 ^ 6 := by norm_num
  have e2 : |faceMultiplicity i.face / i.shiftedDepth * (rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth i.face i.point.2)| ≤ 1 / 25 := by
    have hapos : 0 < i.shiftedDepth := by linarith
    rw [abs_mul, abs_of_pos (div_pos (by linarith) hapos : 0 < faceMultiplicity i.face / i.shiftedDepth)]
    have : |rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth i.face i.point.2| ≤ 2 * Gmax :=
      (abs_sub _ _).trans (by linarith)
    calc faceMultiplicity i.face / i.shiftedDepth * |rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth i.face i.point.2|
        ≤ 2 / i.shiftedDepth * (2 * Gmax) := by gcongr; linarith
      _ ≤ 1 / 25 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hapos (by norm_num)]; nlinarith
  have : normalizedScaledDepth c i.face i.point β x - 1 = -(faceMultiplicity i.face * c.radius * x 0) +
      faceMultiplicity i.face / i.shiftedDepth * (rampedDepthCorrection c.initialDepth i.face (i.point.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth i.face i.point.2) := by
    simp only [normalizedScaledDepth, DeepPointIndex.shiftedDepth]; ring
  rw [this]
  calc _ ≤ |-(faceMultiplicity i.face * c.radius * x 0)| + _ := abs_add_le _ _
    _ ≤ 4 / 10 ^ 6 + 1 / 25 := by rw [abs_neg]; gcongr
    _ ≤ 1 / 20 := by norm_num

end
end MonopoleEquations.ScaledChartPotentialBounds
