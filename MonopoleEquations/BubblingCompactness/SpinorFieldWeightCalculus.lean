import MonopoleEquations.BubblingCompactness.SquaredSpinorOperatorSmoothness
open scoped ContDiff Topology RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
namespace SpinorFieldWeight

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e : Frame} {U : Set RealFourSpace}
  {A : GaugePotential r s}

theorem contDiffOn_potential_apply (hA : ContDiffOn ℝ ∞ A U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => A y i) U :=
  (contDiffOn_piLp 2).1 hA i

theorem contDiffOn_fieldStrength_apply (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => fieldStrength e A x i j) U := by
  show ContDiffOn ℝ ∞ (fun x => e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k) U
  exact (((contDiffOn_directionalDeriv he i (contDiffOn_potential_apply hA j)).sub
    (contDiffOn_directionalDeriv he j (contDiffOn_potential_apply hA i))).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)).clm_apply (contDiffOn_potential_apply hA j))).sub
    (ContDiffOn.sum fun k _ => (contDiffOn_structureCoeff he i j k).smul (contDiffOn_potential_apply hA k))

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fieldStrength e A) U :=
  (contDiffOn_piLp 2).2 fun i => (contDiffOn_piLp 2).2 fun j => contDiffOn_fieldStrength_apply he hA i j

theorem contDiffOn_adjointConnection (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi' fun i => InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem contDiffOn_gaugeConnection_of_contDiffOn (P : QuaternionicRepresentation r s V) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (P.gaugeConnection A) U :=
  contDiffOn_pi' fun i => P.infinitesimalAction.contDiff.comp_contDiffOn (contDiffOn_potential_apply hA i)

theorem curvature_gaugeConnection (P : QuaternionicRepresentation r s V) (hL : P.BracketIdentities) (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U)
    {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (P.gaugeConnection A) x i j = P.infinitesimalAction (fieldStrength e A x i j) := by
  have h1 : e.directionalDeriv i (fun y => P.gaugeConnection A y j) x = P.infinitesimalAction (e.directionalDeriv i (fun y => A y j) x) :=
    directionalDeriv_continuousLinearMap_comp (f := fun y => A y j) i P.infinitesimalAction (differentiableAt_of_contDiffOn he.isOpen (contDiffOn_potential_apply hA j) hx)
  have h2 : e.directionalDeriv j (fun y => P.gaugeConnection A y i) x = P.infinitesimalAction (e.directionalDeriv j (fun y => A y i) x) :=
    directionalDeriv_continuousLinearMap_comp (f := fun y => A y i) j P.infinitesimalAction (differentiableAt_of_contDiffOn he.isOpen (contDiffOn_potential_apply hA i) hx)
  show _ = P.infinitesimalAction (e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [curvature, h1, h2, map_sub, map_add, map_sum, map_smul, hL.infinitesimalAction_bracket]
  rfl

theorem curvature_adjointConnection (hL : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket ξ * InfinitesimalGaugeAlgebra.bracket η - InfinitesimalGaugeAlgebra.bracket η * InfinitesimalGaugeAlgebra.bracket ξ)
    (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    curvature e (adjointConnection A) x i j = InfinitesimalGaugeAlgebra.bracket (fieldStrength e A x i j) := by
  have h1 : e.directionalDeriv i (fun y => adjointConnection A y j) x = InfinitesimalGaugeAlgebra.bracket (e.directionalDeriv i (fun y => A y j) x) :=
    directionalDeriv_continuousLinearMap_comp (f := fun y => A y j) i InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn he.isOpen (contDiffOn_potential_apply hA j) hx)
  have h2 : e.directionalDeriv j (fun y => adjointConnection A y i) x = InfinitesimalGaugeAlgebra.bracket (e.directionalDeriv j (fun y => A y i) x) :=
    directionalDeriv_continuousLinearMap_comp (f := fun y => A y i) j InfinitesimalGaugeAlgebra.bracket (differentiableAt_of_contDiffOn he.isOpen (contDiffOn_potential_apply hA i) hx)
  show _ = InfinitesimalGaugeAlgebra.bracket (e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
    InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  simp only [curvature, h1, h2, map_sub, map_add, map_sum, map_smul, hL]
  rfl
end

section
variable {ι W W' W₁ W₂ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  {F : FramedScaleFamily ι} {Γ : ι → Connection W} {s s' : ι → RealFourSpace → W} {w d : ℕ}

theorem hasWeight_congr [h : Fact HasWeightLinearityRules] (hs : F.HasWeight Γ s w d) (he : ∀ n, EqOn (s' n) (s n) (F.domain n)) :
    F.HasWeight Γ s' w d :=
  (h.out ι W W F Γ Γ).1 s s' w d hs he

theorem hasWeight_of_le_jetOrder [h : Fact HasWeightLinearityRules] (hs : F.HasWeight Γ s w d) {d' : ℕ} (hd : d ≤ d') : F.HasWeight Γ s w d' :=
  (h.out ι W W F Γ Γ).2.1 s w d d' hs hd

theorem hasWeight_add [h : Fact HasWeightLinearityRules] (hs : F.HasWeight Γ s w d) (hs' : F.HasWeight Γ s' w d) :
    F.HasWeight Γ (fun n x => s n x + s' n x) w d :=
  (h.out ι W W F Γ Γ).2.2.1 s s' w d hs hs'

theorem hasWeight_sum [h : Fact HasWeightLinearityRules] {κ : Type} (S : Finset κ) {f : κ → ι → RealFourSpace → W}
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) (hf : ∀ a ∈ S, F.HasWeight Γ (f a) w d) :
    F.HasWeight Γ (fun n x => ∑ a ∈ S, f a n x) w d :=
  (h.out ι W W F Γ Γ).2.2.2.1 κ S f w d hΓ hf

theorem hasWeight_map [h : Fact HasWeightLinearityRules] {Γ' : ι → Connection W'} (L : W →L[ℝ] W')
    (hΓ' : ∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) (hc : ∀ n x i v, Γ' n x i (L v) = L (Γ n x i v))
    (hs : F.HasWeight Γ s w d) : F.HasWeight Γ' (fun n x => L (s n x)) w d :=
  (h.out ι W W' F Γ Γ').2.2.2.2.1 L s w d hΓ' hc hs

theorem hasWeight_covariantDerivAlong [h : Fact HasWeightLinearityRules] (i : Fin 4) (hs : F.HasWeight Γ s w d) :
    F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (s n)) (w + 1) (d + 1) :=
  (h.out ι W W F Γ Γ).2.2.2.2.2 s w d i hs

theorem hasWeight_smul [Fact HasWeightLinearityRules] (c : ℝ) (hs : F.HasWeight Γ s w d) : F.HasWeight Γ (fun n x => c • s n x) w d :=
  hasWeight_congr (hasWeight_map (c • ContinuousLinearMap.id ℝ W) hs.contDiffOn_connection (by intro n x i v; simp) hs)
    (by intro n x _; simp)

theorem hasWeight_neg [Fact HasWeightLinearityRules] (hs : F.HasWeight Γ s w d) : F.HasWeight Γ (fun n x => -s n x) w d :=
  hasWeight_congr (hasWeight_smul (-1) hs) (by intro n x _; simp)

theorem hasWeight_sub [Fact HasWeightLinearityRules] (hs : F.HasWeight Γ s w d) (hs' : F.HasWeight Γ s' w d) :
    F.HasWeight Γ (fun n x => s n x - s' n x) w d :=
  hasWeight_congr (hasWeight_add hs (hasWeight_neg hs')) (by intro n x _; simp [sub_eq_add_neg])

theorem hasWeight_bilinear [h : Fact HasWeightBilinearRule] (B : W₁ →L[ℝ] W₂ →L[ℝ] W) {Γ₁ : ι → Connection W₁} {Γ₂ : ι → Connection W₂}
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n))
    (hc : ∀ n x i u v, Γ n x i (B u v) = B (Γ₁ n x i u) v + B u (Γ₂ n x i v))
    {s₁ : ι → RealFourSpace → W₁} {s₂ : ι → RealFourSpace → W₂} {w₁ w₂ : ℕ} (h1 : F.HasWeight Γ₁ s₁ w₁ d) (h2 : F.HasWeight Γ₂ s₂ w₂ d) :
    F.HasWeight Γ (fun n x => B (s₁ n x) (s₂ n x)) (w₁ + w₂) d :=
  h.out ι W₁ W₂ W F Γ₁ Γ₂ Γ B hΓ hc s₁ s₂ w₁ w₂ d h1 h2

theorem hasWeight_function_smul_map [Fact HasWeightBilinearRule] [Fact HasWeightLinearityRules] (L : W →L[ℝ] W) (hc : ∀ n x i v, Γ n x i (L v) = L (Γ n x i v))
    {f : ι → RealFourSpace → ℝ} {w₁ : ℕ} (hf : F.HasWeight (fun _ => (0 : Connection ℝ)) f w₁ d) (hs : F.HasWeight Γ s w d) :
    F.HasWeight Γ (fun n x => f n x • L (s n x)) (w₁ + w) d :=
  hasWeight_congr (hasWeight_bilinear ((ContinuousLinearMap.id ℝ ℝ).smulRight L) hs.contDiffOn_connection
    (by intro n x i u v; simp [hc]) hf hs) (by intro n x _; simp)
end

end SpinorFieldWeight
end MonopoleEquations
