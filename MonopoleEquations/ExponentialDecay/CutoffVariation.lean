import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CutoffVariation
open PlanarFieldEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem norm_sq_eq_norm_fst_sq_add_norm_snd_sq (x : OrthogonalSum W W') : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 x

theorem norm_le_norm_fst_add_norm_snd (x : OrthogonalSum W W') : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  have h := norm_sq_eq_norm_fst_sq_add_norm_snd_sq x
  have h1 := norm_nonneg x.fst
  have h2 := norm_nonneg x.snd
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h]; nlinarith [mul_nonneg h1 h2]

theorem norm_fst_le_norm_sum (x : OrthogonalSum W W') : ‖x.fst‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_norm_fst_sq_add_norm_snd_sq x]; nlinarith [sq_nonneg ‖x.snd‖]

theorem norm_snd_le_norm_sum (x : OrthogonalSum W W') : ‖x.snd‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_norm_fst_sq_add_norm_snd_sq x]; nlinarith [sq_nonneg ‖x.fst‖]

theorem norm_piLp_le_mul_of_forall_norm_le {n : ℕ} (x : PiLp 2 (fun _ : Fin n => W)) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖x i‖ ≤ a) :
    ‖x‖ ≤ n * a := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, a ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  refine h1.trans ?_
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hp
      nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem norm_piLp_apply_le {n : ℕ} (x : PiLp 2 (fun _ : Fin n => W)) (i : Fin n) : ‖x i‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x i
end

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem derivAlongReal_smul {φ : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hf : DifferentiableAt ℝ f z) : derivAlongReal (fun y => φ y • f y) z = φ z • derivAlongReal f z + derivAlongReal φ z • f z := by
  unfold derivAlongReal; rw [show (fun y => φ y • f y) = φ • f from rfl, fderiv_smul hφ hf]; simp
theorem derivAlongImag_smul {φ : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hf : DifferentiableAt ℝ f z) : derivAlongImag (fun y => φ y • f y) z = φ z • derivAlongImag f z + derivAlongImag φ z • f z := by
  unfold derivAlongImag; rw [show (fun y => φ y • f y) = φ • f from rfl, fderiv_smul hφ hf]; simp
end

theorem differentiableAt_fst_apply {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => (c y).fst j) z :=
  ((piLpProj GaugeAlgebra j).comp (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)).differentiableAt.comp z hc
theorem differentiableAt_snd_sum_comp {c : ℂ → FieldSpace} {z : ℂ} (hc : DifferentiableAt ℝ c z) :
    DifferentiableAt ℝ (fun y => (c y).snd) z :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).differentiableAt.comp z hc

abbrev cutoffVariation (χ : ℂ → ℝ) (v : ℂ → FieldSpace) : ℂ → FieldSpace := fun x => χ x • v x

theorem cutoffVariation_fst_apply (χ : ℂ → ℝ) (v : ℂ → FieldSpace) (x : ℂ) (i : Fin 4) : (cutoffVariation χ v x).fst i = χ x • (v x).fst i := rfl
theorem cutoffVariation_snd (χ : ℂ → ℝ) (v : ℂ → FieldSpace) (x : ℂ) : (cutoffVariation χ v x).snd = χ x • (v x).snd := rfl

theorem potentialRe_hyperbolicPlaneProductMetric (v : ℂ → FieldSpace) : potentialRe hyperbolicPlaneProductMetric v = fun x => (v x).fst 0 := by
  funext x; simp [potentialRe, hyperbolicPlaneProductMetric]
theorem potentialIm_hyperbolicPlaneProductMetric (v : ℂ → FieldSpace) : potentialIm hyperbolicPlaneProductMetric v = fun x => (v x).fst 2 := by
  funext x; simp [potentialIm, hyperbolicPlaneProductMetric]

theorem adjointCovDerivRe_smul (c : ℂ → FieldSpace) {χ : ℂ → ℝ} {f : ℂ → GaugeAlgebra} {z : ℂ} (hχ : DifferentiableAt ℝ χ z)
    (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivRe hyperbolicPlaneProductMetric c (fun x => χ x • f x) z = χ z • adjointCovDerivRe hyperbolicPlaneProductMetric c f z + derivAlongReal χ z • f z := by
  simp only [adjointCovDerivRe, derivAlongReal_smul hχ hf, map_smul, smul_add]; abel
theorem adjointCovDerivIm_smul (c : ℂ → FieldSpace) {χ : ℂ → ℝ} {f : ℂ → GaugeAlgebra} {z : ℂ} (hχ : DifferentiableAt ℝ χ z)
    (hf : DifferentiableAt ℝ f z) :
    adjointCovDerivIm hyperbolicPlaneProductMetric c (fun x => χ x • f x) z = χ z • adjointCovDerivIm hyperbolicPlaneProductMetric c f z + derivAlongImag χ z • f z := by
  simp only [adjointCovDerivIm, derivAlongImag_smul hχ hf, map_smul, smul_add]; abel
theorem scaledChiralOperator_smul (c : ℂ → FieldSpace) {χ : ℂ → ℝ} {f : ℂ → MatterSpace} {z : ℂ} (hχ : DifferentiableAt ℝ χ z)
    (hf : DifferentiableAt ℝ f z) :
    scaledChiralOperator hyperbolicPlaneProductMetric c (fun x => χ x • f x) z = χ z • scaledChiralOperator hyperbolicPlaneProductMetric c f z + (derivAlongReal χ z • f z - derivAlongImag χ z • imaginaryUnitAction 1 (f z)) := by
  simp only [scaledChiralOperator, matterCovDerivRe, matterCovDerivIm, derivAlongReal_smul hχ hf, derivAlongImag_smul hχ hf, map_smul, map_add]
  module

theorem deformationMassPart_smul_fst_snd (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (a : ℝ) (w : FieldSpace) :
    (deformationMassPart t Φ (a • w)).fst.snd = a • (deformationMassPart t Φ w).fst.snd := by
  refine PiLp.ext fun k => ?_
  show -(2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k Φ (a • w.snd)) = a • (-(2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k Φ w.snd))
  simp only [map_smul]; module
theorem deformationMassPart_smul_snd (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (a : ℝ) (w : FieldSpace) :
    (deformationMassPart t Φ (a • w)).snd = a • (deformationMassPart t Φ w).snd := by
  show ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (a • w.fst i) Φ) = a • ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (w.fst i) Φ)
  simp only [map_smul, smul_apply, Finset.smul_sum]

theorem quadraticPart_smul (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (v : FieldSpace) : quadraticPart t (a • v) = (a ^ 2) • quadraticPart t v := by
  have hT : (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket ((a • v).fst i) ((a • v).fst j) : CotangentTensor (CotangentTensor GaugeAlgebra)) =
      (a ^ 2) • (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j) : CotangentTensor (CotangentTensor GaugeAlgebra)) := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    show InfinitesimalGaugeAlgebra.bracket (a • v.fst i) (a • v.fst j) = (a ^ 2) • InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j)
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  have hM : bifundamentalDoubletFirstRep.scaledMomentMap t (a • v).snd (a • v).snd = (a ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap t v.snd v.snd := by
    refine PiLp.ext fun k => ?_
    show InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k (a • v.snd) (a • v.snd)) = (a ^ 2) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k v.snd v.snd)
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  have hS : ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction ((a • v).fst i) (a • v).snd) =
      (a ^ 2) • ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (v.fst i) v.snd) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a • v.fst i) (a • v.snd)) = _
    simp only [map_smul, smul_apply, smul_smul]; congr 1; ring
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · show (1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ _) - bifundamentalDoubletFirstRep.scaledMomentMap t (a • v).snd (a • v).snd =
      (a ^ 2) • ((1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ _) - bifundamentalDoubletFirstRep.scaledMomentMap t v.snd v.snd)
    rw [hT, hM, map_smul, map_smul, smul_sub, smul_comm]
  · exact hS

theorem exists_norm_quadraticPart_le (t : GaugeFactor 2 2 → ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : FieldSpace, ‖quadraticPart t v‖ ≤ K * ‖v‖ ^ 2 := by
  set B := ‖(InfinitesimalGaugeAlgebra.bracket : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] GaugeAlgebra)‖ with hB
  set M := ∑ a : Fin 3, ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ with hM
  set S := ∑ i : Fin 4, ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ with hS
  set E := ‖selfDualComponents GaugeAlgebra‖ * ‖antisymmetrize GaugeAlgebra‖ with hE
  have hB0 : 0 ≤ B := norm_nonneg _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ E := by positivity
  refine ⟨E * (16 * B) + 3 * M + S, by positivity, fun v => ?_⟩
  have nf : ∀ i, ‖v.fst i‖ ≤ ‖v‖ := fun i => (norm_piLp_apply_le v.fst i).trans (norm_fst_le_norm_sum v)
  have ns : ‖v.snd‖ ≤ ‖v‖ := norm_snd_le_norm_sum v
  have hn : 0 ≤ ‖v‖ ^ 2 := by positivity
  have hbr : ∀ i j, ‖InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j)‖ ≤ B * ‖v‖ ^ 2 := fun i j => by
    calc ‖InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j)‖ ≤ B * ‖v.fst i‖ * ‖v.fst j‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ B * ‖v‖ * ‖v‖ := by gcongr <;> exact nf _
      _ = B * ‖v‖ ^ 2 := by ring
  have hT : ‖(WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j) : CotangentTensor (CotangentTensor GaugeAlgebra))‖ ≤
      16 * B * ‖v‖ ^ 2 := by
    have h1 := norm_piLp_le_mul_of_forall_norm_le (n := 4) (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j) : CotangentTensor (CotangentTensor GaugeAlgebra))
      (a := 4 * (B * ‖v‖ ^ 2)) (by positivity) (fun i => by
        have h2 := norm_piLp_le_mul_of_forall_norm_le (n := 4) (WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j) : CotangentTensor GaugeAlgebra)
          (a := B * ‖v‖ ^ 2) (by positivity) (fun j => hbr i j)
        simpa using h2)
    refine h1.trans (le_of_eq ?_); push_cast; ring
  have hA : ‖(1 / 2 : ℝ) • selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j)))‖ ≤
      E * (16 * B) * ‖v‖ ^ 2 := by
    rw [norm_smul]
    have h3 : ‖selfDualComponents GaugeAlgebra (antisymmetrize GaugeAlgebra (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (v.fst i) (v.fst j)))‖ ≤
        ‖selfDualComponents GaugeAlgebra‖ * (‖antisymmetrize GaugeAlgebra‖ * (16 * B * ‖v‖ ^ 2)) :=
      ((selfDualComponents GaugeAlgebra).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((antisymmetrize GaugeAlgebra).le_opNorm _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))) (norm_nonneg _))
    have h4 : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
    calc _ ≤ 1 * (‖selfDualComponents GaugeAlgebra‖ * (‖antisymmetrize GaugeAlgebra‖ * (16 * B * ‖v‖ ^ 2))) := by gcongr
      _ = _ := by rw [hE]; ring
  have hQ : ‖bifundamentalDoubletFirstRep.scaledMomentMap t v.snd v.snd‖ ≤ 3 * M * ‖v‖ ^ 2 := by
    have h1 := norm_piLp_le_mul_of_forall_norm_le (n := 3) (bifundamentalDoubletFirstRep.scaledMomentMap t v.snd v.snd) (a := M * ‖v‖ ^ 2) (by positivity) (fun a => by
      show ‖InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap a v.snd v.snd)‖ ≤ _
      calc ‖InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap a v.snd v.snd)‖ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap a v.snd v.snd‖ := (InfinitesimalGaugeAlgebra.couplingScale t).le_opNorm _
        _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v.snd‖ * ‖v.snd‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * (‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖ * ‖v‖ * ‖v‖) := by gcongr
        _ = (‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖) * ‖v‖ ^ 2 := by ring
        _ ≤ M * ‖v‖ ^ 2 := by
          gcongr
          exact Finset.single_le_sum (f := fun a : Fin 3 => ‖InfinitesimalGaugeAlgebra.couplingScale t‖ * ‖bifundamentalDoubletFirstRep.polarizedMomentMap a‖)
            (fun _ _ => by positivity) (Finset.mem_univ a))
    refine h1.trans (le_of_eq ?_); push_cast; ring
  have hD : ‖∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (v.fst i) v.snd)‖ ≤ S * ‖v‖ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [hS, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ‖bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (v.fst i) v.snd)‖ ≤ ‖bifundamentalDoubletFirstRep.symbol i‖ * ‖bifundamentalDoubletFirstRep.infinitesimalAction (v.fst i) v.snd‖ := (bifundamentalDoubletFirstRep.symbol i).le_opNorm _
      _ ≤ ‖bifundamentalDoubletFirstRep.symbol i‖ * (‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ‖v.fst i‖ * ‖v.snd‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ ‖bifundamentalDoubletFirstRep.symbol i‖ * (‖(bifundamentalDoubletFirstRep.infinitesimalAction : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ * ‖v‖ * ‖v‖) := by
        gcongr
        exact nf i
      _ = _ := by ring
  have hfin : ‖quadraticPart t v‖ ≤ ‖(quadraticPart t v).fst‖ + ‖(quadraticPart t v).snd‖ := norm_le_norm_fst_add_norm_snd _
  have h1 : ‖(quadraticPart t v).fst‖ ≤ E * (16 * B) * ‖v‖ ^ 2 + 3 * M * ‖v‖ ^ 2 := (norm_sub_le _ _).trans (add_le_add hA hQ)
  have h2 : ‖(quadraticPart t v).snd‖ ≤ S * ‖v‖ ^ 2 := hD
  nlinarith

section
variable [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties]

theorem hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1

theorem linearizedEquations_fst (t : GaugeFactor 2 2 → ℝ) {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hu : DifferentiableAt ℝ u z) :
    (linearizedEquations t hyperbolicPlaneProductMetric s u z).fst = (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).fst.snd + (deformationMassPart t (spinorField s z) (u z)).fst.snd :=
  congrArg (fun x : DeformationTarget => x.fst.snd) ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ t s u z trivial hs hu).2.1
theorem linearizedEquations_snd (t : GaugeFactor 2 2 → ℝ) {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hu : DifferentiableAt ℝ u z) :
    (linearizedEquations t hyperbolicPlaneProductMetric s u z).snd = (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).snd + (deformationMassPart t (spinorField s z) (u z)).snd :=
  congrArg (fun x : DeformationTarget => x.snd) ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ t s u z trivial hs hu).2.1

theorem deformationFirstOrderPart_fst_snd_zero {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z) :
    (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).fst.snd 0 = adjointCovDerivRe hyperbolicPlaneProductMetric s (firstFiberPotential u) z + derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z • firstFiberPotential u z + adjointCovDerivIm hyperbolicPlaneProductMetric s (secondFiberPotential u) z +
      derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z • secondFiberPotential u z - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential s z) (potentialRe hyperbolicPlaneProductMetric u z) - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential s z) (potentialIm hyperbolicPlaneProductMetric u z) := by
  have h := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 1) s u z trivial hs hu).2.2.2.2.1
  simpa [hyperbolicPlaneProductMetric] using h
theorem deformationFirstOrderPart_fst_snd_one {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z) :
    (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).fst.snd 1 = adjointCovDerivRe hyperbolicPlaneProductMetric s (potentialIm hyperbolicPlaneProductMetric u) z - adjointCovDerivIm hyperbolicPlaneProductMetric s (potentialRe hyperbolicPlaneProductMetric u) z +
      (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential s z) (firstFiberPotential u z) - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential s z) (secondFiberPotential u z)) := by
  have h := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 1) s u z trivial hs hu).2.2.2.1
  simpa [hyperbolicPlaneProductMetric] using h
theorem deformationFirstOrderPart_fst_snd_two {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z) :
    (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).fst.snd 2 = adjointCovDerivRe hyperbolicPlaneProductMetric s (secondFiberPotential u) z + derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z • secondFiberPotential u z - adjointCovDerivIm hyperbolicPlaneProductMetric s (firstFiberPotential u) z -
      derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z • firstFiberPotential u z - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential s z) (potentialRe hyperbolicPlaneProductMetric u z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential s z) (potentialIm hyperbolicPlaneProductMetric u z) := by
  have h := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 1) s u z trivial hs hu).2.2.2.2.2.1
  simpa [hyperbolicPlaneProductMetric] using h
theorem deformationFirstOrderPart_snd {s u : ℂ → FieldSpace} {z : ℂ} (hs : DifferentiableAt ℝ s z) (hu : DifferentiableAt ℝ u z) :
    (deformationFirstOrderPart hyperbolicPlaneProductMetric s u z).snd = scaledChiralOperator hyperbolicPlaneProductMetric s (spinorField u) z := by
  have h := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ (fun _ => 1) s u z trivial hs hu).2.2.2.2.2.2.1
  simpa [hyperbolicPlaneProductMetric] using h
end

section
variable [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties]
variable {s v : ℂ → FieldSpace} {χ : ℂ → ℝ} {z : ℂ}

theorem firstFiberPotential_cutoffVariation : firstFiberPotential (cutoffVariation χ v) = fun x => χ x • firstFiberPotential v x := rfl
theorem secondFiberPotential_cutoffVariation : secondFiberPotential (cutoffVariation χ v) = fun x => χ x • secondFiberPotential v x := rfl
theorem spinorField_cutoffVariation : spinorField (cutoffVariation χ v) = fun x => χ x • spinorField v x := rfl
theorem potentialRe_cutoffVariation : potentialRe hyperbolicPlaneProductMetric (cutoffVariation χ v) = fun x => χ x • potentialRe hyperbolicPlaneProductMetric v x := by rw [potentialRe_hyperbolicPlaneProductMetric, potentialRe_hyperbolicPlaneProductMetric]; rfl
theorem potentialIm_cutoffVariation : potentialIm hyperbolicPlaneProductMetric (cutoffVariation χ v) = fun x => χ x • potentialIm hyperbolicPlaneProductMetric v x := by rw [potentialIm_hyperbolicPlaneProductMetric, potentialIm_hyperbolicPlaneProductMetric]; rfl
theorem differentiableAt_potentialRe (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (potentialRe hyperbolicPlaneProductMetric v) z := by
  rw [potentialRe_hyperbolicPlaneProductMetric]; exact differentiableAt_fst_apply hv 0
theorem differentiableAt_potentialIm (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (potentialIm hyperbolicPlaneProductMetric v) z := by
  rw [potentialIm_hyperbolicPlaneProductMetric]; exact differentiableAt_fst_apply hv 2
theorem differentiableAt_firstFiberPotential (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (firstFiberPotential v) z := differentiableAt_fst_apply hv 1
theorem differentiableAt_secondFiberPotential (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (secondFiberPotential v) z := differentiableAt_fst_apply hv 3
theorem differentiableAt_spinorField (hv : DifferentiableAt ℝ v z) : DifferentiableAt ℝ (spinorField v) z := differentiableAt_snd_sum_comp hv

theorem linearizedEquations_cutoffVariation_fst_zero (t : GaugeFactor 2 2 → ℝ) (hs : DifferentiableAt ℝ s z) (hv : DifferentiableAt ℝ v z)
    (hχ : DifferentiableAt ℝ χ z) : (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 0 =
      χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 0 + (derivAlongReal χ z • firstFiberPotential v z + derivAlongImag χ z • secondFiberPotential v z) := by
  have hsc : DifferentiableAt ℝ (cutoffVariation χ v) z := hχ.smul hv
  have e1 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 0) (linearizedEquations_fst t hs hsc)
  have e2 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 0) (linearizedEquations_fst t hs hv)
  have hl : (deformationMassPart t (spinorField s z) (cutoffVariation χ v z)).fst.snd = χ z • (deformationMassPart t (spinorField s z) (v z)).fst.snd := deformationMassPart_smul_fst_snd _ _ _ _
  simp only [] at e1 e2
  rw [e1, e2, hl]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  rw [deformationFirstOrderPart_fst_snd_zero hs hsc, deformationFirstOrderPart_fst_snd_zero hs hv, firstFiberPotential_cutoffVariation, secondFiberPotential_cutoffVariation, potentialRe_cutoffVariation, potentialIm_cutoffVariation, adjointCovDerivRe_smul s hχ (differentiableAt_firstFiberPotential hv),
    adjointCovDerivIm_smul s hχ (differentiableAt_secondFiberPotential hv)]
  simp only [map_smul]
  module
theorem linearizedEquations_cutoffVariation_fst_one (t : GaugeFactor 2 2 → ℝ) (hs : DifferentiableAt ℝ s z) (hv : DifferentiableAt ℝ v z)
    (hχ : DifferentiableAt ℝ χ z) : (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 1 =
      χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 1 + (derivAlongReal χ z • potentialIm hyperbolicPlaneProductMetric v z - derivAlongImag χ z • potentialRe hyperbolicPlaneProductMetric v z) := by
  have hsc : DifferentiableAt ℝ (cutoffVariation χ v) z := hχ.smul hv
  have e1 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 1) (linearizedEquations_fst t hs hsc)
  have e2 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 1) (linearizedEquations_fst t hs hv)
  have hl : (deformationMassPart t (spinorField s z) (cutoffVariation χ v z)).fst.snd = χ z • (deformationMassPart t (spinorField s z) (v z)).fst.snd := deformationMassPart_smul_fst_snd _ _ _ _
  simp only [] at e1 e2
  rw [e1, e2, hl]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  rw [deformationFirstOrderPart_fst_snd_one hs hsc, deformationFirstOrderPart_fst_snd_one hs hv, firstFiberPotential_cutoffVariation, secondFiberPotential_cutoffVariation, potentialRe_cutoffVariation, potentialIm_cutoffVariation, adjointCovDerivRe_smul s hχ (differentiableAt_potentialIm hv),
    adjointCovDerivIm_smul s hχ (differentiableAt_potentialRe hv)]
  simp only [map_smul]
  module
theorem linearizedEquations_cutoffVariation_fst_two (t : GaugeFactor 2 2 → ℝ) (hs : DifferentiableAt ℝ s z) (hv : DifferentiableAt ℝ v z)
    (hχ : DifferentiableAt ℝ χ z) : (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 2 =
      χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 2 + (derivAlongReal χ z • secondFiberPotential v z - derivAlongImag χ z • firstFiberPotential v z) := by
  have hsc : DifferentiableAt ℝ (cutoffVariation χ v) z := hχ.smul hv
  have e1 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 2) (linearizedEquations_fst t hs hsc)
  have e2 := congrArg (fun y : SelfDualTensor GaugeAlgebra => y 2) (linearizedEquations_fst t hs hv)
  have hl : (deformationMassPart t (spinorField s z) (cutoffVariation χ v z)).fst.snd = χ z • (deformationMassPart t (spinorField s z) (v z)).fst.snd := deformationMassPart_smul_fst_snd _ _ _ _
  simp only [] at e1 e2
  rw [e1, e2, hl]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  rw [deformationFirstOrderPart_fst_snd_two hs hsc, deformationFirstOrderPart_fst_snd_two hs hv, firstFiberPotential_cutoffVariation, secondFiberPotential_cutoffVariation, potentialRe_cutoffVariation, potentialIm_cutoffVariation, adjointCovDerivRe_smul s hχ (differentiableAt_secondFiberPotential hv),
    adjointCovDerivIm_smul s hχ (differentiableAt_firstFiberPotential hv)]
  simp only [map_smul]
  module
theorem linearizedEquations_cutoffVariation_snd (t : GaugeFactor 2 2 → ℝ) (hs : DifferentiableAt ℝ s z) (hv : DifferentiableAt ℝ v z)
    (hχ : DifferentiableAt ℝ χ z) : (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).snd =
      χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).snd + (derivAlongReal χ z • spinorField v z - derivAlongImag χ z • imaginaryUnitAction 1 (spinorField v z)) := by
  have hsc : DifferentiableAt ℝ (cutoffVariation χ v) z := hχ.smul hv
  have hl : (deformationMassPart t (spinorField s z) (cutoffVariation χ v z)).snd = χ z • (deformationMassPart t (spinorField s z) (v z)).snd := deformationMassPart_smul_snd _ _ _ _
  rw [linearizedEquations_snd t hs hsc, linearizedEquations_snd t hs hv, hl, deformationFirstOrderPart_snd hs hsc, deformationFirstOrderPart_snd hs hv, spinorField_cutoffVariation, scaledChiralOperator_smul s hχ (differentiableAt_spinorField hv)]
  module
end

theorem norm_smul_add_smul_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (a b n : ℝ) (x y : W)
    (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) : ‖a • x + b • y‖ ≤ (|a| + |b|) * n := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
theorem norm_smul_sub_smul_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (a b n : ℝ) (x y : W)
    (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) : ‖a • x - b • y‖ ≤ (|a| + |b|) * n := by
  have := norm_smul_add_smul_le a (-b) n x y hx hy
  rwa [neg_smul, ← sub_eq_add_neg, abs_neg] at this

theorem le_one_add_mul_of_le {p n I : ℝ} (h : p ≤ n) (hI : 0 ≤ I) (hn : 0 ≤ n) : p ≤ (1 + I) * n := by
  nlinarith [mul_nonneg hI hn]
theorem le_one_add_mul_of_le_mul_of_le {q p n I : ℝ} (h1 : q ≤ I * p) (h2 : p ≤ n) (hI : 0 ≤ I) (hn : 0 ≤ n) : q ≤ (1 + I) * n := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hI]
theorem add_le_four_add_add_mul_add {a b I K X Y : ℝ} (ha : a ≤ (4 + I) * X) (hb : b ≤ K * Y) (hI : 0 ≤ I) (hK : 0 ≤ K)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) : a + b ≤ (4 + I + K) * (X + Y) := by
  nlinarith [mul_nonneg hK hX, mul_nonneg hI hY]

theorem norm_fieldEquations_cutoff_sub_smul_le [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] (t : GaugeFactor 2 2 → ℝ) {K : ℝ} (hK : ∀ v : FieldSpace, ‖quadraticPart t v‖ ≤ K * ‖v‖ ^ 2)
    (hK0 : 0 ≤ K) {s c : ℂ → FieldSpace} {χ : ℂ → ℝ} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (h0 : fieldEquations t hyperbolicPlaneProductMetric s z = 0) (hc : DifferentiableAt ℝ c z) (hχ : DifferentiableAt ℝ χ z) :
    ‖fieldEquations t hyperbolicPlaneProductMetric (fun x => s x + χ x • (c x - s x)) z - χ z • fieldEquations t hyperbolicPlaneProductMetric c z‖ ≤
      (4 + ‖imaginaryUnitAction 1‖ + K) * ((|derivAlongReal χ z| + |derivAlongImag χ z|) * ‖c z - s z‖ + |χ z ^ 2 - χ z| * ‖c z - s z‖ ^ 2) := by
  set v : ℂ → FieldSpace := fun x => c x - s x with hvd
  have hv : DifferentiableAt ℝ v z := hc.sub hs
  have hsc : DifferentiableAt ℝ (cutoffVariation χ v) z := hχ.smul hv
  have hcv : s + v = c := by funext x; simp [hvd]
  have e1 := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ t s v z trivial hs hv).1
  have e2 := ((Fact.out : LinearizationCoordFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ t s (cutoffVariation χ v) z trivial hs hsc).1
  rw [hcv] at e1
  have e3 : (fun x => s x + χ x • (c x - s x)) = s + cutoffVariation χ v := rfl
  have hq : quadraticPart t (cutoffVariation χ v z) = (χ z ^ 2) • quadraticPart t (v z) := quadraticPart_smul t _ _
  set L : EquationSpace := linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z - χ z • linearizedEquations t hyperbolicPlaneProductMetric s v z with hLd
  have key : fieldEquations t hyperbolicPlaneProductMetric (fun x => s x + χ x • (c x - s x)) z - χ z • fieldEquations t hyperbolicPlaneProductMetric c z =
      L + (χ z ^ 2 - χ z) • quadraticPart t (v z) := by
    rw [e3, e2, e1, h0, hq, hLd]; module
  set n := ‖v z‖ with hn
  set A := |derivAlongReal χ z| + |derivAlongImag χ z| with hA
  have hn0 : 0 ≤ n := norm_nonneg _
  have hA0 : 0 ≤ A := by positivity
  have nf : ∀ i, ‖(v z).fst i‖ ≤ n := fun i => (norm_piLp_apply_le (v z).fst i).trans (norm_fst_le_norm_sum (v z))
  have ns : ‖(v z).snd‖ ≤ n := norm_snd_le_norm_sum (v z)
  have nAt : ‖potentialRe hyperbolicPlaneProductMetric v z‖ ≤ n := by rw [potentialRe_hyperbolicPlaneProductMetric]; exact nf 0
  have nAh : ‖potentialIm hyperbolicPlaneProductMetric v z‖ ≤ n := by rw [potentialIm_hyperbolicPlaneProductMetric]; exact nf 2
  have L0 : ‖L.fst 0‖ ≤ A * n := by
    have : L.fst 0 = derivAlongReal χ z • firstFiberPotential v z + derivAlongImag χ z • secondFiberPotential v z := by
      show (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 0 - χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 0 = _
      rw [linearizedEquations_cutoffVariation_fst_zero t hs hv hχ]; abel
    rw [this]; exact norm_smul_add_smul_le _ _ _ _ _ (nf 1) (nf 3)
  have L1 : ‖L.fst 1‖ ≤ A * n := by
    have : L.fst 1 = derivAlongReal χ z • potentialIm hyperbolicPlaneProductMetric v z - derivAlongImag χ z • potentialRe hyperbolicPlaneProductMetric v z := by
      show (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 1 - χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 1 = _
      rw [linearizedEquations_cutoffVariation_fst_one t hs hv hχ]; abel
    rw [this]; exact norm_smul_sub_smul_le _ _ _ _ _ nAh nAt
  have L2 : ‖L.fst 2‖ ≤ A * n := by
    have : L.fst 2 = derivAlongReal χ z • secondFiberPotential v z - derivAlongImag χ z • firstFiberPotential v z := by
      show (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).fst 2 - χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).fst 2 = _
      rw [linearizedEquations_cutoffVariation_fst_two t hs hv hχ]; abel
    rw [this]; exact norm_smul_sub_smul_le _ _ _ _ _ (nf 3) (nf 1)
  have Lf : ‖L.fst‖ ≤ 3 * (A * n) := by
    have := norm_piLp_le_mul_of_forall_norm_le (n := 3) L.fst (a := A * n) (by positivity) (fun k => by
      fin_cases k
      · exact L0
      · exact L1
      · exact L2)
    simpa using this
  have hI0 : 0 ≤ ‖imaginaryUnitAction 1‖ := norm_nonneg _
  have Ls : ‖L.snd‖ ≤ A * ((1 + ‖imaginaryUnitAction 1‖) * n) := by
    have : L.snd = derivAlongReal χ z • spinorField v z - derivAlongImag χ z • imaginaryUnitAction 1 (spinorField v z) := by
      show (linearizedEquations t hyperbolicPlaneProductMetric s (cutoffVariation χ v) z).snd - χ z • (linearizedEquations t hyperbolicPlaneProductMetric s v z).snd = _
      rw [linearizedEquations_cutoffVariation_snd t hs hv hχ]; abel
    rw [this]
    refine norm_smul_sub_smul_le _ _ _ _ _ ?_ ?_
    · exact le_one_add_mul_of_le ns hI0 hn0
    · exact le_one_add_mul_of_le_mul_of_le ((imaginaryUnitAction 1).le_opNorm _) ns hI0 hn0
  have hLn : ‖L‖ ≤ (4 + ‖imaginaryUnitAction 1‖) * (A * n) := by
    calc ‖L‖ ≤ ‖L.fst‖ + ‖L.snd‖ := norm_le_norm_fst_add_norm_snd L
      _ ≤ 3 * (A * n) + A * ((1 + ‖imaginaryUnitAction 1‖) * n) := add_le_add Lf Ls
      _ = _ := by ring
  have hQ : ‖(χ z ^ 2 - χ z) • quadraticPart t (v z)‖ ≤ K * (|χ z ^ 2 - χ z| * n ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |χ z ^ 2 - χ z| * (K * n ^ 2) := mul_le_mul_of_nonneg_left (hK (v z)) (abs_nonneg _)
      _ = _ := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have hX : 0 ≤ A * n := by positivity
  have hY : 0 ≤ |χ z ^ 2 - χ z| * n ^ 2 := by positivity
  exact add_le_four_add_add_mul_add hLn hQ hI0 hK0 hX hY

theorem one_half_le_doubletCouplings {t₀ t' : ℝ} (h1 : 1 ≤ t₀) (h2 : 2 < t') (f : GaugeFactor 2 2) : 1 / 2 ≤ doubletCouplings t₀ t' f := by
  rcases f with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem couplingWeightedNormSq_nonneg {t₀ t' : ℝ} (h1 : 1 ≤ t₀) (h2 : 2 < t') (η : SelfDualTensor GaugeAlgebra) : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') η :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ =>
    div_nonneg (sq_nonneg _) (by linarith [one_half_le_doubletCouplings h1 h2 α.factor])

theorem couplingWeightedNormSq_le_two_mul_norm_sq {t₀ t' : ℝ} (h1 : 1 ≤ t₀) (h2 : 2 < t') (η : SelfDualTensor GaugeAlgebra) : couplingWeightedNormSq (doubletCouplings t₀ t') η ≤ 2 * ‖η‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have ht := one_half_le_doubletCouplings h1 h2 α.factor
  rw [Real.norm_eq_abs, sq_abs, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (η a α)]

end CutoffVariation
open CutoffVariation PlanarFieldEquations

theorem cutoffSeedEquationEstimate_holds [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] : CutoffSeedEquationEstimate := by
  intro t₀ t' h1 h2
  obtain ⟨K, hK0, hK⟩ := exists_norm_quadraticPart_le (doubletCouplings t₀ t')
  have hS : SeedReferenceProperties := Fact.out
  have hI0 : 0 ≤ ‖imaginaryUnitAction 1‖ := norm_nonneg _
  refine ⟨4 + ‖imaginaryUnitAction 1‖ + K, by positivity, fun y => ⟨?_, ?_⟩, fun m c z => ?_, fun c χ z hc hχ => ?_⟩
  · have := couplingWeightedNormSq_nonneg h1 h2 y.fst
    unfold equationWeightedNormSq; positivity
  · have := couplingWeightedNormSq_le_two_mul_norm_sq h1 h2 y.fst
    have e := norm_sq_eq_norm_fst_sq_add_norm_snd_sq y
    have : 0 ≤ ‖y‖ ^ 2 := by positivity
    unfold equationWeightedNormSq
    nlinarith
  · have a := couplingWeightedNormSq_nonneg h1 h2 (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z))
    have b := (QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp t₀ t' (c z).snd).2 h1 h2.le
    unfold planarDefectDensity; positivity
  · exact norm_fieldEquations_cutoff_sub_smul_le (doubletCouplings t₀ t') hK hK0 (hS.1.differentiable (by simp) z) (hS.2.2.2.2.1 t₀ t' z).1 hc hχ

instance instFactCutoffSeedEquationEstimate [Fact LinearizationCoordFormulas] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] :
    Fact CutoffSeedEquationEstimate := ⟨cutoffSeedEquationEstimate_holds⟩

end MonopoleEquations
