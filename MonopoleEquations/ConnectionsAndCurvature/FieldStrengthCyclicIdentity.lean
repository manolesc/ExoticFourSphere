import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SelfDualFieldStrengthDivergence

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W} {x : RealFourSpace}

theorem differentiableAt_component {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : RealFourSpace → CotangentTensor V}
    (hw : DifferentiableAt ℝ w x) (j : Fin 4) : DifferentiableAt ℝ (fun y => w y j) x :=
  (piLpProj V j).differentiableAt.comp x hw

theorem covariantDerivAlong_cotangentTensor_two_apply {w : RealFourSpace → CotangentTensor (CotangentTensor W)} (hw : DifferentiableAt ℝ w x) (i j k : Fin 4) :
    covariantDerivAlong e ((Γ.cotangentTensor e).cotangentTensor e) i w x j k = covariantDerivAlong e Γ i (fun y => w y j k) x -
      ∑ m, e.connectionCoeff i j m x • w x m k - ∑ m, e.connectionCoeff i k m x • w x j m := by
  rw [covariantDerivAlong_cotangentTensor_apply hw, PiLp.sub_apply, covariantDerivAlong_cotangentTensor_apply (differentiableAt_component hw j)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  abel

theorem covariantDerivAlong_cotangentTensor_three_apply {w : RealFourSpace → CotangentTensor (CotangentTensor (CotangentTensor W))} (hw : DifferentiableAt ℝ w x) (i j k l : Fin 4) :
    covariantDerivAlong e (((Γ.cotangentTensor e).cotangentTensor e).cotangentTensor e) i w x j k l = covariantDerivAlong e Γ i (fun y => w y j k l) x -
      ∑ m, e.connectionCoeff i j m x • w x m k l - ∑ m, e.connectionCoeff i k m x • w x j m l -
      ∑ m, e.connectionCoeff i l m x • w x j k m := by
  rw [covariantDerivAlong_cotangentTensor_apply hw, PiLp.sub_apply, PiLp.sub_apply, covariantDerivAlong_cotangentTensor_two_apply (differentiableAt_component hw j)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  abel
end

section
variable {L : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]

def fieldStrengthOfJets (B : L →L[ℝ] L →L[ℝ] L) (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (p q : Fin 4) : L :=
  d p q - d q p + B (a p) (a q) - ∑ m, c p q m • a m

def directionalDerivFieldStrengthOfJets (B : L →L[ℝ] L →L[ℝ] L) (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L)
    (dd : Fin 4 → Fin 4 → Fin 4 → L) (c : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dc : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (p q r : Fin 4) : L :=
  dd p q r - dd p r q + B (d p q) (a r) + B (a q) (d p r) - ∑ m, dc p q r m • a m -
    ∑ m, c q r m • d p m

theorem cyclic_directionalDerivFieldStrengthOfJets_eq (B : L →L[ℝ] L →L[ℝ] L) (hanti : ∀ u v, B u v = -B v u)
    (hjac : ∀ u v w, B u (B v w) + B v (B w u) + B w (B u v) = 0)
    (a : Fin 4 → L) (d : Fin 4 → Fin 4 → L) (dd : Fin 4 → Fin 4 → Fin 4 → L)
    (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (dc : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4)
    (hdd : ∀ p q r, dd p q r - dd q p r = ∑ m, c p q m • d m r)
    (hJ : ∀ l, dc k i j l + dc i j k l + dc j k i l =
      ∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l)) :
    (directionalDerivFieldStrengthOfJets B a d dd c dc i j k + B (a i) (fieldStrengthOfJets B a d c j k)) +
      (directionalDerivFieldStrengthOfJets B a d dd c dc j k i + B (a j) (fieldStrengthOfJets B a d c k i)) +
      (directionalDerivFieldStrengthOfJets B a d dd c dc k i j + B (a k) (fieldStrengthOfJets B a d c i j)) =
    ∑ m, (c i j m • fieldStrengthOfJets B a d c m k + c j k m • fieldStrengthOfJets B a d c m i + c k i m • fieldStrengthOfJets B a d c m j) := by
  have e1 : ∀ p q r, ∑ m, ∑ l, (c p q m * c m r l) • a l = ∑ l, (∑ m, c p q m * c m r l) • a l := by
    intro p q r; rw [Finset.sum_comm]; simp [Finset.sum_smul]
  have hJv : ∑ m, dc k i j m • a m + ∑ m, dc i j k m • a m + ∑ m, dc j k i m • a m =
      ∑ m, ∑ l, (c i j m * c m k l) • a l + ∑ m, ∑ l, (c j k m * c m i l) • a l +
        ∑ m, ∑ l, (c k i m * c m j l) • a l := by
    calc _ = ∑ l, (dc k i j l + dc i j k l + dc j k i l) • a l := by
          simp [add_smul, Finset.sum_add_distrib]
      _ = ∑ l, (∑ m, (c i j m * c m k l + c j k m * c m i l + c k i m * c m j l)) • a l := by
          simp_rw [hJ]
      _ = _ := by rw [e1, e1, e1]; simp [Finset.sum_add_distrib, add_smul]
  have hJv' : ∑ m, dc k i j m • a m = (∑ m, ∑ l, (c i j m * c m k l) • a l +
      ∑ m, ∑ l, (c j k m * c m i l) • a l + ∑ m, ∑ l, (c k i m * c m j l) • a l) -
      ∑ m, dc i j k m • a m - ∑ m, dc j k i m • a m := by rw [← hJv]; abel
  have hAd : ∀ p q r, B (a r) (d p q) = -B (d p q) (a r) := fun _ _ _ => hanti _ _
  have hAA : ∀ p q r, ∑ m, c p q m • B (a r) (a m) = -∑ m, c p q m • B (a m) (a r) := by
    intro p q r; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [hanti (a r), smul_neg]
  have hJa : B (a i) (B (a j) (a k)) = -(B (a j) (B (a k) (a i)) + B (a k) (B (a i) (a j))) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hjac _ _ _)
  have d1 := sub_eq_iff_eq_add.mp (hdd i j k)
  have d2 := sub_eq_iff_eq_add.mp (hdd j k i)
  have d3 := sub_eq_iff_eq_add.mp (hdd k i j)
  simp only [fieldStrengthOfJets, directionalDerivFieldStrengthOfJets, map_sub, map_add, map_sum, map_smul, smul_sub, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [d1, d2, d3, hJv', hAA j k i, hAA k i j, hAA i j k, hJa]
  simp only [hAd]
  abel
end

section
variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} {x : RealFourSpace}

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  show e.directionalDeriv j (fun y => A y i) x - e.directionalDeriv i (fun y => A y j) x + InfinitesimalGaugeAlgebra.bracket (A x j) (A x i) -
      ∑ k, e.structureCoeff j i k x • A x k = -(e.directionalDeriv i (fun y => A y j) x - e.directionalDeriv j (fun y => A y i) x +
      InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) - ∑ k, e.structureCoeff i j k x • A x k)
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (A x j)]
  simp only [Frame.structureCoeff_swap e i j, neg_smul, Finset.sum_neg_distrib]
  abel

theorem contDiffOn_component (hA : ContDiffOn ℝ ∞ A U) (q : Fin 4) : ContDiffOn ℝ ∞ (fun y => A y q) U :=
  (piLpProj (InfinitesimalGaugeAlgebra r s) q).contDiff.comp_contDiffOn hA

theorem contDiffOn_fieldStrength (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fieldStrength e A) U := by
  unfold fieldStrength
  refine contDiffOn_toLp fun i => contDiffOn_toLp fun j => ?_
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_component hA j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_component hA i) j)).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_component hA i)).clm_apply (contDiffOn_component hA j))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_component hA k))

theorem directionalDeriv_fieldStrength_eq (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (p q r' : Fin 4) :
    e.directionalDeriv p (fun y => fieldStrength e A y q r') x =
      directionalDerivFieldStrengthOfJets InfinitesimalGaugeAlgebra.bracket (fun m => A x m) (fun p q => e.directionalDeriv p (fun y => A y q) x)
        (fun p q r' => e.directionalDeriv p (e.directionalDeriv q (fun y => A y r')) x) (fun p q m => e.structureCoeff p q m x)
        (fun p q r' m => e.directionalDeriv p (e.structureCoeff q r' m) x) p q r' := by
  have Dd : ∀ q r', DifferentiableAt ℝ (e.directionalDeriv q (fun z => A z r')) x := fun q r' =>
    he.differentiableAt (he.contDiffOn_directionalDeriv (contDiffOn_component hA r') q) hx
  have DA : ∀ q, DifferentiableAt ℝ (fun z => A z q) x := fun q => he.differentiableAt (contDiffOn_component hA q) hx
  have Dc : ∀ q r' m, DifferentiableAt ℝ (e.structureCoeff q r' m) x := fun q r' m => he.differentiableAt (he.contDiffOn_structureCoeff q r' m) hx
  have Dbr : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) x :=
    he.differentiableAt ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_component hA q)).clm_apply (contDiffOn_component hA r')) hx
  have Dsum : DifferentiableAt ℝ (fun y => ∑ m, e.structureCoeff q r' m y • A y m) x :=
    he.differentiableAt (ContDiffOn.sum (f := fun m y => e.structureCoeff q r' m y • A y m)
      fun m _ => (he.contDiffOn_structureCoeff q r' m).smul (contDiffOn_component hA m)) hx
  have hfun : (fun y => fieldStrength e A y q r') = fun y =>
      (e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y + InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) -
        ∑ m, e.structureCoeff q r' m y • A y m := rfl
  have D1 : DifferentiableAt ℝ
      (fun y => e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y) x := (Dd q r').sub (Dd r' q)
  have D2 : DifferentiableAt ℝ (fun y => e.directionalDeriv q (fun z => A z r') y - e.directionalDeriv r' (fun z => A z q) y +
      InfinitesimalGaugeAlgebra.bracket (A y q) (A y r')) x := D1.add Dbr
  rw [hfun, Frame.directionalDeriv_sub D2 Dsum, Frame.directionalDeriv_add D1 Dbr, Frame.directionalDeriv_sub (Dd q r') (Dd r' q),
    Frame.directionalDeriv_bilinear InfinitesimalGaugeAlgebra.bracket (DA q) (DA r'),
    Frame.directionalDeriv_sum (f := fun m y => e.structureCoeff q r' m y • A y m) Finset.univ (fun m _ => (Dc q r' m).smul (DA m)),
    Finset.sum_congr rfl fun m _ => Frame.directionalDeriv_smul (Dc q r' m) (DA m) p]
  simp only [directionalDerivFieldStrengthOfJets, Finset.sum_add_distrib]
  abel

theorem cyclic_covariantDerivAlong_fieldStrength_eq (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (i j k : Fin 4) :
    covariantDerivAlong e (adjointConnection A) i (fun y => fieldStrength e A y j k) x + covariantDerivAlong e (adjointConnection A) j (fun y => fieldStrength e A y k i) x +
      covariantDerivAlong e (adjointConnection A) k (fun y => fieldStrength e A y i j) x =
    ∑ m, (e.structureCoeff i j m x • fieldStrength e A x m k + e.structureCoeff j k m x • fieldStrength e A x m i +
      e.structureCoeff k i m x • fieldStrength e A x m j) := by
  have hJ : ∀ l, e.directionalDeriv k (e.structureCoeff i j l) x + e.directionalDeriv i (e.structureCoeff j k l) x + e.directionalDeriv j (e.structureCoeff k i l) x =
      ∑ m, (e.structureCoeff i j m x * e.structureCoeff m k l x + e.structureCoeff j k m x * e.structureCoeff m i l x + e.structureCoeff k i m x * e.structureCoeff m j l x) := by
    intro l
    have h := he.cyclic_sum_structureCoeff_eq_zero hx i j k l
    have s1 : ∀ p q a, ∑ m, e.structureCoeff p q m x * e.structureCoeff m a l x = -∑ m, e.structureCoeff p q m x * e.structureCoeff a m l x :=
      fun p q a => by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [Frame.structureCoeff_swap e a m l x]; ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s1, s1]
    linarith
  have key := cyclic_directionalDerivFieldStrengthOfJets_eq InfinitesimalGaugeAlgebra.bracket InfinitesimalGaugeAlgebra.bracket_anticomm InfinitesimalGaugeAlgebra.bracket_bracket_cyclic_sum_eq_zero (fun m => A x m)
    (fun p q => e.directionalDeriv p (fun y => A y q) x)
    (fun p q r' => e.directionalDeriv p (e.directionalDeriv q (fun y => A y r')) x) (fun p q m => e.structureCoeff p q m x)
    (fun p q r' m => e.directionalDeriv p (e.structureCoeff q r' m) x) i j k
    (fun p q r' => he.directionalDeriv_commutator (contDiffOn_component hA r') hx p q) hJ
  simp only [covariantDerivAlong, adjointConnection, directionalDeriv_fieldStrength_eq he hA hx]
  exact key

theorem cyclic_covariantDeriv_fieldStrength_eq_zero (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hx : x ∈ U) (i j k : Fin 4) :
    covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x i j k +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x j k i +
      covariantDeriv e (((adjointConnection A).cotangentTensor e).cotangentTensor e) (fieldStrength e A) x k i j = 0 := by
  have hF : DifferentiableAt ℝ (fieldStrength e A) x := he.differentiableAt (contDiffOn_fieldStrength he hA) hx
  simp only [covariantDeriv_apply, covariantDerivAlong_cotangentTensor_two_apply hF]
  have hE := cyclic_covariantDerivAlong_fieldStrength_eq he hA hx i j k
  have hL : ((∑ m, e.connectionCoeff i j m x • fieldStrength e A x m k + ∑ m, e.connectionCoeff i k m x • fieldStrength e A x j m) +
      (∑ m, e.connectionCoeff j k m x • fieldStrength e A x m i + ∑ m, e.connectionCoeff j i m x • fieldStrength e A x k m) +
      (∑ m, e.connectionCoeff k i m x • fieldStrength e A x m j + ∑ m, e.connectionCoeff k j m x • fieldStrength e A x i m)) =
      ∑ m, (e.structureCoeff i j m x • fieldStrength e A x m k + e.structureCoeff j k m x • fieldStrength e A x m i +
        e.structureCoeff k i m x • fieldStrength e A x m j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← e.connectionCoeff_sub_swap i j m x, ← e.connectionCoeff_sub_swap j k m x, ← e.connectionCoeff_sub_swap k i m x, fieldStrength_swap e A x m k,
      fieldStrength_swap e A x m j, fieldStrength_swap e A x m i]
    simp only [sub_smul, smul_neg]
    abel
  rw [← hL] at hE
  rw [← sub_eq_zero] at hE
  rw [← hE]
  abel
end

end SelfDualFieldStrengthDivergence
end MonopoleEquations
