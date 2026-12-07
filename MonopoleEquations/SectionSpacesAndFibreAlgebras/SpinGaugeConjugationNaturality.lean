import MonopoleEquations.SectionSpacesAndFibreAlgebras.SpinGaugeOperatorTuple
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SpinGaugeOperatorTuple

section
variable {A A' W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
def inj (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (i : Fin 4) : W →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => if j = i then ContinuousLinearMap.id ℝ W else 0
def bilinearOfComponents (T : Fin 4 → A →L[ℝ] A' →L[ℝ] W) : A →L[ℝ] A' →L[ℝ] CotangentTensor W :=
  ∑ i, ContinuousLinearMap.compL ℝ A' W (CotangentTensor W) (inj W i) ∘L T i
theorem bilinearOfComponents_apply (T : Fin 4 → A →L[ℝ] A' →L[ℝ] W) (a : A) (b : A') (i : Fin 4) :
    bilinearOfComponents T a b i = T i a b := by
  have h : bilinearOfComponents T a b = ∑ j, inj W j (T j a b) := by
    simp [bilinearOfComponents]
  have h2 : piLpProj W i (bilinearOfComponents T a b) = T i a b := by
    have h3 : ∀ x, (if i = x then ContinuousLinearMap.id ℝ W else 0 : W →L[ℝ] W) (T x a b) =
        if i = x then T x a b else 0 := by
      intro x; split_ifs <;> simp
    rw [h, map_sum]
    simp [inj, piLpCLM_apply, piLpProj_apply, h3]
  exact h2
theorem exists_bilinear_cotangentTensorMap (M : A →L[ℝ] W →L[ℝ] W') (F : A' →L[ℝ] CotangentTensor W) :
    ∃ β : A →L[ℝ] A' →L[ℝ] CotangentTensor W', ∀ a u, β a u = pullbackTensorMap 1 (M a) (F u) := by
  refine ⟨bilinearOfComponents fun i => M.bilinearComp (ContinuousLinearMap.id ℝ A) (piLpProj W i ∘L F), fun a u => ?_⟩
  ext1 i
  rw [bilinearOfComponents_apply, cotangentTensorMap_one_apply]; rfl
theorem cotangentTensorMap_naturality (O : RealFourSpace →L[ℝ] RealFourSpace) {T T' : W →L[ℝ] W'} {κ : W →L[ℝ] W} {κ' : W' →L[ℝ] W'}
    (h : ∀ v, T' (κ v) = κ' (T v)) (u : CotangentTensor W) :
    pullbackTensorMap 1 T' (pullbackTensorMap O κ u) = pullbackTensorMap O κ' (pullbackTensorMap 1 T u) := by
  ext1 i
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_apply, cotangentTensorMap_apply, map_sum]
  simp only [map_smul, h, cotangentTensorMap_one_apply]
theorem selfDualTensorMap_naturality [Fact FieldEquationTransitionCovariance] (p : ℍ) {T T' κ κ' : W →L[ℝ] W}
    (h : T' * κ = κ' * T) (u : SelfDualTensor W) :
    selfDualTensorMap 1 T' (selfDualTensorMap p κ u) = selfDualTensorMap p κ' (selfDualTensorMap 1 T u) := by
  have h1 := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp 1 p T' κ).1
  have h2 := ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp p 1 κ' T).1
  rw [one_mul] at h1
  rw [mul_one] at h2
  have h3 : T' ∘L κ = κ' ∘L T := h
  exact (congrArg (fun S => S u) (h1.trans (h3 ▸ h2.symm)) :)
def bilinearTensor (β : W →L[ℝ] W →L[ℝ] W') (u v : CotangentTensor W) : CotangentTensor (CotangentTensor W') :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => β (u i) (v j)
theorem bilinearTensor_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) {β : W →L[ℝ] W →L[ℝ] W'} {κ : W →L[ℝ] W} {κ' : W' →L[ℝ] W'}
    (h : ∀ v w, κ' (β v w) = β (κ v) (κ w)) (u v : CotangentTensor W) :
    bilinearTensor β (pullbackTensorMap O κ u) (pullbackTensorMap O κ v) = pullbackTensorMap O (pullbackTensorMap O κ') (bilinearTensor β u v) := by
  ext1 i
  rw [cotangentTensorMap_apply]
  ext1 j
  refine Eq.trans (?_ : β (pullbackTensorMap O κ u i) (pullbackTensorMap O κ v j) = _) (piLpProj_apply j _)
  rw [map_sum, cotangentTensorMap_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, smul_apply, piLpProj_apply, cotangentTensorMap_apply, cotangentTensorMap_apply, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, ← h]; rfl
theorem fst_principalSymbol_codiffSelfDualSymbol (T : CotangentTensor (CotangentTensor W)) : (principalSymbol (codiffSelfDualSymbol W) T).fst = -∑ i, T i i := by
  rw [← orthogonalSumFst_apply, principalSymbol_apply, map_sum, ← Finset.sum_neg_distrib]; rfl
theorem trace_cotangentTensorMap_leftRightMulCLM [Fact PrincipalSymbolEquivariance] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (κ : W →L[ℝ] W)
    (T : CotangentTensor (CotangentTensor W)) :
    ∑ i, pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) κ) T i i = κ (∑ i, T i i) := by
  have h := congrArg (fun S => (S T).fst) ((Fact.out : PrincipalSymbolEquivariance).codiffSymbol_equivariant κ hp hq).1
  change (principalSymbol (codiffSelfDualSymbol W) _).fst = κ (principalSymbol (codiffSelfDualSymbol W) T).fst at h
  rw [fst_principalSymbol_codiffSelfDualSymbol, fst_principalSymbol_codiffSelfDualSymbol, map_neg] at h
  exact neg_injective h
theorem orthogonalSum_ext {u v : OrthogonalSum W W'} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v :=
  congrArg (WithLp.toLp 2) (Prod.ext h1 h2 : u.ofLp = v.ofLp)
theorem mul_mul_mul_eq_of_mul_eq_one {R : Type} [Monoid R] {a b : R} (h : b * a = 1) (x : R) : a * x * b * a = a * x := by
  rw [mul_assoc, h, mul_one]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
def spinAction (k : SpinGaugeMonoid r s) : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (star k.1) (star k.2.1)
def actOnConfig (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (u : ConfigurationFibre r s V) : ConfigurationFibre r s V :=
  WithLp.toLp 2 (pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.fst, P.positiveAction k u.snd)
def actOnEquation (P : QuaternionicRepresentation r s V) (k : SpinGaugeMonoid r s) (u : EquationFibre r s V) : EquationFibre r s V :=
  WithLp.toLp 2 (selfDualTensorMap k.1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) u.fst, P.negativeAction k u.snd)

variable {P : QuaternionicRepresentation r s V} {k : SpinGaugeMonoid r s}
theorem ofGaugeAlgebra_mul_mul_star (g w : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * w * star g) = InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w) := by
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul_sub_star, star_mul, star_mul, star_star,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc g (star w)]
omit [FiniteDimensional ℝ V] in
theorem quaternionMul_groupAction_infinitesimalAction_comm (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (p : ℍ) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.quaternionMul p * P.groupAction g * P.infinitesimalAction ξ = P.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction g ξ) * (P.quaternionMul p * P.groupAction g) := by
  rw [mul_assoc, hP.groupAction_mul_infinitesimalAction hg, ← mul_assoc, ← hP.infinitesimalAction_mul_quaternionMul_comm, mul_assoc]

variable [Fact FibreAlgebraOperationsContinuousLinear]
theorem adjointPart_conjBySpinGauge_mul_adjointAction (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).adjointPart * InfinitesimalGaugeAlgebra.adjointAction k.2.2 = InfinitesimalGaugeAlgebra.adjointAction k.2.2 * w.adjointPart := by
  rw [adjointPart_conjBySpinGauge hP]; exact mul_mul_mul_eq_of_mul_eq_one (congrArg (fun z => z.2.1) (actionOperatorTuple_star_mul_self hP hk)) _
theorem positivePart_conjBySpinGauge_mul_positiveAction (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).positivePart * P.positiveAction k = P.positiveAction k * w.positivePart := by
  rw [positivePart_conjBySpinGauge hP]; exact mul_mul_mul_eq_of_mul_eq_one (congrArg (fun z => z.2.2.1) (actionOperatorTuple_star_mul_self hP hk)) _
theorem negativePart_conjBySpinGauge_mul_negativeAction (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V) :
    (conjBySpinGauge P k w).negativePart * P.negativeAction k = P.negativeAction k * w.negativePart := by
  rw [negativePart_conjBySpinGauge hP]; exact mul_mul_mul_eq_of_mul_eq_one (congrArg (fun z => z.2.2.2) (actionOperatorTuple_star_mul_self hP hk)) _
theorem toOperatorTuple_infinitesimalToFibreAlgebra (hP : P.IsQuaternionicUnitary) (ξ : InfinitesimalGaugeAlgebra r s) :
    toOperatorTuple (P.infinitesimalToFibreAlgebra ξ) = (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ, InfinitesimalGaugeAlgebra.bracket ξ, P.infinitesimalAction ξ, P.infinitesimalAction ξ) :=
  toOperatorTuple_ofOperatorTuple hP (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ, InfinitesimalGaugeAlgebra.bracket ξ, P.infinitesimalAction ξ, P.infinitesimalAction ξ)
theorem conjBySpinGauge_infinitesimalToFibreAlgebra (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    conjBySpinGauge P k (P.infinitesimalToFibreAlgebra ξ) = P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) := by
  have hg := snd_snd_mem_unitary hk
  have h : actionOperatorTuple P k * toOperatorTuple (P.infinitesimalToFibreAlgebra ξ) = toOperatorTuple (P.infinitesimalToFibreAlgebra (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ)) * actionOperatorTuple P k := by
    rw [toOperatorTuple_infinitesimalToFibreAlgebra hP, toOperatorTuple_infinitesimalToFibreAlgebra hP]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (quaternionMul_groupAction_infinitesimalAction_comm hP hg _ _) (quaternionMul_groupAction_infinitesimalAction_comm hP hg _ _)))
    · change k.2.2 * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) * k.2.2
      rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, mul_mul_mul_eq_of_mul_eq_one hg.1]
    · exact ContinuousLinearMap.ext fun η => InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary hg ξ η
  apply eq_of_toOperatorTuple_eq hP
  rw [toOperatorTuple_conjBySpinGauge hP, h, mul_assoc, actionOperatorTuple_mul_star_self hP hk, mul_one]
theorem ofGaugeAlgebra_gaugePart_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (w : FibreAlgebra r s V) :
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (conjBySpinGauge P k w).gaugePart = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (InfinitesimalGaugeAlgebra.ofGaugeAlgebra w.gaugePart) := by rw [gaugePart_conjBySpinGauge hP, ofGaugeAlgebra_mul_mul_star]
theorem adjointPart_conjBySpinGauge_adjointAction_apply (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V) (ξ : InfinitesimalGaugeAlgebra r s) :
    (conjBySpinGauge P k w).adjointPart (InfinitesimalGaugeAlgebra.adjointAction k.2.2 ξ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (w.adjointPart ξ) :=
  congrArg (fun S => S ξ) (adjointPart_conjBySpinGauge_mul_adjointAction hP hk w)
theorem actOnConfig_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) :
    (conjBySpinGauge P k w).actOnConfig (actOnConfig P k u) = actOnConfig P k (w.actOnConfig u) :=
  orthogonalSum_ext (cotangentTensorMap_naturality (spinAction k) (adjointPart_conjBySpinGauge_adjointAction_apply hP hk w) u.fst) (congrArg (fun S => S u.snd) (positivePart_conjBySpinGauge_mul_positiveAction hP hk w))
theorem actOnEquation_conjBySpinGauge [Fact FieldEquationTransitionCovariance] (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) (w : FibreAlgebra r s V)
    (u : EquationFibre r s V) : (conjBySpinGauge P k w).actOnEquation (actOnEquation P k u) = actOnEquation P k (w.actOnEquation u) :=
  orthogonalSum_ext (selfDualTensorMap_naturality k.1 (adjointPart_conjBySpinGauge_mul_adjointAction hP hk w) u.fst) (congrArg (fun S => S u.snd) (negativePart_conjBySpinGauge_mul_negativeAction hP hk w))
theorem negDerivMulStar_conjBySpinGauge (hP : P.IsQuaternionicUnitary) (hk : k ∈ unitary (SpinGaugeMonoid r s)) {C : FibreAlgebra r s V →L[ℝ] FibreAlgebra r s V}
    (hC : ∀ w, C w = conjBySpinGauge P k w) (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) :
    FibreAlgebra.negDerivMulStar (pullbackTensorMap (spinAction k) C τ) (C w) = actOnConfig P k (FibreAlgebra.negDerivMulStar τ w) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨g, hg⟩, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  have hb : ∀ w : FibreAlgebra r s V, ∃ T : FibreAlgebra r s V →L[ℝ] InfinitesimalGaugeAlgebra r s, (∀ z, T z = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra (z.gaugePart * star w.gaugePart)) :=
    fun w => ⟨-(InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)).flip (star w.gaugePart) ∘L g), fun z => by
      rw [← hg z]; rfl⟩
  choose T hT using hb
  have h1 : ∀ τ w, (FibreAlgebra.negDerivMulStar τ w : ConfigurationFibre r s V).fst = pullbackTensorMap 1 (T w) τ := fun τ w => by
    ext1 i; rw [cotangentTensorMap_one_apply, hT]; rfl
  refine orthogonalSum_ext ?_ (map_zero _).symm
  rw [h1]
  change _ = pullbackTensorMap (spinAction k) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (FibreAlgebra.negDerivMulStar τ w).fst
  rw [h1]
  refine cotangentTensorMap_naturality _ (fun z => ?_) τ
  rw [hT, hT, hC, hC, gaugePart_conjBySpinGauge hP, gaugePart_conjBySpinGauge hP, map_neg, ← ofGaugeAlgebra_mul_mul_star, star_mul, star_mul, star_star,
    ← mul_assoc, ← mul_assoc, mul_mul_mul_eq_of_mul_eq_one (snd_snd_mem_unitary hk).1, mul_assoc k.2.2 z.gaugePart]
end SpinGaugeOperatorTuple
end MonopoleEquations
