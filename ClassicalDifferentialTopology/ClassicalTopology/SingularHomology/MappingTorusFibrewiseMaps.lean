import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusBandCover
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Topology
open scoped ContinuousMap unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusOpenCover

open ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace

section

variable {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F'] (φ : F ≃ₜ F) (φ' : F' ≃ₜ F')
  (f : C(F, F')) (hf : Function.Semiconj f φ φ')

def semiconjCover (p : ProductCoveringSpace φ) : ProductCoveringSpace φ' := toCover φ' (f (p : F × ℝ).1, (p : F × ℝ).2)

@[simp] lemma semiconjCover_fst (p : ProductCoveringSpace φ) :
    ((semiconjCover φ φ' f p : ProductCoveringSpace φ') : F' × ℝ).1 = f (p : F × ℝ).1 := rfl
@[simp] lemma semiconjCover_snd (p : ProductCoveringSpace φ) :
    ((semiconjCover φ φ' f p : ProductCoveringSpace φ') : F' × ℝ).2 = (p : F × ℝ).2 := rfl

lemma continuous_semiconjCover : Continuous (semiconjCover φ φ' f) := by
  change Continuous fun p : F × ℝ => ((f p.1, p.2) : F' × ℝ); fun_prop

include hf in
lemma apply_symm_eq_symm_apply (x : F) : f (φ.symm x) = φ'.symm (f x) := by
  have h := hf (φ.symm x)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, Homeomorph.symm_apply_apply]

include hf in
lemma semiconjCover_deckGenerator (p : ProductCoveringSpace φ) :
    semiconjCover φ φ' f (deckGenerator φ p) = deckGenerator φ' (semiconjCover φ φ' f p) := by
  change toCover _ (f (φ.symm (p : F × ℝ).1), (p : F × ℝ).2 + 1) =
    toCover _ (φ'.symm (f (p : F × ℝ).1), (p : F × ℝ).2 + 1)
  rw [apply_symm_eq_symm_apply φ φ' f hf]

include hf in
lemma semiconjCover_deckGenerator_symm (p : ProductCoveringSpace φ) :
    semiconjCover φ φ' f ((deckGenerator φ).symm p) = (deckGenerator φ').symm (semiconjCover φ φ' f p) := by
  change toCover _ (f (φ (p : F × ℝ).1), (p : F × ℝ).2 - 1) = toCover _ (φ' (f (p : F × ℝ).1), (p : F × ℝ).2 - 1)
  rw [hf]

include hf in
lemma semiconjCover_vadd (n : ℤ) (p : ProductCoveringSpace φ) :
    semiconjCover φ φ' f (n +ᵥ p) = n +ᵥ semiconjCover φ φ' f p := by
  rw [vadd_eq_deckGenerator_zpow_apply, vadd_eq_deckGenerator_zpow_apply]
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, semiconjCover_deckGenerator φ φ' f hf]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def,
      Equiv.Perm.inv_def, semiconjCover_deckGenerator_symm φ φ' f hf]

def mapOfSemiconj : C(TwistedProductQuotient φ, TwistedProductQuotient φ') where
  toFun := Quotient.lift (fun p : ProductCoveringSpace φ => TwistedProductQuotient.mk φ' (semiconjCover φ φ' f p)) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    change TwistedProductQuotient.mk _ (semiconjCover φ φ' f (n +ᵥ b)) = _
    rw [semiconjCover_vadd φ φ' f hf]
    exact mk_vadd _ n _)
  continuous_toFun :=
    continuous_quot_lift _ ((TwistedProductQuotient.continuous_mk _).comp (continuous_semiconjCover φ φ' f))

@[simp] lemma mapOfSemiconj_mk (p : ProductCoveringSpace φ) :
    mapOfSemiconj φ φ' f hf (TwistedProductQuotient.mk φ p) = TwistedProductQuotient.mk φ' (semiconjCover φ φ' f p) := rfl

include hf in
lemma normalizeAt_semiconjCover (c : ℝ) (p : ProductCoveringSpace φ) :
    normalizeAt φ' c (semiconjCover φ φ' f p) = semiconjCover φ φ' f (normalizeAt φ c p) := by
  rw [normalizeAt, normalizeAt, semiconjCover_vadd φ φ' f hf]; rfl

lemma liftToCover_mapOfSemiconj (c : ℝ) (x : TwistedProductQuotient φ) :
    liftToCover φ' c (mapOfSemiconj φ φ' f hf x) = semiconjCover φ φ' f (liftToCover φ c x) := by
  induction x using Quotient.ind with
  | _ p => exact normalizeAt_semiconjCover φ φ' f hf c p

lemma liftToCover_mapOfSemiconj_fst (c : ℝ) (x : TwistedProductQuotient φ) :
    ((liftToCover φ' c (mapOfSemiconj φ φ' f hf x) : ProductCoveringSpace φ') : F' × ℝ).1 = f ((liftToCover φ c x : ProductCoveringSpace φ) : F × ℝ).1 := by
  rw [liftToCover_mapOfSemiconj]; rfl

lemma mapOfSemiconj_mem_band_iff (c a b : ℝ) (x : TwistedProductQuotient φ) :
    mapOfSemiconj φ φ' f hf x ∈ band φ' c a b ↔ x ∈ band φ c a b := by
  rw [mem_band_iff, mem_band_iff, liftToCover_mapOfSemiconj]; rfl

lemma band_subset_preimage_mapOfSemiconj (c a b : ℝ) :
    band φ c a b ⊆ mapOfSemiconj φ φ' f hf ⁻¹' band φ' c a b :=
  fun x hx => (mapOfSemiconj_mem_band_iff φ φ' f hf c a b x).mpr hx

lemma mapOfSemiconj_comp_fibreInclusion (c : ℝ) :
    (mapOfSemiconj φ φ' f hf).comp (fibreInclusion φ c) = (fibreInclusion φ' c).comp f := rfl

end

section

variable (F : Type*) [TopologicalSpace F]

lemma refl_vadd_fst (n : ℤ) (p : ProductCoveringSpace (Homeomorph.refl F)) :
    ((n +ᵥ p : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).1 = (p : F × ℝ).1 := by
  rw [vadd_eq_deckGenerator_zpow_apply]
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; rfl
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def]; rfl

lemma refl_vadd (n : ℤ) (p : ProductCoveringSpace (Homeomorph.refl F)) :
    n +ᵥ p = toCover (Homeomorph.refl F) ((p : F × ℝ).1, (p : F × ℝ).2 + n) :=
  Prod.ext (refl_vadd_fst F n p) (coe_vadd_snd _ n p)

def fibreProjection : C(TwistedProductQuotient (Homeomorph.refl F), F) where
  toFun := Quotient.lift (fun p : ProductCoveringSpace (Homeomorph.refl F) => (p : F × ℝ).1) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    exact refl_vadd_fst F n b)
  continuous_toFun := continuous_quot_lift _ (continuous_fst : Continuous fun p : F × ℝ => p.1)

@[simp] lemma fibreProjection_mk (p : ProductCoveringSpace (Homeomorph.refl F)) : fibreProjection F (TwistedProductQuotient.mk _ p) = (p : F × ℝ).1 := rfl

lemma fibreProjection_comp_fibreInclusion (c : ℝ) : (fibreProjection F).comp (fibreInclusion (Homeomorph.refl F) c) = ContinuousMap.id F := rfl

variable {F} in
lemma fibreProjection_comp_mapOfSemiconj {F' : Type*} [TopologicalSpace F'] (f : C(F, F')) :
    (fibreProjection F').comp (mapOfSemiconj (Homeomorph.refl F) (Homeomorph.refl F') f (fun _ => rfl)) =
      f.comp (fibreProjection F) := by
  ext x
  induction x using Quotient.ind with
  | _ p => rfl

def toProdAddCircle : C(TwistedProductQuotient (Homeomorph.refl F), F × AddCircle (1 : ℝ)) where
  toFun := Quotient.lift (fun p : ProductCoveringSpace (Homeomorph.refl F) => ((p : F × ℝ).1, (((p : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)))) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    refine Prod.ext (refl_vadd_fst F n b) ?_
    change ((((n +ᵥ b : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [coe_vadd_snd, coe_add_intCast])
  continuous_toFun := continuous_quot_lift _ (by
    change Continuous fun p : F × ℝ => ((p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ))) : F × AddCircle (1 : ℝ)); fun_prop)

def ofProdAddCircleFun (q : F × AddCircle (1 : ℝ)) : TwistedProductQuotient (Homeomorph.refl F) :=
  Quotient.liftOn' q.2 (fun t : ℝ => TwistedProductQuotient.mk (Homeomorph.refl F) (toCover _ (q.1, t))) (by
    intro a b h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp h)
    refine (TwistedProductQuotient.mk_eq_mk_iff _).mpr ⟨-k, ?_⟩
    rw [refl_vadd]
    have hk' : (k : ℝ) = -a + b := by simpa using hk
    change toCover _ (q.1, b + ((-k : ℤ) : ℝ)) = toCover _ (q.1, a)
    rw [Int.cast_neg, hk']
    congr 1; refine Prod.ext rfl ?_; change b + -(-a + b) = a; ring)

lemma ofProdAddCircleFun_coe (x : F) (t : ℝ) :
    ofProdAddCircleFun F (x, (t : AddCircle (1 : ℝ))) = TwistedProductQuotient.mk (Homeomorph.refl F) (toCover _ (x, t)) := rfl

lemma continuous_ofProdAddCircleFun : Continuous (ofProdAddCircleFun F) := by
  have hπ : IsOpenQuotientMap (Prod.map id ((↑) : ℝ → AddCircle (1 : ℝ)) : F × ℝ → F × AddCircle (1 : ℝ)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hπ.continuous_comp_iff]
  exact (TwistedProductQuotient.continuous_mk (Homeomorph.refl F)).comp (continuous_id : Continuous fun p : F × ℝ => p)

def prodAddCircleHomeomorph : F × AddCircle (1 : ℝ) ≃ₜ TwistedProductQuotient (Homeomorph.refl F) where
  toFun := ofProdAddCircleFun F
  invFun := toProdAddCircle F
  left_inv := by
    rintro ⟨x, τ⟩
    induction τ using QuotientAddGroup.induction_on with
    | H t => rfl
  right_inv := by
    intro x
    induction x using Quotient.ind with
    | _ p => rfl
  continuous_toFun := continuous_ofProdAddCircleFun F
  continuous_invFun := (toProdAddCircle F).continuous

@[simp] lemma prodAddCircleHomeomorph_apply_coe (x : F) (t : ℝ) :
    prodAddCircleHomeomorph F (x, (t : AddCircle (1 : ℝ))) = TwistedProductQuotient.mk (Homeomorph.refl F) (toCover _ (x, t)) := rfl

@[simp] lemma prodAddCircleHomeomorph_symm_mk (p : ProductCoveringSpace (Homeomorph.refl F)) :
    (prodAddCircleHomeomorph F).symm (TwistedProductQuotient.mk _ p) = ((p : F × ℝ).1, (((p : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ))) := rfl

lemma prodAddCircleHomeomorph_symm_comp_fibreInclusion (c : ℝ) :
    ((prodAddCircleHomeomorph F).symm : C(_, F × AddCircle (1 : ℝ))).comp (fibreInclusion (Homeomorph.refl F) c) =
      (ContinuousMap.id F).prodMk (ContinuousMap.const F ((c : ℝ) : AddCircle (1 : ℝ))) := rfl

variable {F} in
lemma mapOfSemiconj_comp_prodAddCircleHomeomorph {F' : Type*} [TopologicalSpace F'] (f : C(F, F')) :
    (mapOfSemiconj (Homeomorph.refl F) (Homeomorph.refl F') f (fun _ => rfl)).comp
        (prodAddCircleHomeomorph F : C(F × AddCircle (1 : ℝ), _)) =
      (prodAddCircleHomeomorph F' : C(F' × AddCircle (1 : ℝ), _)).comp (f.prodMap (ContinuousMap.id _)) := by
  ext ⟨x, τ⟩
  induction τ using QuotientAddGroup.induction_on with
  | H t => rfl

end

section

variable {F : Type*} [TopologicalSpace F] (g : C(AddCircle (1 : ℝ) × F, F))

def fibrewiseCoverMap (p : ProductCoveringSpace (Homeomorph.refl F)) : ProductCoveringSpace (Homeomorph.refl F) :=
  toCover _ (g (((p : F × ℝ).2 : ℝ), (p : F × ℝ).1), (p : F × ℝ).2)

lemma continuous_fibrewiseCoverMap : Continuous (fibrewiseCoverMap g) := by
  change Continuous fun p : F × ℝ => ((g (((p.2 : ℝ) : AddCircle (1 : ℝ)), p.1), p.2) : F × ℝ); fun_prop

lemma fibrewiseCoverMap_vadd (n : ℤ) (p : ProductCoveringSpace (Homeomorph.refl F)) :
    fibrewiseCoverMap g (n +ᵥ p) = n +ᵥ fibrewiseCoverMap g p := by
  rw [refl_vadd, refl_vadd, fibrewiseCoverMap, fibrewiseCoverMap]
  simp only [coe_toCover, coe_add_intCast]

def fibrewiseMap : C(TwistedProductQuotient (Homeomorph.refl F), TwistedProductQuotient (Homeomorph.refl F)) where
  toFun := Quotient.lift (fun p => TwistedProductQuotient.mk _ (fibrewiseCoverMap g p)) (by
    intro a b h
    obtain ⟨n, rfl⟩ := AddAction.orbitRel_apply.mp h
    change TwistedProductQuotient.mk _ (fibrewiseCoverMap g (n +ᵥ b)) = _
    rw [fibrewiseCoverMap_vadd]
    exact mk_vadd _ n _)
  continuous_toFun := continuous_quot_lift _ ((TwistedProductQuotient.continuous_mk _).comp (continuous_fibrewiseCoverMap g))

@[simp] lemma fibrewiseMap_mk (p : ProductCoveringSpace (Homeomorph.refl F)) :
    fibrewiseMap g (TwistedProductQuotient.mk _ p) = TwistedProductQuotient.mk _ (fibrewiseCoverMap g p) := rfl

lemma liftToCover_fibrewiseMap (c : ℝ) (x : TwistedProductQuotient (Homeomorph.refl F)) :
    liftToCover _ c (fibrewiseMap g x) = fibrewiseCoverMap g (liftToCover _ c x) := by
  induction x using Quotient.ind with
  | _ p =>
    change normalizeAt _ c (fibrewiseCoverMap g p) = fibrewiseCoverMap g (normalizeAt _ c p)
    rw [normalizeAt, normalizeAt, fibrewiseCoverMap_vadd]; rfl

lemma liftToCover_fibrewiseMap_snd (c : ℝ) (x : TwistedProductQuotient (Homeomorph.refl F)) :
    ((liftToCover _ c (fibrewiseMap g x) : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 =
      ((liftToCover _ c x : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 := by
  rw [liftToCover_fibrewiseMap]; rfl

lemma fibrewiseMap_mem_band_iff (c a b : ℝ) (x : TwistedProductQuotient (Homeomorph.refl F)) :
    fibrewiseMap g x ∈ band _ c a b ↔ x ∈ band _ c a b := by
  rw [mem_band_iff, mem_band_iff, liftToCover_fibrewiseMap_snd]

lemma band_subset_preimage_fibrewiseMap (c a b : ℝ) :
    band (Homeomorph.refl F) c a b ⊆ fibrewiseMap g ⁻¹' band _ c a b :=
  fun x hx => (fibrewiseMap_mem_band_iff g c a b x).mpr hx

def FibreSaturated (φ' : F ≃ₜ F) (c : ℝ) (S : Set (TwistedProductQuotient φ')) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ y, ((liftToCover φ' c y : ProductCoveringSpace φ') : F × ℝ).2 = ((liftToCover φ' c x : ProductCoveringSpace φ') : F × ℝ).2 → y ∈ S

lemma fibreSaturated_band (φ' : F ≃ₜ F) (c a b : ℝ) : FibreSaturated φ' c (band φ' c a b) := by
  intro x hx y hy; rw [mem_band_iff, hy]; exact hx

lemma fibreSaturated_bandAwayFromHalf_inter_bandAwayFromZero : FibreSaturated (Homeomorph.refl F) 0 (bandAwayFromHalf (Homeomorph.refl F) ∩ bandAwayFromZero (Homeomorph.refl F)) := by
  intro x hx y hy
  rw [bandAwayFromHalf_inter_bandAwayFromZero] at hx ⊢
  rcases hx with h | h
  · exact Or.inl (fibreSaturated_band _ 0 0 (1 / 2) h y hy)
  · exact Or.inr (fibreSaturated_band _ 0 (1 / 2) 1 h y hy)

lemma bandAwayFromHalf_inter_bandAwayFromZero_subset_band : bandAwayFromHalf (Homeomorph.refl F) ∩ bandAwayFromZero (Homeomorph.refl F) ⊆ band (Homeomorph.refl F) 0 0 (0 + 1) :=
  fun _ hx => band_subset_self _ zero_le_zero one_le_zero_add_one hx.2

variable {S : Set (TwistedProductQuotient (Homeomorph.refl F))}

lemma subset_preimage_fibrewiseMap {c : ℝ} (hS : FibreSaturated (Homeomorph.refl F) c S) : S ⊆ fibrewiseMap g ⁻¹' S :=
  fun x hx => hS hx _ (liftToCover_fibrewiseMap_snd g c x)

def fibrewiseMapRestrict {c : ℝ} (hS : FibreSaturated (Homeomorph.refl F) c S) : C(↥S, ↥S) :=
  ⟨fun x => ⟨fibrewiseMap g x.1, subset_preimage_fibrewiseMap g hS x.2⟩,
    ((fibrewiseMap g).continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] lemma fibrewiseMapRestrict_coe {c : ℝ} (hS : FibreSaturated (Homeomorph.refl F) c S) (x : ↥S) :
    ((fibrewiseMapRestrict g hS x : ↥S) : TwistedProductQuotient (Homeomorph.refl F)) = fibrewiseMap g x.1 := rfl

def fibrewiseMapRestrictHomotopy (hg : ∀ x, g (0, x) = x) {c : ℝ} (hS : FibreSaturated (Homeomorph.refl F) c S)
    (hSc : S ⊆ band (Homeomorph.refl F) c c (c + 1)) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥S) (fibrewiseMapRestrict g hS) where
  toFun sx := ⟨TwistedProductQuotient.mk (Homeomorph.refl F) (toCover _
      (g ((((sx.1 : ℝ) * ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)),
          ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).1),
        ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2)),
      hS sx.2.2 _ (by
        rw [liftToCover_mk_of_mem (Homeomorph.refl F) c (toCover (Homeomorph.refl F)
          (g ((((sx.1 : ℝ) * ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)),
              ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).1),
            ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2)) (liftToCover_snd_mem _ c sx.2.1)]
        rfl)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((TwistedProductQuotient.continuous_mk _).comp ?_) _
    have h1 : Continuous fun sx : I × ↥S => ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ) :=
      (continuousOn_liftToCover _ c).comp_continuous (continuous_subtype_val.comp continuous_snd) fun sx => hSc sx.2.2
    change Continuous fun sx : I × ↥S =>
      ((g ((((sx.1 : ℝ) * ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2 : ℝ) : AddCircle (1 : ℝ)),
          ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).1),
        ((liftToCover _ c sx.2.1 : ProductCoveringSpace (Homeomorph.refl F)) : F × ℝ).2) : F × ℝ)
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    change TwistedProductQuotient.mk _ (toCover _ (g ((((0 : ℝ) * _ : ℝ) : AddCircle (1 : ℝ)), _), _)) = x.1
    rw [zero_mul, QuotientAddGroup.mk_zero, hg]
    exact mk_liftToCover _ c x.1
  map_one_left x := by
    apply Subtype.ext
    change TwistedProductQuotient.mk _ (toCover _ (g ((((1 : ℝ) * _ : ℝ) : AddCircle (1 : ℝ)), _), _)) = fibrewiseMap g x.1
    rw [one_mul]
    conv_rhs => rw [← mk_liftToCover (Homeomorph.refl F) c x.1]
    rfl

lemma fibrewiseMapRestrict_homotopic_id (hg : ∀ x, g (0, x) = x) {c : ℝ} (hS : FibreSaturated (Homeomorph.refl F) c S)
    (hSc : S ⊆ band (Homeomorph.refl F) c c (c + 1)) :
    (fibrewiseMapRestrict g hS).Homotopic (ContinuousMap.id ↥S) :=
  ⟨(fibrewiseMapRestrictHomotopy g hg hS hSc).symm⟩

end

end MappingTorusOpenCover

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
