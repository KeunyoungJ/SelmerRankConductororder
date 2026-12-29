import SelmerRank.HigherHilbertWitness
import SelmerRank.HigherHilbertDual

/-! Local coordinates and characters with the selected places retained. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField IsDedekindDomain Multiplicative
open scoped NumberField Classical nonZeroDivisors
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] [NumberField K]
variable (good : FinitePrime K → Prop) (goodArch : InfinitePlace K → Prop)
variable (S : Finset (FinitePrime K))

def hilbertCoordinates (d : Kˣ) : HilbertProduct S :=
  (fun v => if good v.val then squareClass (finiteUnitsMap v.val d) else 1,
    fun w => if goodArch w.val then ofAdd (archHilbertBit w.val (-1) d) else 1)

def finiteCoordinate (d : Kˣ) (v : S) : HilbertProduct S →* Multiplicative (ZMod 2) :=
  if good v.val then
    (localBitCharacter v.val (finiteUnitsMap v.val d)).comp
      ((Pi.evalMonoidHom (fun w : S => SquareClasses (LocalField w.val)) v).comp (MonoidHom.fst _ _))
  else 1

def archCoordinate (d : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    HilbertProduct S →* Multiplicative (ZMod 2) :=
  if goodArch w.val ∧ w.val.embedding_of_isReal w.property d.val < 0 then
    (Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)
  else 1

def hilbertRow (d : Kˣ) : HilbertProduct S →* Multiplicative (ZMod 2) where
  toFun x := (∏ v : S, finiteCoordinate good S d v x) * ∏ w, archCoordinate goodArch S d w x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,Finset.prod_mul_distrib]; ac_rfl

theorem finite_coordinate_eval (d a : Kˣ) (v : S) :
    finiteCoordinate good S d v (hilbertCoordinates good goodArch S a) =
      ofAdd (if good v.val then finiteHilbertBit v.val d a else 0) := by
  by_cases h : good v.val
  · simp only [finiteCoordinate,hilbertCoordinates,MonoidHom.comp_apply,Pi.evalMonoidHom_apply,ite_eq_left h]
    change localBitCharacter v.val (finiteUnitsMap v.val d)
      (if good v.val then squareClass (finiteUnitsMap v.val a) else 1) = _
    rw [ite_eq_left h]
    exact local_bit_eval _ _ _
  · simp [finiteCoordinate,h]

theorem arch_coordinate_eval (d a : Kˣ) (w : {w : InfinitePlace K // w.IsReal}) :
    archCoordinate goodArch S d w (hilbertCoordinates good goodArch S a) =
      ofAdd (if goodArch w.val then archHilbertBit w.val d a else 0) := by
  by_cases hw : goodArch w.val
  · rw [ite_eq_left hw,archHilbertBit_real w.val w.property]
    by_cases hd : w.val.embedding_of_isReal w.property d.val < 0
    · rw [archCoordinate,ite_eq_left ⟨hw,hd⟩]
      change (if goodArch w.val then ofAdd (archHilbertBit w.val (-1) a) else 1) = _
      rw [ite_eq_left hw,archHilbertBit_real w.val w.property]
      simp [hd]
    · simp [archCoordinate,hd]
  · simp [archCoordinate,hw]


theorem hilbert_row_eval (hS : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal) (d a : SquareSelmer S) :
    hilbertRow good goodArch S (squareSelmerRep S d)
      (hilbertCoordinates good goodArch S (squareSelmerRep S a)) =
    ofAdd ((∑ᶠ v, if good v then finiteHilbertBit v (squareSelmerRep S d) (squareSelmerRep S a) else 0) +
      ∑ w, if goodArch w then archHilbertBit w (squareSelmerRep S d) (squareSelmerRep S a) else 0) := by
  let f := fun v => if good v then finiteHilbertBit v (squareSelmerRep S d) (squareSelmerRep S a) else 0
  let g := fun w => if goodArch w then archHilbertBit w (squareSelmerRep S d) (squareSelmerRep S a) else 0
  have hf : Function.support f ⊆ ↑S := by
    intro v hv
    by_contra hn
    exact hv (by simp [f,hilbert_even_pair v (hS v hn) _ _ (square_selmer_even S d v hn)
      (square_selmer_even S a v hn)])
  have hg : ∑ w : {w : InfinitePlace K // w.IsReal}, g w.val = ∑ w, g w := by
    rw [←Finset.sum_subtype (Finset.univ.filter (fun w : InfinitePlace K => w.IsReal))
      (by simp) g]
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro w _ hw
      have hc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp (by simpa using hw)
      simp [g,archHilbertBit_complex w hc])
  change (∏ v : S, finiteCoordinate good S _ v _) * (∏ w, archCoordinate goodArch S _ w _) =
    ofAdd ((∑ᶠ v, f v) + ∑ w, g w)
  rw [finsum_eq_sum_of_support_subset f hf,← Finset.sum_coe_sort S f,←hg]
  simp only [finite_coordinate_eval,arch_coordinate_eval]
  rfl


theorem hilbert_row_single (d : Kˣ) (v : S) (hv : good v.val) (y : SquareClasses (LocalField v.val)) :
    hilbertRow good goodArch S d (Pi.mulSingle v y,1) =
      localBitCharacter v.val (finiteUnitsMap v.val d) y := by
  change (∏ w : S, finiteCoordinate good S d w (Pi.mulSingle v y,1)) *
    (∏ w, archCoordinate goodArch S d w (Pi.mulSingle v y,1)) = _
  have h (w : {w : InfinitePlace K // w.IsReal}) :
      archCoordinate goodArch S d w (Pi.mulSingle v y,1) = 1 := by
    unfold archCoordinate
    split
    · rfl
    · rfl
  simp only [h,Finset.prod_const_one,mul_one]
  rw [Finset.prod_eq_single_of_mem v (Finset.mem_univ v)]
  · rw [finiteCoordinate,ite_eq_left hv]
    change localBitCharacter v.val (finiteUnitsMap v.val d) (Pi.mulSingle (M:=fun w : S => SquareClasses (LocalField w.val)) v y v) = _
    rw [Pi.mulSingle_eq_same]
  · intro w _ hw
    unfold finiteCoordinate
    split
    · change localBitCharacter w.val (finiteUnitsMap w.val d) (Pi.mulSingle (M:=fun w : S => SquareClasses (LocalField w.val)) v y w) = _
      rw [Pi.mulSingle_eq_of_ne hw,map_one]
    · rfl

theorem hilbert_row_injective (h : DetectsSquares good S) :
    Function.Injective (fun a : SquareSelmer S => hilbertRow good goodArch S (squareSelmerRep S a)) := by
  intro a b he
  apply square_detection good S h a b
  intro v hv hg
  apply local_bit_separation
  ext y
  have ht := DFunLike.congr_fun he (Pi.mulSingle (⟨v,hv⟩ : S) y,1)
  exact (hilbert_row_single good goodArch S _ ⟨v,hv⟩ hg y).symm.trans
    (ht.trans (hilbert_row_single good goodArch S _ ⟨v,hv⟩ hg y))

theorem hilbert_coordinates_injective (h : DetectsSquares good S) :
    Function.Injective (fun a : SquareSelmer S => hilbertCoordinates good goodArch S (squareSelmerRep S a)) := by
  intro a b he
  apply square_detection good S h a b
  intro v hv hg
  have ht := congrFun (congrArg Prod.fst he) ⟨v,hv⟩
  simpa only [hilbertCoordinates,ite_eq_left hg] using ht


theorem hilbert_row_missing_finite (v : S) (hv : ¬good v.val) (d : Kˣ)
    (y : SquareClasses (LocalField v.val)) :
    hilbertRow good goodArch S d (Pi.mulSingle v y,1) = 1 := by
  change (∏ w : S, finiteCoordinate good S d w (Pi.mulSingle v y,1)) *
    (∏ w, archCoordinate goodArch S d w (Pi.mulSingle v y,1)) = _
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun w _ => ?_) (Finset.prod_eq_one fun w _ => ?_)).trans (one_mul _)
  · unfold finiteCoordinate
    split
    · rename_i hg
      have hw : w ≠ v := fun he => hv (he ▸ hg)
      change localBitCharacter w.val (finiteUnitsMap w.val d)
        (Pi.mulSingle (M:=fun u : S => SquareClasses (LocalField u.val)) v y w) = 1
      rw [Pi.mulSingle_eq_of_ne hw,map_one]
    · rfl
  · unfold archCoordinate
    split <;> rfl

theorem hilbert_row_missing_real (w : {w : InfinitePlace K // w.IsReal}) (hw : ¬goodArch w.val)
    (d : Kˣ) (y : Multiplicative (ZMod 2)) :
    hilbertRow good goodArch S d (1,Pi.mulSingle w y) = 1 := by
  change (∏ v : S, finiteCoordinate good S d v (1,Pi.mulSingle w y)) *
    (∏ u, archCoordinate goodArch S d u (1,Pi.mulSingle w y)) = _
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun v _ => ?_) (Finset.prod_eq_one fun u _ => ?_)).trans (one_mul _)
  · unfold finiteCoordinate
    split
    · change localBitCharacter v.val (finiteUnitsMap v.val d) 1 = 1
      exact map_one _
    · rfl
  · unfold archCoordinate
    split
    · rename_i hg
      have hu : u ≠ w := fun he => hw (he ▸ hg.1)
      change Pi.mulSingle (M:=fun _ => Multiplicative (ZMod 2)) w y u = 1
      exact Pi.mulSingle_eq_of_ne hu _
    · rfl


theorem hilbert_no_missing (hS : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal)
    (h : DetectsSquares good S)
    (hiso : ∀ d a : Kˣ, (∑ᶠ v, if good v then finiteHilbertBit v d a else 0) +
      (∑ w, if goodArch w then archHilbertBit w d a else 0) = 0) :
    (∀ v ∈ S, good v) ∧ (∀ w, w.IsReal → goodArch w) := by
  let : Finite (SquareSelmer S) :=
    powerSelmerFiniteness_proved (K:=K) S 2 S.finite_toSet (by decide)
  let : ∀ v : S, Finite (SquareClasses (LocalField v.val)) := fun v => localSquareClasses_finite v.val
  let : Finite (HilbertProduct S) := inferInstance
  have hr := binary_isotropic_surjective _ _ (hilbert_coordinates_injective good goodArch S h)
    (hilbert_row_injective good goodArch S h)
    (fun d a => (hilbert_row_eval good goodArch S hS d a).trans (congrArg ofAdd (hiso _ _)))
    (hilbert_product_bound S hS)
  constructor
  · intro v hv
    by_contra hn
    let t : S := ⟨v,hv⟩
    let y := squareClass (finiteUnitsMap v (globalUniformizer v))
    obtain ⟨a,ha⟩ := hr (Pi.mulSingle t y,1)
      (fun d => hilbert_row_missing_finite good goodArch S t hn (squareSelmerRep S d) y)
    have he := congrFun (congrArg Prod.fst ha) t
    simp only [hilbertCoordinates,Pi.mulSingle_eq_same] at he
    exact local_uniformizer_nonsquare v (he.symm.trans (ite_eq_right hn))
  · intro w hw
    by_contra hn
    let t : {w : InfinitePlace K // w.IsReal} := ⟨w,hw⟩
    let y := ofAdd (1:ZMod 2)
    obtain ⟨a,ha⟩ := hr (1,Pi.mulSingle t y)
      (fun d => hilbert_row_missing_real good goodArch S t hn (squareSelmerRep S d) y)
    have he := congrFun (congrArg Prod.snd ha) t
    simp only [hilbertCoordinates,Pi.mulSingle_eq_same] at he
    exact one_ne_zero (ofAdd.injective (he.symm.trans (ite_eq_right hn)))

theorem hilbert_good_everywhere
    (h : ∀ d a : Kˣ, (∑ᶠ v, if good v then finiteHilbertBit v d a else 0) +
      (∑ w, if goodArch w then archHilbertBit w d a else 0) = 0)
    (hex : ∀ d : Kˣ, squareClass d ≠ 1 → ∀ S : Finset (FinitePrime K),
      ∃ v ∉ S, good v ∧ squareClass (finiteUnitsMap v d) ≠ 1) :
    (∀ v, good v) ∧ (∀ w, w.IsReal → goodArch w) := by
  let T := integralPrimeSupport (6:𝓞 K) (by norm_num)
  have hp (U : Finset (FinitePrime K)) (hU : T ⊆ U) :
      (∀ v ∈ U, good v) ∧ (∀ w, w.IsReal → goodArch w) := by
    obtain ⟨S,hS,hd⟩ := square_witness_set good U hex
    have h₀ : ∀ v, v ∉ S → (6:𝓞 K) ∉ v.asIdeal := fun v hv he =>
      hv (hS (hU ((integralPrimeSupport_mem _ _ _).mpr he)))
    obtain ⟨hf,ha⟩ := hilbert_no_missing good goodArch S h₀ hd h
    exact ⟨fun v hv => hf v (hS hv),ha⟩
  exact ⟨fun v => (hp (insert v T) (Finset.subset_insert _ _)).1 v (Finset.mem_insert_self _ _),
    (hp T Finset.Subset.rfl).2⟩

end SelmerRank.HigherRecord
