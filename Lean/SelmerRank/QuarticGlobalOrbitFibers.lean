import SelmerRank.QuarticGlobalIntegralGroup

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Matrix MulOpposite
open scoped Classical NumberField MatrixGroups BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

/-- Integral models with smooth arrival at the prescribed non-bad
places of the discriminant support. -/
def quarticIntegralRecord (S B : Finset (FinitePrime K)) (f : BinaryQuartic K) : Prop :=
  ∀ v, ∃ hf : (f.map (algebraMap K (LocalField v))).IsLocalIntegral v,
    v∈S\B → localQuarticSmooth v _ hf

abbrev QuarticIntegralOrbitQuotient (f : BinaryQuartic K) (S B : Finset (FinitePrime K)) :=
  IntegralOrbitQuotient (globalQuarticIntegralSubgroup K) f (quarticIntegralRecord S B)

def quarticGlobalOrbitRepresentative (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) : GL (Fin 2) K :=
  (integralOrbitRepresentative (globalQuarticIntegralSubgroup K) f (quarticIntegralRecord S B) q).unop

theorem quarticGlobalOrbitRepresentative_spec (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) :
    f.transform (quarticGlobalOrbitRepresentative f S B q).val=q.out.val :=
  integralOrbitRepresentative_spec (globalQuarticIntegralSubgroup K) f _ q

def quarticGlobalOrbitCoset (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) (v : FinitePrime K) : LocalQuarticCoset v :=
  Quotient.mk (localProjectiveRightSetoid v)
    (GeneralLinearGroup.map (algebraMap K (LocalField v)) (quarticGlobalOrbitRepresentative f S B q)).val

theorem quarticGlobalOrbitCoset_injective (f : BinaryQuartic K) (S B : Finset (FinitePrime K)) :
    Function.Injective (quarticGlobalOrbitCoset f S B) := by
  intro q q' he
  apply integralOrbitRepresentative_eq (globalQuarticIntegralSubgroup K) f _
  intro v
  rw [unop_mul,unop_inv,map_mul,map_inv]
  exact localProjectiveRightRel_quotient v _ _ (Quotient.exact (congrFun he v))

theorem quarticGlobalOrbitCoset_admissible (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) (v : FinitePrime K) :
    quarticGlobalOrbitCoset f S B q v ∈ admissibleQuarticCosets v (f.map (algebraMap K (LocalField v))) := by
  let A := GeneralLinearGroup.map (algebraMap K (LocalField v)) (quarticGlobalOrbitRepresentative f S B q)
  have hA : A.val.det≠0 := A.det_ne_zero
  have he : (f.map (algebraMap K (LocalField v))).transform A.val =
      q.out.val.map (algebraMap K (LocalField v)) := by
    rw [← quarticGlobalOrbitRepresentative_spec f S B q,BinaryQuartic.map_transform]
    rfl
  refine ⟨A.val,hA,?_,rfl⟩
  rw [he]
  exact (q.out.property.2 v).choose

theorem quarticGlobalOrbitCoset_smooth (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) (v : FinitePrime K) (hv : v∈S\B) :
    quarticGlobalOrbitCoset f S B q v ∈ smoothAdmissibleQuarticCosets v (f.map (algebraMap K (LocalField v))) := by
  let A := GeneralLinearGroup.map (algebraMap K (LocalField v)) (quarticGlobalOrbitRepresentative f S B q)
  have hA : A.val.det≠0 := A.det_ne_zero
  have he : (f.map (algebraMap K (LocalField v))).transform A.val =
      q.out.val.map (algebraMap K (LocalField v)) := by
    rw [← quarticGlobalOrbitRepresentative_spec f S B q,BinaryQuartic.map_transform]
    rfl
  have hi : ((f.map (algebraMap K (LocalField v))).transform A.val).IsLocalIntegral v := by
    rw [he]
    exact (q.out.property.2 v).choose
  refine ⟨A.val,hA,hi,?_,rfl⟩
  revert hi
  rw [he]
  intro hi
  exact (q.out.property.2 v).choose_spec hv

theorem quarticGlobalOrbitCoset_mem_record (f : BinaryQuartic K) (S B : Finset (FinitePrime K))
    (q : QuarticIntegralOrbitQuotient f S B) (v : FinitePrime K) (hv : v∈S) :
    quarticGlobalOrbitCoset f S B q v ∈ quarticCosetsForRecord f B v := by
  by_cases hb : v∈B
  · rw [quarticCosetsForRecord,ite_eq_left hb]
    exact quarticGlobalOrbitCoset_admissible f S B q v
  · rw [quarticCosetsForRecord,ite_eq_right hb]
    exact quarticGlobalOrbitCoset_smooth f S B q v (Finset.mem_sdiff.mpr ⟨hv,hb⟩)

/-- For a fixed rational quartic orbit, the actual globally projectively
integral orbit quotient injects into the finite product of recorded local
cosets. Every unrecorded good place contributes the unique admissible coset. -/
theorem quarticGlobalOrbit_count_le (f : BinaryQuartic K) (hd : f.discInvariant≠0)
    (S B : Finset (FinitePrime K))
    (hf : ∀ v, (f.map (algebraMap K (LocalField v))).IsLocalIntegral v)
    (hs : ∀ v∉S, quarticLocalDiscOrder f v (hf v)=0)
    (htame : ∀ v∈S\B, (6:𝓞 K)∉v.asIdeal) :
    Finite (QuarticIntegralOrbitQuotient f S B) ∧
      Nat.card (QuarticIntegralOrbitQuotient f S B)≤Nat.card (∀ v : S, quarticCosetsForRecord f B v.val) := by
  let F := fun q : QuarticIntegralOrbitQuotient f S B => fun v : S=>
    (⟨quarticGlobalOrbitCoset f S B q v.val,quarticGlobalOrbitCoset_mem_record f S B q v.val v.property⟩ :
      quarticCosetsForRecord f B v.val)
  have hi : Function.Injective F := by
    intro q q' he
    apply quarticGlobalOrbitCoset_injective f S B
    funext v
    by_cases hv : v∈S
    · exact congrArg Subtype.val (congrFun he ⟨v,hv⟩)
    · let g := f.map (algebraMap K (LocalField v))
      have hd' : g.discInvariant≠0 := by rw [BinaryQuartic.map_discInvariant]; exact (map_ne_zero _).mpr hd
      have hc := admissibleQuarticCosets_good_card v g (hf v) hd' (hs v hv)
      have hsub : Subsingleton (admissibleQuarticCosets v g) := Nat.card_eq_one_iff_unique.mp hc |>.1
      exact congrArg Subtype.val (hsub.elim
        ⟨_,quarticGlobalOrbitCoset_admissible f S B q v⟩
        ⟨_,quarticGlobalOrbitCoset_admissible f S B q' v⟩)
  let (v : S) : Finite (quarticCosetsForRecord f B v.val) :=
    (quarticCosetsForRecord_card f hd B v.val (hf v.val)
      (fun hb=>htame _ (Finset.mem_sdiff.mpr ⟨v.property,hb⟩))).1
  let : Finite (QuarticIntegralOrbitQuotient f S B) := Finite.of_injective F hi
  exact ⟨inferInstance,Nat.card_le_card_of_injective F hi⟩

end SelmerRank
