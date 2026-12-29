import SelmerRank.DivisionLimitPadic

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank
variable {G : Type} [AddCommGroup G]

theorem fg_free_projection [AddGroup.FG G] :
    ∃ π : G →+ (Fin (Module.finrank ℤ G) → ℤ), Function.Surjective π ∧ Finite π.ker := by
  let : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let T := Submodule.torsion ℤ G
  let Q := G ⧸ T
  let : Module.Finite ℤ Q := inferInstance
  let : Module.IsTorsionFree ℤ Q := inferInstance
  let : Module.Free ℤ Q := inferInstance
  let : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have hr : Module.finrank ℤ Q = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let e := (Module.finBasisOfFinrankEq ℤ Q hr).equivFun
  let π := e.toAddMonoidHom.comp T.mkQ.toAddMonoidHom
  refine ⟨π,e.surjective.comp T.mkQ_surjective,?_⟩
  let f : π.ker → T := fun x => ⟨x.val,by
    apply (Submodule.Quotient.mk_eq_zero (p:=T)).mp
    apply e.injective
    have hx : π x.val = 0 := x.property
    rw [e.map_zero]
    exact hx⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : T => z.val) he))

theorem fg_divisionLimit_equiv (p : ℕ) [Fact p.Prime] [AddGroup.FG G] :
    Nonempty (DivisionLimit G p ≃+ (Fin (Module.finrank ℤ G) → PadicDivisible p)) := by
  obtain ⟨π,hπ,hfin⟩ := fg_free_projection (G:=G)
  let : Finite π.ker := hfin
  exact ⟨AddEquiv.ofBijective (divisionLimitToPadic p π).toAddMonoidHom
    ⟨divisionLimitToPadic_injective p π hπ,divisionLimitToPadic_surjective p π hπ⟩⟩

instance padicPi_divisible (p : ℕ) [Fact p.Prime] (r : ℕ) :
    DivisibleBy (Fin r → PadicDivisible p) ℤ where
  div x n i := DivisibleBy.div (x i) n
  div_zero x := funext fun i => DivisibleBy.div_zero (x i)
  div_cancel x hn := funext fun i => DivisibleBy.div_cancel (x i) hn

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
variable (p : ℕ) [Fact p.Prime]

theorem infiniteSelmer_split_Kummer [AddGroup.FG W.toAffine.Point]
    (hdiv : ∀ i : ℕ, ∀ Q : GeometricPoints W, ∃ P, p^i • P = Q) :
    Nonempty (InfiniteSelmer W p ≃+
      (Fin (Module.finrank ℤ W.toAffine.Point) → PadicDivisible p) × primarySubgroup (PointSha W) p) := by
  let h : ∀ i : ℕ, DivisionPointInput W (p^i) := fun i P => hdiv i (rationalPointMap W P)
  obtain ⟨e⟩ := fg_divisionLimit_equiv (G:=W.toAffine.Point) p
  let D := Fin (Module.finrank ℤ W.toAffine.Point) → PadicDivisible p
  let f : D →+ InfiniteSelmer W p := (infiniteKummer p W h).toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hfinj : Function.Injective f := (infiniteKummer_injective p W h).comp e.symm.injective
  obtain ⟨r,hr⟩ := split_divisible_embedding f hfinj
  let s := (infiniteSelmerToPrimarySha W p).toAddMonoidHom
  have hs : Function.Surjective s := infiniteSelmerToPrimarySha_surjective W p hdiv
  have hrange : f.range = s.ker := by
    ext x
    change (∃ y, f y = x) ↔ x ∈ (infiniteSelmerToPrimarySha W p).ker
    rw [← infiniteKummer_range p W h]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e.symm y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨e y,by simp [f]⟩
  let t : r.ker →+ primarySubgroup (PointSha W) p := s.comp r.ker.subtype
  have ht : Function.Injective t := by
    intro x y he
    have hxy : x.val-y.val ∈ s.ker := by
      change s (x.val-y.val) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he
    rw [← hrange] at hxy
    obtain ⟨a,ha⟩ := hxy
    have he' : a = 0 := by
      have h' := congrArg r ha
      change r (f a) = r (x.val-y.val) at h'
      rw [show r (f a)=a from DFunLike.congr_fun hr a,map_sub,
        show r x.val=0 from x.property,show r y.val=0 from y.property,sub_self] at h'
      exact h'
    apply Subtype.ext
    rw [he',map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  have ht' : Function.Surjective t := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    let z := x-f (r x)
    have hz : r z = 0 := by
      change r (x-f (r x)) = 0
      rw [map_sub,show r (f (r x))=r x from DFunLike.congr_fun hr (r x),sub_self]
    refine ⟨⟨z,hz⟩,?_⟩
    have hf : s (f (r x)) = 0 := by
      change f (r x) ∈ s.ker
      rw [← hrange]
      exact ⟨r x,rfl⟩
    change s (x-f (r x)) = y
    rw [map_sub,hx,hf,sub_zero]
  exact ⟨(addEquivProdKer f r hr).trans ((AddEquiv.refl D).prodCongr (AddEquiv.ofBijective t ⟨ht,ht'⟩))⟩

def padicProductAppend (p : ℕ) [Fact p.Prime] (r d : ℕ) :
    ((Fin r → PadicDivisible p) × (Fin d → PadicDivisible p)) ≃+ (Fin (r+d) → PadicDivisible p) where
  toFun x := Fin.append x.1 x.2
  invFun x := (fun i => x (Fin.castAdd d i),fun i => x (Fin.natAdd r i))
  left_inv x := by simp [Fin.append_left,Fin.append_right]
  right_inv x := Fin.append_castAdd_natAdd
  map_add' x y := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left,Fin.append_right]

theorem infiniteSelmer_decomposition {K : Type} [Field K] [NumberField K]
    (hC : LocalConductorInput K) (hred : ReductionLawInput K) (hI : InertiaRestrictionInput K)
    (hG : GeometricMultiplicationInput K) (C : ℕ → ℕ → ℕ) (hf : FieldCountInput C)
    (E : IsoClass K) (p : ℕ) [Fact p.Prime] (hp : p ≤ 5) :
    ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
      Nonempty (primarySubgroup (PointSha (shortCurve E.out)) p ≃+ ((Fin d → PadicDivisible p) × A)) ∧
      Nonempty (InfiniteSelmer (shortCurve E.out) p ≃+ ((Fin (classRank K E+d) → PadicDivisible p) × A)) := by
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K (actualMordellWeil hC hred hI hG C hf) E
  have hdiv : ∀ i : ℕ, ∀ Q : GeometricPoints W, ∃ P, p^i • P=Q :=
    fun i => (hG E (p^i) (pow_pos (Fact.out : p.Prime).pos i)).1
  obtain ⟨e⟩ := infiniteSelmer_split_Kummer W p hdiv
  obtain ⟨d,A,hA,hfin,⟨e'⟩⟩ := primarySha_decomposition hC hred hI hG C hf E p hp
  refine ⟨d,A,hA,hfin,⟨e'⟩,?_⟩
  let r := classRank K E
  let D := Fin r → PadicDivisible p
  change Nonempty (InfiniteSelmer W p ≃+ ((Fin (r+d) → PadicDivisible p) × A))
  change InfiniteSelmer W p ≃+ D × primarySubgroup (PointSha W) p at e
  exact ⟨e.trans (((AddEquiv.refl D).prodCongr e').trans ((AddEquiv.prodAssoc : (D × (Fin d → PadicDivisible p)) × A ≃+ D × ((Fin d → PadicDivisible p) × A)).symm.trans
    ((padicProductAppend p r d).prodCongr (AddEquiv.refl A))))⟩

end SelmerRank
