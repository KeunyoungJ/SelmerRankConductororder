import SelmerRank.HigherSwanAxes

/-! Counting orbits on torsion and on the complement of a pair of opposite points. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open NumberField WeierstrassCurve
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

theorem swan_orbit_dvd {G X : Type} [Group G] [Finite G] [Finite X] [MulAction G X]
    (c : ℕ) (hc : ∀ x : X, Nat.card (MulAction.stabilizer G x) ∣ c) :
    Nat.card G ∣ c * Nat.card X := by
  let Ω := MulAction.orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X),Nat.card_sigma,Finset.mul_sum]
  apply Finset.dvd_sum
  intro o _
  rw [←Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G o.out),Nat.card_prod,mul_comm c]
  exact mul_dvd_mul_left _ (hc o.out)

theorem swan_free_dvd {G X : Type} [Group G] [Finite G] [Finite X]
    (f : G →* Equiv.Perm X) (S : Set X) (hs : ∀ g : G, ∀ x ∈ S, f g x ∈ S)
    (hf : ∀ g : G, ∀ x ∈ S, f g x = x → g = 1) :
    Nat.card G ∣ Nat.card S := by
  let : MulAction G S :=
    { smul := fun g x => ⟨f g x.val,hs g _ x.property⟩
      one_smul := fun x => Subtype.ext (show f 1 x.val = x.val by rw [map_one]; rfl)
      mul_smul := fun g h x => Subtype.ext (show f (g*h) x.val = f g (f h x.val) by rw [map_mul]; rfl) }
  rw [←one_mul (Nat.card S)]
  apply swan_orbit_dvd
  intro x
  apply dvd_of_eq
  exact Nat.card_eq_one_iff_exists.mpr ⟨1,fun g =>
    Subtype.ext (hf g.val x.val x.property (congrArg Subtype.val g.property))⟩


variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K) (W : WeierstrassCurve (LocalField v))
local notation "F" => LocalField v
local notation "L" => localDivisionField v W
local notation "U" => nonzeroLocalTorsion v W
local notation "I" => lowerSubgroup v L 0
local notation "f" => MonoidHom.comp (localTorsionPermutation v W) (Subgroup.subtype (lowerSubgroup v L 0))

theorem swan_axis_neg (hv : residueCharacteristic v = 2) (P : U) : P.val ≠ -P.val := by
  intro e
  apply P.property.2
  have h₂ : 2 • P.val = 0 := by rw [two_nsmul,←eq_neg_iff_add_eq_zero]; exact e
  have h₃ : auxiliaryPrime v • (P.val : (W⁄L).toAffine.Point) = 0 := P.property.1
  have hp : auxiliaryPrime v = 3 := ite_eq_left hv
  have h₃' : 3 • P.val = 0 := (congrArg (fun n : ℕ => n • P.val) hp).symm.trans h₃
  rw [show (3:ℕ) = 2+1 from rfl,add_nsmul,h₂,one_nsmul,zero_add] at h₃'
  exact h₃'

theorem swan_axis_order (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (P : U) (H : Subgroup I) (hH : ∀ g : H, f g.val P = P) : Nat.card H ∣ 6 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_left hv] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let : Fintype U := Fintype.ofFinite _
  let Q : U := ⟨-P.val,by rw [smul_neg,P.property.1,neg_zero],neg_ne_zero.mpr P.property.2⟩
  have hn : P ≠ Q := fun e => swan_axis_neg v W hv P (congrArg Subtype.val e)
  let S : Set U := {x | ¬(x = P ∨ x = Q)}
  have hs : Nat.card S = 6 := by
    change Nat.card {x : U // ¬(x = P ∨ x = Q)} = 6
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x => x = P ∨ x = Q),
      ←Nat.card_eq_fintype_card,hc]
    have e : Fintype.card {x : U // x = P ∨ x = Q} = 2 := by
      rw [Fintype.card_subtype]
      have ee : Finset.univ.filter (fun x => x = P ∨ x = Q) = {P,Q} := by ext; simp
      rw [ee,Finset.card_pair hn]
    rw [e]
    decide
  rw [←hs]
  apply swan_free_dvd (MonoidHom.comp f H.subtype)
  · intro g x hx
    have hp := hH g
    have hq : f g.val Q = Q := by
      apply Subtype.ext
      change Affine.Point.map (W':=W.toAffine) g.val.val.toAlgHom (-P.val) = -P.val
      rw [map_neg]
      exact congrArg Neg.neg (congrArg Subtype.val hp)
    rintro (e | e)
    · exact hx (Or.inl ((f g.val).injective (e.trans hp.symm)))
    · exact hx (Or.inr ((f g.val).injective (e.trans hq.symm)))
  · intro g x hx he
    have h := swan_axis_fixed v W hv hW g.val.val P x (hH g) he (fun e => hx (Or.inl e))
      (fun e => hx (Or.inr (Subtype.ext e)))
    exact Subtype.ext (Subtype.ext h)


theorem swan_involution_perm (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (z : I) (hz : z^2 = 1) (hz' : z ≠ 1) (P : U) :
    (f z P).val = -P.val := by
  have hh : ∀ (Q : (W⁄L).toAffine.Point), 3 • Q = 0 →
      Affine.Point.map (W':=W.toAffine) z.val.toAlgHom Q = -Q := by
    intro Q hq
    have e := swan_involution_action v W hv hW z hz hz' Q
    let : DecidableEq L := swanDecidable v L
    have hq' : 3 • Q = 0 := by
      convert hq using 1
      congr 9
      all_goals exact Subsingleton.elim _ _
    have he := e hq'
    convert he using 1
    all_goals congr 9
    all_goals exact Subsingleton.elim _ _
  apply hh
  have he : auxiliaryPrime v = 3 := ite_eq_left hv
  exact (congrArg (fun n : ℕ => n • P.val) he).symm.trans P.property.1

theorem swan_axis_small (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0)
    (P : U) (H : Subgroup I) (hH : ∀ g : H, f g.val P = P) : Nat.card H ∣ 3 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have hd := swan_axis_order v W hv hW P H hH
  have he : ¬ 2 ∣ Nat.card H := by
    intro he
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=H) 2 he
    have hs : z.val^2 = 1 := congrArg Subtype.val (by rw [←hz,pow_orderOf_eq_one] : z^2 = 1)
    have hz' : z.val ≠ 1 := by
      intro h
      rw [show z = 1 from Subtype.ext h,orderOf_one] at hz
      contradiction
    exact swan_axis_neg v W hv P ((congrArg Subtype.val (hH z)).symm.trans
      (swan_involution_perm v W hv hW z.val hs hz' P))
  have hle := Nat.le_of_dvd (by decide) hd
  revert hd he
  generalize Nat.card H = m at *
  interval_cases m <;> norm_num

theorem swan_inertia_dvd (hv : residueCharacteristic v = 2) (hW : W.Δ ≠ 0) :
    Nat.card I ∣ 24 := by
  let : FiniteDimensional F L := local_division_field_finite v W hW
  have hc := local_nonzero_torsion_card v W hW
  rw [auxiliaryPrime,ite_eq_left hv] at hc
  let : Finite U := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let : MulAction I U := MulAction.compHom U f
  have h := swan_orbit_dvd (G:=I) (X:=U) 3 fun P =>
    swan_axis_small v W hv hW P (MulAction.stabilizer I P) fun g => g.property
  rw [hc] at h
  exact h

end SelmerRank.HigherRecord
