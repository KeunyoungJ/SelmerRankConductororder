import SelmerRank.PadicCorank
import SelmerRank.IncrementRank

set_option autoImplicit false
noncomputable section
open WeierstrassCurve
open scoped Classical NumberField

namespace SelmerRank

variable (G : Type) [AddCommGroup G]

def primarySubgroup (p : ℕ) : AddSubgroup G where
  carrier := {x | ∃ a : ℕ, p^a • x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    rw [nsmul_add,pow_add]
    have hx : (p^a*p^b) • x = 0 := by rw [mul_nsmul,ha]; simp
    have hy : (p^a*p^b) • y = 0 := by rw [mul_comm,mul_nsmul,hb]; simp
    rw [hx,hy,add_zero]
  neg_mem' := by rintro x ⟨a,ha⟩; exact ⟨a,by simp [ha]⟩

def primaryTorsionEquiv (p a : ℕ) :
    killedSubgroup G (p^a) ≃ killedSubgroup (primarySubgroup G p) (p^a) where
  toFun x := ⟨⟨x.val,⟨a,x.property⟩⟩,Subtype.ext x.property⟩
  invFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {G}

def killedEquiv {G' : Type} [AddCommGroup G'] (e : G ≃+ G') (m : ℕ) :
    killedSubgroup G m ≃ killedSubgroup G' m where
  toFun x := ⟨e x.val,by change m • e x.val = 0; rw [← map_nsmul]; rw [show m • x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,by change m • e.symm x.val = 0; rw [← map_nsmul]; rw [show m • x.val = 0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)

def killedProdEquiv (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (m : ℕ) :
    killedSubgroup (G × G') m ≃ killedSubgroup G m × killedSubgroup G' m where
  toFun x := ⟨⟨x.val.1,congrArg Prod.fst x.property⟩,⟨x.val.2,congrArg Prod.snd x.property⟩⟩
  invFun x := ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def killedPiEquiv (ι : Type) (G : Type) [AddCommGroup G] (m : ℕ) :
    killedSubgroup (ι → G) m ≃ (ι → killedSubgroup G m) where
  toFun x i := ⟨x.val i,congrFun x.property i⟩
  invFun x := ⟨fun i => (x i).val,funext fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem killed_card_mono (m n : ℕ) [Finite (killedSubgroup G n)] (h : m ∣ n) :
    Nat.card (killedSubgroup G m) ≤ Nat.card (killedSubgroup G n) := by
  let f : killedSubgroup G m → killedSubgroup G n := fun x => ⟨x.val,by
    change n • x.val = 0
    obtain ⟨k,rfl⟩ := h
    rw [mul_nsmul,show m • x.val = 0 from x.property]
    simp⟩
  exact Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun x : killedSubgroup G n => x.val) he))

section Arithmetic
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (p : ℕ) [Fact p.Prime] (d : ℕ) (A : Type) [AddCommGroup A]

/-- Conditional on the primary decomposition, the torsion cardinal is
computed directly from the p-adic quotient. No total Sha finiteness is used. -/
theorem primary_sha_card (e : primarySubgroup (PointSha W) p ≃+ ((Fin d → PadicDivisible p) × A))
    (a : ℕ) :
    Nat.card (shaTorsion W (p^a)) = (p^a)^d * Nat.card (killedSubgroup A (p^a)) := by
  change Nat.card (killedSubgroup (PointSha W) (p^a)) = _
  rw [Nat.card_congr (primaryTorsionEquiv (PointSha W) p a),
    Nat.card_congr (killedEquiv e (p^a)),Nat.card_congr (killedProdEquiv _ _ _),
    Nat.card_prod,Nat.card_congr (killedPiEquiv _ _ _),Nat.card_fun,Nat.card_fin,padicTorsion_card]

theorem selmer_card_of_primary [AddGroup.FG W.toAffine.Point]
    (e : primarySubgroup (PointSha W) p ≃+ ((Fin d → PadicDivisible p) × A))
    (a : ℕ) (hdiv : ∀ Q : GeometricPoints W, ∃ P, (p^a) • P = Q) :
    Nat.card (SelmerClasses W (p^a)) =
      (p^a)^(Module.finrank ℤ W.toAffine.Point+d) *
        Nat.card (killedSubgroup W.toAffine.Point (p^a)) * Nat.card (killedSubgroup A (p^a)) := by
  rw [selmer_card_rank_sha W (pow_pos (Fact.out : p.Prime).pos _) hdiv,primary_sha_card W p d A e a,pow_add]
  ring

end Arithmetic

/-- The Selmer corank is the rank plus the divisible multiplicity of
the primary Sha subgroup. The remaining factor is finite. -/
def PrimaryCorankInput {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (m : IsoClass K → ℕ) : Prop :=
  ∀ E, ∃ (d : ℕ) (A : Type) (_ : AddCommGroup A) (_ : Finite A),
    m E = classRank K E+d ∧
    Nonempty (primarySubgroup (PointSha (shortCurve E.out)) p ≃+ ((Fin d → PadicDivisible p) × A))

variable {K : Type} [Field K] [NumberField K] (hMW : MordellWeilInput K)
    (hG : GeometricMultiplicationInput K)

theorem primary_corank_rank {p : ℕ} [Fact p.Prime] (m : IsoClass K → ℕ)
    (h : PrimaryCorankInput p m) (E : IsoClass K) : classRank K E ≤ m E := by
  obtain ⟨d,A,hA,hAf,he,⟨e⟩⟩ := h E
  omega

include hMW hG in
theorem primary_corank_two_factors (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (m : IsoClass K → ℕ) (h : @PrimaryCorankInput K _ _ 2 ⟨by decide⟩ m)
    (E : IsoClass K) :
    ∃ A B : ℝ, 1 ≤ A ∧ A ≤ B ∧
      selmerSize (selmerPointFamily norm negative) 2 E = 2^(m E)*A ∧
      selmerSize (selmerPointFamily norm negative) 4 E = 4^(m E)*B := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨d,A,hA,hAf,he,⟨e⟩⟩ := h E
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K hMW E
  let finiteR : ∀ n : ℕ, 0 < n → Finite (killedSubgroup W.toAffine.Point n) := fun n hn => by
    let : Finite (GeometricTorsion W n) := (hG E n hn).2.1
    exact Finite.of_injective (fun x : killedSubgroup W.toAffine.Point n =>
      (⟨rationalPointMap W x.val,by rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩ :
        GeometricTorsion W n)) (fun _ _ hh =>
          Subtype.ext (rationalPointMap_injective W (congrArg Subtype.val hh)))
  let : Finite (killedSubgroup W.toAffine.Point 2) := finiteR 2 (by decide)
  let : Finite (killedSubgroup W.toAffine.Point 4) := finiteR 4 (by decide)
  let f (n : ℕ) := Nat.card (killedSubgroup W.toAffine.Point n) * Nat.card (killedSubgroup A n)
  have hpos : 0 < f 2 := Nat.mul_pos Nat.card_pos Nat.card_pos
  have hle : f 2 ≤ f 4 := Nat.mul_le_mul (killed_card_mono 2 4 (by decide)) (killed_card_mono 2 4 (by decide))
  refine ⟨f 2,f 4,by exact_mod_cast hpos,by exact_mod_cast hle,?_ ,?_⟩
  · have hc := selmer_card_of_primary W 2 d A e 1 (hG E 2 (by decide)).1
    change (Nat.card (SelmerClasses W 2):ℝ) = _
    rw [he]
    simp only [pow_one] at hc
    have hh : Nat.card (SelmerClasses W 2) = 2^(classRank K E+d)*f 2 := by
      rw [hc]
      change _ = 2^(Module.finrank ℤ W.toAffine.Point+d) * f 2
      unfold f
      rw [mul_assoc]
    exact_mod_cast hh
  · have hc := selmer_card_of_primary W 2 d A e 2 (hG E 4 (by decide)).1
    change Nat.card (SelmerClasses W 4) = 4^(Module.finrank ℤ W.toAffine.Point+d)*Nat.card (killedSubgroup W.toAffine.Point 4)*Nat.card (killedSubgroup A 4) at hc
    change (Nat.card (SelmerClasses W 4):ℝ) = _
    rw [he]
    have hh : Nat.card (SelmerClasses W 4) = 4^(classRank K E+d)*f 4 := by
      rw [hc]
      change _ = 4^(Module.finrank ℤ W.toAffine.Point+d) * f 4
      unfold f
      rw [mul_assoc]
    exact_mod_cast hh

include hMW hG in
theorem primary_corank_five_bound (norm : IsoClass K → ℕ) (negative : IsoClass K → Bool)
    (m : IsoClass K → ℕ) (h : @PrimaryCorankInput K _ _ 5 ⟨by decide⟩ m)
    (E : IsoClass K) : (5:ℝ)^(m E) ≤ selmerSize (selmerPointFamily norm negative) 5 E := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d,A,hA,hAf,he,⟨e⟩⟩ := h E
  let W := shortCurve E.out
  let : AddGroup.FG W.toAffine.Point := classPoints_fg K hMW E
  let : Finite (GeometricTorsion W 5) := (hG E 5 (by decide)).2.1
  let : Finite (killedSubgroup W.toAffine.Point 5) := Finite.of_injective
    (fun x : killedSubgroup W.toAffine.Point 5 => (⟨rationalPointMap W x.val,by
      rw [← map_nsmul,show 5 • x.val = 0 from x.property,map_zero]⟩ : GeometricTorsion W 5))
    (fun _ _ hh => Subtype.ext (rationalPointMap_injective W (congrArg Subtype.val hh)))
  have hc := selmer_card_of_primary W 5 d A e 1 (hG E 5 (by decide)).1
  simp only [pow_one] at hc
  change (5:ℝ)^(m E) ≤ (Nat.card (SelmerClasses W 5):ℝ)
  rw [he]
  exact_mod_cast (show 5^(classRank K E+d) ≤ Nat.card (SelmerClasses W 5) by
    rw [hc]
    exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := killedSubgroup W.toAffine.Point 5))).trans
      (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := killedSubgroup A 5))))

end SelmerRank
