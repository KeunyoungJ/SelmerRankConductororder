import SelmerRank.HigherQuadraticRatio

/-! Restoring the real sign factors omitted from the finite divisor group. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Subgroup SelmerRank.CubicNormIndex
open scoped Classical NumberField
namespace SelmerRank.HigherRecord

variable {A C D H : Type} [CommGroup C] [CommGroup A] [CommGroup D] [CommGroup H]
    (f : A →* D) (n : C →* D) (s : A →* H) (U : Subgroup A)

def signedPrincipal : A →* D × H := f.prod s

def signedNorm : C →* D × H := n.prod (1 : C →* H)

def signedNorms : Subgroup (D × H) :=
  (signedPrincipal f s).range ⊔ (signedNorm (H:=H) n).range

theorem signed_norms_mem (p : D × H) :
    p ∈ signedNorms f n s ↔ ∃ a : A, ∃ b : C, p = (f a * n b,s a) := by
  rw [signedNorms,Subgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    exact ⟨a,b,Prod.ext rfl (mul_one _)⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,Prod.ext rfl (mul_one _)⟩

theorem signed_norms_map :
    (signedNorms f n s).map (MonoidHom.fst D H) = f.range ⊔ n.range := by
  rw [signedNorms,Subgroup.map_sup,MonoidHom.map_range,MonoidHom.map_range]
  rfl

theorem signed_norms_intersection :
    (signedNorms f n s ⊓ (MonoidHom.fst D H).ker).map (MonoidHom.snd D H) =
      (n.range.comap f).map s := by
  ext y
  constructor
  · rintro ⟨p,⟨hp,he⟩,rfl⟩
    obtain ⟨a,b,rfl⟩ := (signed_norms_mem f n s _).mp hp
    exact ⟨a,⟨b⁻¹,by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left he).symm⟩,rfl⟩
  · rintro ⟨a,⟨b,hb⟩,rfl⟩
    exact ⟨(1,s a),⟨(signed_norms_mem f n s _).mpr ⟨a,b⁻¹,by rw [map_inv,hb,mul_inv_cancel]⟩,rfl⟩,rfl⟩

theorem signed_norms_index :
    (signedNorms f n s).index = ((n.range.comap f).map s).index * (f.range ⊔ n.range).index := by
  have e := index_factor (MonoidHom.fst D H) (signedNorms f n s) ⊤ le_top
  rw [inf_top_eq,Subgroup.map_top,relIndex_top_right] at e
  rw [signed_norms_map,MonoidHom.range_eq_top.mpr (fun d => ⟨(d,1),rfl⟩),relIndex_top_right] at e
  have h := index_factor (MonoidHom.snd D H) (signedNorms f n s ⊓ (MonoidHom.fst D H).ker)
    (MonoidHom.fst D H).ker inf_le_right
  have hx : (MonoidHom.fst D H).ker ⊓ (MonoidHom.snd D H).ker = ⊥ :=
    eq_bot_iff.mpr (fun x hx => Prod.ext hx.1 hx.2)
  have hy : (MonoidHom.fst D H).ker.map (MonoidHom.snd D H) = ⊤ :=
    eq_top_iff.mpr fun x _ => ⟨(1,x),rfl,rfl⟩
  rw [inf_comm (MonoidHom.snd D H).ker,hx,relIndex_bot_right,one_mul,hy,relIndex_top_right,
    signed_norms_intersection,inf_relIndex_right] at h
  rw [←e,h]

theorem signed_norms_lower [Finite H]
    (hu : U ≤ s.ker) (hC : 0 < U.relIndex (n.range.comap f))
    (hQ : Nat.card H * (f.range ⊔ n.range).index = 2 * U.relIndex (n.range.comap f)) :
    2 ≤ (signedNorms f n s).index := by
  let V := (n.range.comap f).map s
  have hv : Nat.card V ∣ U.relIndex (n.range.comap f) := by
    have h := relIndex_dvd_of_le_left (n.range.comap f) hu
    rw [relIndex_ker] at h
    exact h
  have hv₀ : 0 < Nat.card V := Nat.card_pos
  apply Nat.le_of_mul_le_mul_left _ hv₀
  rw [signed_norms_index,←mul_assoc,card_mul_index,hQ,mul_comm (Nat.card V)]
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd hC hv)

end SelmerRank.HigherRecord

