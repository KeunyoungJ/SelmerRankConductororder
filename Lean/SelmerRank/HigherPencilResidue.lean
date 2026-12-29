import SelmerRank.HigherPencilDensity
import SelmerRank.HigherLocalColumn
import SelmerRank.QuarticRootInertia
import SelmerRank.DiscriminantBadIdeal
import SelmerRank.HigherSparseBox

/-! A rational projective root has a primitive local representative,
so every sufficiently large residue field gives a sparse condition. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open NumberField
open scoped Classical NumberField
namespace SelmerRank.HigherRecord
open HomogeneousDiscriminant
variable {K : Type} [Field K] [NumberField K]

def pencilException (z : Fin 20 → 𝓞 K) : Prop :=
  (resolvent ((↑) ∘ z : Fin 20 → K)).projectiveRoots.Nonempty

theorem pencil_resolvent_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : Fin 20 → A) : (resolvent x).map φ = resolvent (φ ∘ x) := by
  unfold resolvent
  rw [quadricResolventQuartic_map,show φ ∘ x = fun i => φ (x i) from rfl,quadricCoordinates_map]

theorem pencil_residue (v : FinitePrime K) (z : Fin 20 → 𝓞 K) (hz : pencilException z) :
    (resolvent (residueMap v ∘ z)).projectiveRoots.Nonempty := by
  let φ := algebraMap K (LocalField v)
  let ψ := algebraMap (𝓞 K) (LocalIntegers v)
  let ι := (LocalIntegers v).subtype
  let ρ := IsLocalRing.residue (LocalIntegers v)
  have hm : (resolvent ((↑) ∘ z : Fin 20 → K)).map φ = (resolvent (ψ ∘ z)).map ι := by
    rw [pencil_resolvent_map,pencil_resolvent_map]
    exact congrArg resolvent (show φ ∘ ((↑) ∘ z : Fin 20 → K) = ι ∘ ψ ∘ z from rfl)
  obtain ⟨r,hr⟩ := hz
  rw [←r.mk_rep,BinaryQuartic.mem_projectiveRoots_mk] at hr
  have hn : φ ∘ r.rep ≠ 0 := fun h => r.rep_nonzero (funext fun i => φ.injective
    ((congrFun h i).trans (map_zero φ).symm))
  obtain ⟨u,i,b,_,hi,hu⟩ := primitive_vector v (φ ∘ r.rep) hn
  have ht : (resolvent (ψ ∘ z)).eval (u 0) (u 1) = 0 := by
    apply Subtype.ext
    change ι ((resolvent (ψ ∘ z)).eval (u 0) (u 1)) = ι 0
    rw [←BinaryQuartic.map_eval_ring,←hm,map_zero]
    change _ = (0:LocalField v)
    rw [show ι (u 0) = b * φ (r.rep 0) from hu 0,show ι (u 1) = b * φ (r.rep 1) from hu 1,
      BinaryQuartic.eval_smul,BinaryQuartic.map_eval_ring,hr,map_zero,mul_zero]
  have hne : ρ ∘ u ≠ 0 := fun h => (one_ne_zero (α:=LocalResidue v)) (by simpa [hi] using congrFun h i)
  refine ⟨Projectivization.mk _ _ hne,(BinaryQuartic.mem_projectiveRoots_mk _ _ hne).mpr ?_⟩
  have he : resolvent (residueMap v ∘ z) = (resolvent (ψ ∘ z)).map ρ := by
    rw [pencil_resolvent_map]
    exact congrArg resolvent (funext fun j => residueMap_eq_local v _)
  rw [he]
  rw [Function.comp_apply,Function.comp_apply,BinaryQuartic.map_eval_ring,ht,map_zero]


theorem pencil_residue_set (p : ℕ) (hp : p.Prime) (hl : 100 ≤ p)
    (v : FinitePrime K) (hv : (p:𝓞 K) ∈ v.asIdeal) :
    ∃ A : Set (Fin 20 → LocalResidue v),
      64*A.ncard ≤ 63*(Nat.card (LocalResidue v))^20 ∧
      ∀ z, pencilException z → (fun i => residueMap v (z i)) ∈ A := by
  have hc : residueCharacteristic v = p :=
    (hp.eq_one_or_self_of_dvd _ (ringChar.dvd ((residue_nat_eq_zero_iff v p).mpr hv))).resolve_left
      (residueCharacteristic_prime v).ne_one
  have h₂ : (2 : LocalResidue v) ≠ 0 := by
    intro he
    have hd : residueCharacteristic v ∣ 2 := ringChar.dvd (by simpa using he)
    rw [hc] at hd
    exact (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) hd)
  let : Fintype (LocalResidue v) := Fintype.ofFinite _
  have hq : 100 ≤ Fintype.card (LocalResidue v) := hl.trans (Nat.le_of_dvd Fintype.card_pos (by
    rw [←hc]
    exact ringChar.dvd (FiniteField.cast_card_eq_zero (LocalResidue v))))
  let T := Finset.univ.filter fun x : Fin 20 → LocalResidue v => (resolvent x).projectiveRoots.Nonempty
  refine ⟨T,?_,fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,pencil_residue v z hz⟩⟩
  rw [Set.ncard_coe_finset,Nat.card_eq_fintype_card]
  exact pencil_projective_card h₂ hq

theorem sparse_box_four {k c : ℕ} {b ε s β η : ℝ}
    (h : BadPowers 20 24 (Module.finrank ℚ K) k c b ε s β η)
    (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ Z : ℝ, 1 ≤ Z →
      let T := {z : Fin 20 → 𝓞 K | (∀ i, z i ∈ integralArchBox
        (R*Z^(boxExponent 24 (Module.finrank ℚ K) ε))) ∧ pencilException z}
      T.Finite ∧ (T.ncard:ℝ) ≤ M*Z^(5/6 - 1/(16*(24:ℝ)*Module.finrank ℚ K)) :=
  sparse_box (by decide) (by decide) (by decide) h pencilException 100 pencil_residue_set R hR

end SelmerRank.HigherRecord
