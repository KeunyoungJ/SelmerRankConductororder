import SelmerRank.HigherQuadricFourier

/-! If the intersection has no smooth rational point, each of its
nonzero vectors is in the kernel of a singular pencil member.
The count forces equality in this covering. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
variable {k : Type} [Field k] [Fintype k]
local notation "q" => Fintype.card k

def pencilMember (Q P : Matrix (Fin 4) (Fin 4) k) : Option k → Matrix (Fin 4) (Fin 4) k
  | none => Q
  | some t => t • Q + P

def pencilVertices (Q P : Matrix (Fin 4) (Fin 4) k) (u : Option k) : Finset (Fin 4 → k) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ pencilMember Q P u *ᵥ x = 0)

theorem vertex_card (M : Matrix (Fin 4) (Fin 4) k) (hr : 3 ≤ M.rank) :
    (Finset.univ.filter fun x => x ≠ 0 ∧ M *ᵥ x = 0).card =
      if M.det = 0 then q-1 else 0 := by
  let L := M.mulVecLin
  have he : Finset.univ.filter (fun x => x ≠ 0 ∧ M *ᵥ x = 0) =
      (Finset.univ.filter fun x => M *ᵥ x = 0).erase 0 := by
    ext
    simp
  rw [he,Finset.card_erase_of_mem (by simp)]
  have hc : (Finset.univ.filter fun x => M *ᵥ x = 0).card = q ^ Module.finrank k (LinearMap.ker L) := by
    rw [←Fintype.card_subtype]
    apply Eq.trans _ (Module.card_eq_pow_finrank (K:=k) (V:=LinearMap.ker L))
    exact Fintype.card_congr (Equiv.refl _)
  rw [hc]
  have hw : M.rank + Module.finrank k (LinearMap.ker L) = 4 := by
    simpa [Module.finrank_pi,Matrix.rank,L] using L.finrank_range_add_finrank_ker
  by_cases hd : M.det = 0
  · have hh : M.rank < 4 := by
      by_contra! h
      have hj := rank_le_width M
      have hu : M.rank = 4 := by omega
      suffices ht : IsUnit M.det from ht.ne_zero hd
      rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_surjective_iff_isUnit,
        Matrix.mulVec_surjective_iff_rank_eq_card,Fintype.card_fin]
      exact hu
    rw [ite_eq_left hd,show Module.finrank k (LinearMap.ker L) = 1 by omega,pow_one]
  · have hu : M.rank = 4 := by
      have h := rank_mul_eq_right_of_det_ne_zero _ (1 : Matrix (Fin 4) (Fin 4) k) hd
      rw [mul_one,rank_one,Fintype.card_fin] at h
      exact h
    rw [ite_eq_right hd,show Module.finrank k (LinearMap.ker L) = 0 by omega,pow_zero]
    simp

theorem vertex_cover (Q P : Matrix (Fin 4) (Fin 4) k)
    (x : Fin 4 → k) (hx : x ≠ 0)
    (h : ∀ i j, (Q *ᵥ x) i * (P *ᵥ x) j - (Q *ᵥ x) j * (P *ᵥ x) i = 0) :
    ∃ u, x ∈ pencilVertices Q P u := by
  by_cases he : Q *ᵥ x = 0
  · exact ⟨none,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,he⟩⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  refine ⟨some (-(P *ᵥ x) i / (Q *ᵥ x) i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,?_⟩⟩
  change (_ • Q + P) *ᵥ x = 0
  rw [add_mulVec,smul_mulVec]
  ext j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  have hn : (Q *ᵥ x) i ≠ 0 := hi
  field_simp
  linear_combination h i j


theorem vertex_cover_count {α β : Type} [Fintype α] [Zero β]
    (C : Finset β) (V : α → Finset β) (h : ∀ x ∈ C, x ≠ 0 → ∃ i, x ∈ V i)
    (hc : 1 + ∑ i, (V i).card ≤ C.card) : ∀ i, V i ⊆ C := by
  let U := Finset.univ.biUnion V
  have he : C ⊆ insert 0 U := by
    intro x hx
    by_cases hz : x = 0
    · exact Finset.mem_insert.mpr (Or.inl hz)
    obtain ⟨i,hi⟩ := h x hx hz
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))
  have hb : (insert 0 U).card ≤ C.card := by
    have hu : U.card ≤ ∑ i, (V i).card := Finset.card_biUnion_le
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hw := Finset.eq_of_subset_of_card_le he hb
  intro i x hx
  rw [hw]
  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩))

theorem vertex_character (M : Matrix (Fin 4) (Fin 4) k) (hr : 3 ≤ M.rank) :
    ((Finset.univ.filter fun x => x ≠ 0 ∧ M *ᵥ x = 0).card:ℤ) ≤
      ((q:ℤ)-1) * (1 + quadraticChar k M.det) := by
  rw [vertex_card M hr]
  by_cases hd : M.det = 0
  · rw [ite_eq_left hd,hd,quadraticChar_zero,add_zero,mul_one,
      Nat.cast_sub (show 1 ≤ q from Fintype.card_pos),Nat.cast_one]
  · rw [ite_eq_right hd,Nat.cast_zero]
    have hp : 0 ≤ (q:ℤ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q from Fintype.card_pos))
    apply mul_nonneg hp
    rcases quadraticChar_dichotomy hd with he|he <;> rw [he] <;> norm_num


theorem vertex_character_eq (M : Matrix (Fin 4) (Fin 4) k)
    (he : ((Finset.univ.filter fun x => x ≠ 0 ∧ M *ᵥ x = 0).card:ℤ) =
      ((q:ℤ)-1) * (1 + quadraticChar k M.det)) : quadraticChar k M.det ≠ 1 := by
  intro h
  have hd : M.det ≠ 0 := fun hz => by rw [hz,quadraticChar_zero] at h; norm_num at h
  have hw : ∀ x, M *ᵥ x = 0 → x = 0 := fun x hx =>
    Matrix.mulVec_injective_of_det_ne_zero hd (hx.trans (mulVec_zero _).symm)
  have hu : (Finset.univ.filter fun x => x ≠ 0 ∧ M *ᵥ x = 0) = ∅ := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact fun hx => hx.1 (hw _ hx.2)
  rw [hu,Finset.card_empty,Nat.cast_zero,h] at he
  have hp : 1 < (q:ℤ) := by exact_mod_cast Fintype.one_lt_card
  omega

theorem pencil_character (h₂ : 2 ≠ (0:k)) (hc : ringChar k ≠ 2)
    (Q P : Matrix (Fin 4) (Fin 4) k) (hQ : Q.transpose = Q) (hP : P.transpose = P)
    (hr : ∀ a : Option k, 3 ≤ (pencilMember Q P a).rank)
    (hs : ∀ x ∈ commonZeros Q P, x ≠ 0 →
      ∀ i j, (Q *ᵥ x) i * (P *ᵥ x) j - (Q *ᵥ x) j * (P *ᵥ x) i = 0) :
    ∀ u, quadraticChar k (pencilMember Q P u).det ≠ 1 ∧ pencilVertices Q P u ⊆ commonZeros Q P := by
  let w := fun u => ((q:ℤ)-1) * (1 + quadraticChar k (pencilMember Q P u).det)
  have h₀ : 1 + ∑ u, w u = ((commonZeros Q P).card:ℤ) := by
    have h := pencil_zeros h₂ hc P Q hP hQ
      (fun t => by rw [add_comm]; exact hr (some t)) (hr none)
    have ht : commonZeros P Q = commonZeros Q P := by ext x; simp [commonZeros,and_comm]
    rw [ht] at h
    rw [h,Fintype.sum_option]
    simp only [w,pencilMember,add_comm P,←Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    ring
  have hl : ∀ u, ((pencilVertices Q P u).card:ℤ) ≤ w u :=
    fun u => vertex_character _ (hr u)
  have hu : (commonZeros Q P).card ≤ 1 + ∑ u, (pencilVertices Q P u).card := by
    let U := Finset.univ.biUnion (pencilVertices Q P)
    have he : commonZeros Q P ⊆ insert 0 U := by
      intro x hx
      by_cases hz : x = 0
      · exact Finset.mem_insert.mpr (Or.inl hz)
      obtain ⟨i,hi⟩ := vertex_cover Q P x hz (hs x hx hz)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))
    have hb : U.card ≤ ∑ i, (pencilVertices Q P i).card := Finset.card_biUnion_le
    exact (Finset.card_le_card he).trans ((Finset.card_insert_le _ _).trans (by omega))
  have ht : ∑ u, w u ≤ ∑ u, ((pencilVertices Q P u).card:ℤ) := by
    have hh : ((commonZeros Q P).card:ℤ) ≤ 1 + ∑ u, ((pencilVertices Q P u).card:ℤ) := by exact_mod_cast hu
    omega
  have he : ∀ u, ((pencilVertices Q P u).card:ℤ) = w u := by
    intro u
    by_contra hn
    exact (Finset.sum_lt_sum (fun i _ => hl i)
      ⟨u,Finset.mem_univ _,lt_of_le_of_ne (hl u) hn⟩).not_ge ht
  refine fun u => ⟨vertex_character_eq _ (he u), vertex_cover_count _ _
    (fun x hx hz => vertex_cover Q P x hz (hs x hx hz)) ?_ u⟩
  have h : (1:ℤ) + ∑ j, ((pencilVertices Q P j).card:ℤ) ≤ (commonZeros Q P).card := by
    simp_rw [he]
    exact h₀.le
  exact_mod_cast h

end SelmerRank.HigherRecord

