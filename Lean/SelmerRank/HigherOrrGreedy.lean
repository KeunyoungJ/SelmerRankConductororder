import SelmerRank.HigherOrrGap
import Mathlib.Order.Northcott

/-! Greedy selection of linearly independent integral rows for a
height with finite sublevel sets. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open NumberField Matrix Module
open scoped Classical NumberField MatrixGroups
namespace SelmerRank.HigherRecord
variable {K : Type} [Field K] {m : ℕ}

def orrRow (a : Fin m → 𝓞 K) : Fin m → K := fun i => a i

theorem orr_row_span {k : ℕ} (hk : k < m) (b : Fin k → Fin m → K) :
    ∃ a : Fin m → 𝓞 K, orrRow a ∉ Submodule.span K (Set.range b) := by
  let V := Submodule.span K (Set.range b)
  by_contra! he
  have h : V = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K (Fin m)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := he (fun j => if j = i then 1 else 0)
    rw [show (Pi.basisFun K (Fin m)) i = orrRow (fun j => if j = i then 1 else 0) by
      funext j
      simp [Pi.basisFun_apply,Pi.single_apply,orrRow,eq_comm]]
    exact h
  have hb := finrank_span_le_card (R:=K) (Set.range b)
  unfold V at h
  rw [h,finrank_top,finrank_pi,Fintype.card_fin,Set.toFinset_range] at hb
  exact hk.not_ge (hb.trans (Finset.card_image_le.trans (by simp)))

def GreedyRows (H : (Fin m → 𝓞 K) → ℝ) {k : ℕ} (b : Fin k → Fin m → 𝓞 K) : Prop :=
  LinearIndependent K (orrRow ∘ b) ∧
    ∀ j y, H y < H (b j) → orrRow y ∈ Submodule.span K ((orrRow ∘ b) '' Set.Iio j)

theorem orr_greedy_extend (H : (Fin m → 𝓞 K) → ℝ) [Northcott H]
    {k : ℕ} (hk : k < m) (b : Fin k → Fin m → 𝓞 K) (hb : GreedyRows H b) :
    ∃ c : Fin (k+1) → Fin m → 𝓞 K, GreedyRows H c := by
  let V := Submodule.span K (Set.range (orrRow ∘ b))
  let S := {y | orrRow y ∉ V}
  obtain ⟨a,ha,hmin⟩ := Northcott.exists_min_image H S (orr_row_span hk (orrRow ∘ b))
  let c : Fin (k+1) → Fin m → 𝓞 K := Fin.snoc b a
  refine ⟨c,?_,fun j y hy => ?_⟩
  · have he : orrRow ∘ c = Fin.snoc (orrRow ∘ b) (orrRow a) := by
      funext i
      cases i using Fin.lastCases with
      | last => simp [c]
      | cast i => simp [c]
    rw [he]
    exact hb.1.finSnoc ha
  · cases j using Fin.lastCases with
    | last =>
      rw [show c (Fin.last k) = a by simp [c]] at hy
      have he : orrRow y ∈ V := by_contra fun hn => hy.not_ge (hmin y hn)
      apply Submodule.span_mono (s:=Set.range (orrRow ∘ b)) _ he
      rintro _ ⟨i,rfl⟩
      exact ⟨i.castSucc,Fin.castSucc_lt_last _,by simp [c]⟩
    | cast i =>
      rw [show c i.castSucc = b i by simp [c]] at hy
      apply Submodule.span_mono _ (hb.2 i y hy)
      rintro _ ⟨j,hj,rfl⟩
      exact ⟨j.castSucc,Fin.castSucc_lt_castSucc_iff.mpr hj,by simp [c]⟩


theorem orr_greedy_rows (H : (Fin m → 𝓞 K) → ℝ) [Northcott H] :
    ∃ B : Matrix (Fin m) (Fin m) (𝓞 K), B.det ≠ 0 ∧ GreedyRows H B ∧
      Monotone (fun j => H (B j)) := by
  have h (k : ℕ) (hk : k ≤ m) : ∃ b : Fin k → Fin m → 𝓞 K, GreedyRows H b := by
    induction k with
    | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun j => Fin.elim0 j⟩
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      exact orr_greedy_extend H hk b hb
  obtain ⟨b,hb⟩ := h m le_rfl
  let B := Matrix.of b
  refine ⟨B,?_,hb,?_⟩
  · have h₀ : LinearIndependent K (B.map (algebraMap (𝓞 K) K)).row := hb.1
    have h₁ := ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp h₀)).ne_zero
    exact fun e => h₁ ((RingHom.map_det (algebraMap (𝓞 K) K) B).symm.trans (by rw [e,map_zero]))
  · intro i j hij
    by_contra! he
    have hx := hb.2 i (b j) he
    apply linearIndependent_iff_notMem_span.mp hb.1 j
    apply Submodule.span_mono _ hx
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨l,⟨Set.mem_univ _,(lt_of_lt_of_le hl hij).ne⟩,rfl⟩

end SelmerRank.HigherRecord
