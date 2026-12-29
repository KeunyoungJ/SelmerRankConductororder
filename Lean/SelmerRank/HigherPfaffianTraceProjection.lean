import SelmerRank.HigherPfaffianGeneric
import Mathlib.RingTheory.Nullstellensatz

/-! Specialization of an integral proper transporter by the weak Nullstellensatz. The coefficient variables and the two matrices are specialized together. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix
open scoped Classical
namespace SelmerRank.HigherRecord
open HigherSiegel
variable {F : Type} [Field F]
local notation "N" => Fin 5
local notation "M" => Matrix (Fin 5) (Fin 5) F
local notation "S" => Equiv.Perm (Fin 5)

open MvPolynomial
variable {R : Type} [CommRing R]

abbrev TraceVariables := (Fin 50) ⊕ ((Fin 5 × Fin 5) ⊕ ((Fin 5 × Fin 5) ⊕ Fin 2))

def traceVariables (x : Fin 50 → R) (G H : Matrix N N R) (a b : R) : TraceVariables → R :=
  Sum.elim x (Sum.elim (fun p => G p.1 p.2) (Sum.elim (fun p => H p.1 p.2) ![a,b]))

theorem trace_projection {ι : Type} [Fintype ι] [IsAlgClosed F] [IsLocalRing R]
    (j : F →+* R) (u : ι → R) :
    ∃ v : ι → F, ∀ p : MvPolynomial ι F,
      eval₂Hom j u p ∈ IsLocalRing.maximalIdeal R → eval v p = 0 := by
  let I := (IsLocalRing.maximalIdeal R).comap (eval₂Hom j u)
  have hn : I ≠ ⊤ := Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  obtain ⟨J,hJ,hIJ⟩ := I.exists_le_maximal hn
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal (K:=F) hJ
  refine ⟨v,fun p hp => ?_⟩
  rw [←aeval_eq_eval,←mem_vanishingIdeal_singleton_iff,←hv]
  exact hIJ hp

theorem trace_projection_data [IsAlgClosed F] [IsLocalRing R]
    (x : Fin 50 → F) (j : SliceRing F →+* R)
    (hj : ∀ p : SliceRing F, eval x p = 0 → j p ∈ IsLocalRing.maximalIdeal R)
    (G H : Matrix N N R) (a b : R) :
    ∃ (g h : M) (c d : F), ∀ p : MvPolynomial TraceVariables F,
      eval₂Hom (j.comp C) (traceVariables (j ∘ X) G H a b) p ∈ IsLocalRing.maximalIdeal R →
      eval (traceVariables x g h c d) p = 0 := by
  let u := traceVariables (j ∘ X) G H a b
  obtain ⟨v,hv⟩ := trace_projection (j.comp C) u
  let g := Matrix.of fun i k => v (.inr (.inl (i,k)))
  let h := Matrix.of fun i k => v (.inr (.inr (.inl (i,k))))
  let c := v (.inr (.inr (.inr 0)))
  let d := v (.inr (.inr (.inr 1)))
  have he : traceVariables x g h c d = v := by
    funext i
    rcases i with i|i
    · have h₀ := hv (X (.inl i) - C (x i)) (by
        rw [map_sub,eval₂Hom_X',eval₂Hom_C]
        change j (X i) - j (C (x i)) ∈ _
        rw [←map_sub]
        apply hj
        simp)
      rw [map_sub,eval_X,eval_C] at h₀
      exact (sub_eq_zero.mp h₀).symm
    · rcases i with i|i
      · rfl
      rcases i with i|i
      · rfl
      fin_cases i <;> rfl
  exact ⟨g,h,c,d,by rw [he]; exact hv⟩


theorem trace_section_map {T : Type} [CommRing T] (φ : R →+* T) (a b : R) :
    (fun i => φ (SectionKernel.pfaffianSection a b i)) =
      SectionKernel.pfaffianSection (φ a) (φ b) := by
  funext i
  fin_cases i <;> simp [SectionKernel.pfaffianSection]

theorem trace_specialize_orbit [IsAlgClosed F] [IsLocalRing R]
    (x : Fin 50 → F) (j : SliceRing F →+* R)
    (hj : ∀ p : SliceRing F, eval x p = 0 → j p ∈ IsLocalRing.maximalIdeal R)
    (G H : Matrix N N R) (a b : R) (hd : G.det * H.det^2 = 1)
    (hy : pfaffianActionMatrix G H *ᵥ (j ∘ X) = SectionKernel.pfaffianSection a b) :
    ∃ (c d : F) (g h : M), g.det * h.det^2 = 1 ∧
      pfaffianActionMatrix g h *ᵥ x = SectionKernel.pfaffianSection c d := by
  obtain ⟨g,h,c,d,hv⟩ := trace_projection_data x j hj G H a b
  let P := MvPolynomial TraceVariables F
  let A := Matrix.of fun i k => X (R:=F) (.inr (.inl (i,k)) : TraceVariables)
  let B := Matrix.of fun i k => X (R:=F) (.inr (.inr (.inl (i,k))) : TraceVariables)
  let z : Fin 50 → P := fun i => X (.inl i)
  let α : P := X (.inr (.inr (.inr 0)))
  let β : P := X (.inr (.inr (.inr 1)))
  let φ := eval₂Hom (j.comp C) (traceVariables (j ∘ X) G H a b)
  let ψ := eval (traceVariables x g h c d)
  have hx : A.map φ = G ∧ B.map φ = H ∧ (fun i => φ (z i)) = j ∘ X ∧ φ α = a ∧ φ β = b := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · ext i k; simp [A,φ,traceVariables]
    · ext i k; simp [B,φ,traceVariables]
    · funext i; simp [z,φ,traceVariables]
    · simp [α,φ,traceVariables]
    · simp [β,φ,traceVariables]
  have hy' : A.map ψ = g ∧ B.map ψ = h ∧ (fun i => ψ (z i)) = x ∧ ψ α = c ∧ ψ β = d := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · ext i k; simp [A,ψ,traceVariables]
    · ext i k; simp [B,ψ,traceVariables]
    · funext i; simp [z,ψ,traceVariables]
    · simp [α,ψ,traceVariables]
    · simp [β,ψ,traceVariables]
  obtain ⟨hA,hB,hz,hα,hβ⟩ := hx
  obtain ⟨hA',hB',hz',hα',hβ'⟩ := hy'
  refine ⟨c,d,g,h,?_,?_⟩
  · have he := hv (pfaffianMatrixCharacter A B - 1) (by
      change φ _ ∈ _
      rw [map_sub,map_one,pfaffianMatrixCharacter_map,hA,hB,pfaffianMatrixCharacter,hd,sub_self]
      exact Ideal.zero_mem _)
    change ψ _ = 0 at he
    rw [map_sub,map_one,pfaffianMatrixCharacter_map,hA',hB'] at he
    exact sub_eq_zero.mp he
  · funext i
    have he := hv ((pfaffianActionMatrix A B *ᵥ z) i - SectionKernel.pfaffianSection α β i) (by
      change φ _ ∈ _
      rw [map_sub,congrFun (pfaffianActionVector_map φ A B z) i,
        congrFun (trace_section_map φ α β) i,hA,hB,hz,hα,hβ,hy,sub_self]
      exact Ideal.zero_mem _)
    change ψ _ = 0 at he
    rw [map_sub,congrFun (pfaffianActionVector_map ψ A B z) i,
      congrFun (trace_section_map ψ α β) i,hA',hB',hz',hα',hβ'] at he
    exact sub_eq_zero.mp he

end SelmerRank.HigherRecord
