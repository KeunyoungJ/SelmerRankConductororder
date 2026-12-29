import SelmerRank.IdealResidueCRT

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open NumberField
open scoped NumberField Classical BigOperators

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K]

theorem integralVectorResidue_packing (I : NonzeroIntegralIdeal K) (d : ℕ)
    (S : Finset (Fin d→𝓞 K)) (B : ℝ) (hB : 0≤B) (hI : (I.val.absNorm:ℝ)≤B^(Module.finrank ℚ K))
    (hS : ∀ x∈S,∀ i,x i∈integralArchBox B)
    (hres : ∀ x∈S,∀ y∈S,idealVectorResidue I d x=idealVectorResidue I d y) :
    (S.card:ℝ)≤(2*3^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/I.val.absNorm))^d := by
  let T (i : Fin d) := S.image fun x=>x i
  let c : ℝ := 2*3^(Module.finrank ℚ K)*(B^(Module.finrank ℚ K)/I.val.absNorm)
  have hT (i : Fin d) : ((T i).card:ℝ)≤c := by
    apply integralIdealResidue_packing_small I (T i) B hB hI
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact hS a ha i
    · intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact (idealVectorResidue_eq_iff I d a b).mp (hres a ha b hb) i
  have hsub : S⊆Fintype.piFinset T := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i=>Finset.mem_image.mpr ⟨x,hx,rfl⟩
  calc
    (S.card:ℝ)≤((Fintype.piFinset T).card:ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ i : Fin d,((T i).card:ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]
    _ ≤ ∏ _i : Fin d,c := Finset.prod_le_prod₀ (fun i _=>by positivity) (fun i _=>hT i)
    _ = _ := by simp [c]

end SelmerRank
