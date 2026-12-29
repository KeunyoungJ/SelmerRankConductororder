import SelmerRank.MatrixSpanCentralAction
import SelmerRank.MatrixSpanLocalIntegral

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix NumberField
open scoped Classical NumberField

namespace SelmerRank
variable {K : Type} [Field K] [NumberField K] (v : FinitePrime K)

theorem quadricVectorTransform_projective_integral_iff (a : Fin 20→LocalField v)
    (g g' : Matrix (Fin 2) (Fin 2) (LocalField v)) (h h' : Matrix (Fin 4) (Fin 4) (LocalField v))
    (hd : g.det*h.det=1) (hd' : g'.det*h'.det=1)
    (hg : localProjectiveMatrixRel v g g') (hh : localProjectiveMatrixRel v h h') :
    localVectorIntegral v (quadricVectorTransform a g' h') ↔
      localVectorIntegral v (quadricVectorTransform a g h) := by
  obtain ⟨t,ht,U,V,hU,hV,_,h1,h2⟩ := constrainedPairCoset_of_projective v (k:=1) (by decide) (by decide)
    g g' h h' (by simpa using hd) (by simpa using hd') hg hh
  rw [h1,h2,quadricVectorTransform_central _ _ _ _ ht,← quadricVectorTransform_mul]
  exact quadricVectorTransform_localIntegral_iff v _ U V hU hV

theorem pfaffianVectorTransform_projective_integral_iff (a : Fin 50→LocalField v)
    (g g' h h' : Matrix (Fin 5) (Fin 5) (LocalField v))
    (hd : g.det*h.det^2=1) (hd' : g'.det*h'.det^2=1)
    (hg : localProjectiveMatrixRel v g g') (hh : localProjectiveMatrixRel v h h') :
    localVectorIntegral v (pfaffianVectorTransform a g' h') ↔
      localVectorIntegral v (pfaffianVectorTransform a g h) := by
  let : CharZero (LocalField v) := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨t,ht,U,V,hU,hV,_,h1,h2⟩ := constrainedPairCoset_of_projective v (k:=2) (by decide) (by decide)
    g g' h h' hd hd' hg hh
  rw [h1,h2,pfaffianVectorTransform_central _ _ _ _ ht,← pfaffianVectorTransform_mul]
  exact pfaffianVectorTransform_localIntegral_iff v _ U V hU hV

end SelmerRank
