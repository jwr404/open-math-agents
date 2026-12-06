import OMAStatements.S_mo_449731

open CategoryTheory

namespace OMA.P_mo_449731

open OMA.S_mo_449731

private inductive One : Type
  | pt

private instance : SmallCategory One where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private inductive Two : Type
  | a
  | b
  deriving DecidableEq

private instance : SmallCategory Two where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def B : Cat.{0, 0} := Cat.of One

private def proj : Two ⥤ B where
  obj _ := One.pt
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma proj_isHomLift {x y : Two} (g : x ⟶ y) {u v : B} (f : u ⟶ v) :
    proj.IsHomLift f g := by
  cases u; cases v
  have hf : f = proj.map g := rfl
  rw [hf]
  exact Functor.IsHomLift.map g

private lemma proj_isCartesian {x y : Two} (g : x ⟶ y) {u v : B} (f : u ⟶ v) :
    proj.IsCartesian f g := by
  have : proj.IsHomLift f g := proj_isHomLift g f
  refine ⟨?_⟩
  intro z g' _
  refine ⟨PUnit.unit, ⟨proj_isHomLift PUnit.unit (𝟙 u), rfl⟩, ?_⟩
  intro l _
  rfl

private lemma proj_isStronglyCartesian {x y : Two} (g : x ⟶ y) {u v : B} (f : u ⟶ v) :
    proj.IsStronglyCartesian f g := by
  have : proj.IsHomLift f g := proj_isHomLift g f
  refine ⟨?_⟩
  intro z f' g' _
  refine ⟨PUnit.unit, ⟨proj_isHomLift PUnit.unit f', rfl⟩, ?_⟩
  intro l _
  rfl

private lemma proj_isFibered : proj.IsFibered where
  exists_isCartesian' := fun f => ⟨Two.a, PUnit.unit, proj_isCartesian PUnit.unit f⟩
  comp := by
    intro _ _ _ f g _ _ _ φ ψ _ _
    exact proj_isCartesian (φ ≫ ψ) (f ≫ g)

end OMA.P_mo_449731

theorem OMA.solution : type_of% @OMA.S_mo_449731.main := by
  let X : BasedCategory.{0, 0} OMA.P_mo_449731.B :=
    { obj := OMA.P_mo_449731.Two, p := OMA.P_mo_449731.proj }
  let K : OMA.S_mo_449731.Cleavage X := fun _ _ f =>
    { source := OMA.P_mo_449731.Two.a
      hom := PUnit.unit
      isCartesian := OMA.P_mo_449731.proj_isStronglyCartesian PUnit.unit f }
  let K' : OMA.S_mo_449731.Cleavage X := fun _ _ f =>
    { source := OMA.P_mo_449731.Two.b
      hom := PUnit.unit
      isCartesian := OMA.P_mo_449731.proj_isStronglyCartesian PUnit.unit f }
  let F : BasedFunctor X X := 𝟙 X
  refine ⟨OMA.P_mo_449731.B, X, X, K, K', F,
    OMA.P_mo_449731.proj_isFibered, OMA.P_mo_449731.proj_isFibered, ?_, ?_⟩
  · intro x x' u v f g hg
    exact hg
  · refine ⟨OMA.P_mo_449731.Two.a, OMA.P_mo_449731.One.pt, PUnit.unit, ?_⟩
    intro h
    have hleft : (Arrow.mk (F.map (K OMA.P_mo_449731.Two.a OMA.P_mo_449731.One.pt PUnit.unit).hom)).left =
        (Arrow.mk (K' (F.obj OMA.P_mo_449731.Two.a) OMA.P_mo_449731.One.pt
          (PUnit.unit ≫ eqToHom (F.w_obj OMA.P_mo_449731.Two.a).symm)).hom).left :=
      congrArg Arrow.left h
    simp [F, K, K'] at hleft
