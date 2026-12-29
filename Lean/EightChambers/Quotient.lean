module

public import EightChambers.Retraction
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Basic

/-!
# The deformation on the antipodal quotient

We use the model of the quadric complement by normalized lifts up to sign.
The parameter runs from the identity at one to the real locus at zero.
Joint continuity follows from the quotient map and local compactness of
the parameter interval.
-/

@[expose] public noncomputable section

namespace EightChambers.Retraction

abbrev Lift := {z : Point // OnLift z}

/-- Both the real and imaginary coordinates change sign together. -/
def antipodal : Setoid Lift where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := by
      intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    trans := by
      intro x y z h k
      rcases h with h | h
      · rw [h]
        exact k
      · rcases k with k | k
        · exact Or.inr (by rw [h, k])
        · exact Or.inl (by rw [h, k, neg_neg])
  }

abbrev Model := Quotient antipodal

def project (x : Lift) : Model := Quotient.mk antipodal x

theorem project_eq (x y : Lift) :
    project x = project y ↔ x.val = y.val ∨ x.val = -y.val :=
  Quotient.eq (r := antipodal) (x := x) (y := y)

theorem quotient_project : Topology.IsQuotientMap project :=
  isQuotientMap_quotient_mk' (s := antipodal)

/-- The real locus is independent of the choice of normalized lift. -/
def realLocus : Set Model := by
  refine Quotient.lift (fun x : Lift => x.val.2 = 0) ?_
  intro x y h
  change x.val = y.val ∨ x.val = -y.val at h
  rcases h with h | h
  · rw [h]
  · simp [h]

def wall (i : Fin 4) : Set Model := by
  refine Quotient.lift (fun x : Lift => OnWall i x.val) ?_
  intro x y h
  change x.val = y.val ∨ x.val = -y.val at h
  rcases h with h | h
  · rw [h]
  · simp [h, OnWall]

@[simp] theorem project_mem_real (x : Lift) : project x ∈ realLocus ↔ x.val.2 = 0 := Iff.rfl

@[simp] theorem project_mem_wall (i : Fin 4) (x : Lift) :
    project x ∈ wall i ↔ OnWall i x.val := Iff.rfl

def moveLift (s : unitInterval) (x : Lift) : Lift :=
  ⟨deform s x.val, deform_lift s.property x.property⟩

def move (s : unitInterval) : Model → Model := by
  refine Quotient.lift (fun x : Lift => project (moveLift s x)) ?_
  intro x y h
  change x.val = y.val ∨ x.val = -y.val at h
  apply (project_eq (moveLift s x) (moveLift s y)).mpr
  change deform s x.val = deform s y.val ∨ deform s x.val = -deform s y.val
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, deform_neg])

theorem move_project (s : unitInterval) (x : Lift) :
    move s (project x) = project (moveLift s x) := rfl

theorem continuous_move :
    Continuous (fun p : unitInterval × Model => move p.1 p.2) := by
  apply quotient_project.continuous_lift_prod_right
  have h : Continuous (fun p : unitInterval × Lift => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h' : Continuous (fun p : unitInterval × Lift => moveLift p.1 p.2) :=
    (continuous_deform.comp h).subtype_mk (fun p => deform_lift p.1.property p.2.property)
  exact quotient_project.continuous.comp h'

@[simp] theorem move_one (z : Model) : move 1 z = z := by
  refine Quotient.inductionOn z ?_
  intro x
  exact (project_eq (moveLift 1 x) x).mpr (Or.inl (deform_one x.val))

theorem move_zero_real (z : Model) : move 0 z ∈ realLocus := by
  refine Quotient.inductionOn z ?_
  intro x
  exact deform_zero_real x.val

theorem move_fixes_real (s : unitInterval) (z : Model) :
    z ∈ realLocus → move s z = z := by
  refine Quotient.inductionOn z ?_
  intro x hx
  exact (project_eq (moveLift s x) x).mpr (Or.inl (deform_fixes_real s (z := x.val) hx))

theorem move_wall (s : unitInterval) (i : Fin 4) : Set.MapsTo (move s) (wall i) (wall i) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro x hx
  exact deform_wall s (i := i) (z := x.val) hx

/-- The endpoint as a continuous map with codomain the real locus. -/
def realRetraction : C(Model, realLocus) where
  toFun z := ⟨move 0 z, move_zero_real z⟩
  continuous_toFun :=
    (continuous_move.comp (continuous_const.prodMk continuous_id :
      Continuous (fun z : Model => ((0 : unitInterval), z)))).subtype_mk move_zero_real

theorem realRetraction_leftInverse :
    Function.LeftInverse realRetraction (Subtype.val : realLocus → Model) := by
  intro x
  exact Subtype.ext (move_fixes_real 0 x.val x.property)

/-- The entire homotopy preserves each wall and fixes the real locus pointwise. -/
def strongDeformation :
    ContinuousMap.HomotopyWith
      (⟨fun z => (realRetraction z).val, continuous_subtype_val.comp realRetraction.continuous⟩ :
        C(Model, Model))
      (ContinuousMap.id Model)
      (fun f => (∀ z ∈ realLocus, f z = z) ∧ ∀ i, Set.MapsTo f (wall i) (wall i)) where
  toFun p := move p.1 p.2
  continuous_toFun := continuous_move
  map_zero_left _ := rfl
  map_one_left := move_one
  prop' s := ⟨move_fixes_real s, move_wall s⟩

end EightChambers.Retraction
