module

public import Mathlib
public import EightChambers.Chambers

/-!
# Orientations in the relative face diagram

The ordered face on the walls in `I` retains the vertices outside `I`.
Its ordinary boundary has the extra sign `(-1)^I.card`. The same face
of that boundary also occurs by deleting a wall label from a larger set.
We check cancellation at each incidence, then evaluate the vertex where
walls 1, 2 and 3 meet.
-/

@[expose] public section

namespace EightChambers.Faces

/-- Position of vertex `j` in the ordered list of vertices outside `I`. -/
def vertexPos (I : Finset (Fin 4)) (j : Fin 4) : ℕ :=
  ((Finset.Iio j).filter fun i => i ∉ I).card

/-- Position of the label being deleted from the ordered wall set `J`. -/
def wallPos (J : Finset (Fin 4)) (j : Fin 4) : ℕ :=
  ((Finset.Iio j).filter fun i => i ∈ J).card

theorem positions_add (I : Finset (Fin 4)) (j : Fin 4) :
    wallPos (insert j I) j + vertexPos I j = j.val := by
  have h : ((Finset.Iio j).filter fun i => i ∈ insert j I) =
      ((Finset.Iio j).filter fun i => i ∈ I) := by
    apply Finset.filter_congr
    intro i hi
    have hij : i ≠ j := ne_of_lt (Finset.mem_Iio.mp hi)
    simp [hij]
  unfold wallPos vertexPos
  rw [h, Finset.card_filter_add_card_filter_not, Fin.card_Iio]

def exponent (I : Finset (Fin 4)) : ℕ :=
  (∑ i ∈ I, i.val) + I.card * (I.card + 1) / 2

/-- The chamber orientation is the product of its signs by `corner_sign`. -/
def coefficient (s : Fin 8) (I : Finset (Fin 4)) : ℚ :=
  corner s * (-1) ^ exponent I

@[simp] theorem coefficient_empty (s : Fin 8) : coefficient s ∅ = corner s := by
  simp [coefficient, exponent]

private theorem triangular_succ (p : ℕ) :
    (p + 1) * (p + 1 + 1) / 2 = p * (p + 1) / 2 + p + 1 := by
  rw [show (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) by ring]
  omega

theorem exponent_insert (I : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ I) :
    exponent (insert j I) = exponent I + (I.card + j.val + 1) := by
  unfold exponent
  rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, triangular_succ]
  omega

theorem coefficient_insert (s : Fin 8) (I : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ I) :
    coefficient s (insert j I) = (-1 : ℚ) ^ (I.card + j.val + 1) * coefficient s I := by
  unfold coefficient
  rw [exponent_insert I j hj, pow_add]
  ring

private theorem opposite_signs (p v m j : ℕ) (h : m + v = j) :
    (-1 : ℚ) ^ p * (-1) ^ v + (-1) ^ m * (-1) ^ (p + j + 1) = 0 := by
  rw [← pow_add, ← pow_add, show m + (p + j + 1) = p + v + 1 + 2 * m by omega,
    pow_add (-1 : ℚ) (p + v + 1) (2 * m), pow_mul, pow_succ]
  norm_num

/-- The ordinary boundary and the alternating wall deletion cancel.
For a nonempty boundary face of the tetrahedron one has `I.card < 3`. -/
theorem face_cancellation (s : Fin 8) (I : Finset (Fin 4)) (j : Fin 4) (hj : j ∉ I) :
    (-1 : ℚ) ^ I.card * (-1) ^ vertexPos I j * coefficient s I +
      (-1) ^ wallPos (insert j I) j * coefficient s (insert j I) = 0 := by
  rw [coefficient_insert s I j hj,
    ← mul_assoc ((-1 : ℚ) ^ wallPos (insert j I) j) _ (coefficient s I),
    ← add_mul, opposite_signs _ _ _ _ (positions_add I j), zero_mul]

theorem triple_exponent : exponent {1, 2, 3} = 12 := by
  have h₁ : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) := by decide
  have h₂ : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  unfold exponent
  rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton,
    Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
    Finset.card_singleton]
  rfl

theorem triple_coefficient (s : Fin 8) : coefficient s {1, 2, 3} = corner s := by
  norm_num [coefficient, triple_exponent]

/-- Only the simplex pairs nontrivially with this vertex coefficient. -/
theorem triple_periods :
    periods (fun s => coefficient s {1, 2, 3}) = ![0, 0, 0, 0, 0, 0, 0, 1] := by
  rw [show (fun s => coefficient s {1, 2, 3}) = corner from funext triple_coefficient]
  exact periods_corner

end EightChambers.Faces
