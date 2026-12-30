import Simplex

/-!
Run after building the project. The hypotheses are part of the theorem
types. They are distinct from axioms reported by the kernel.
-/

#check RationalSimplex.published
#check RationalSimplex.counterexample
#print RationalSimplex.Result
#print SimplexGeometry.sphereVolume
#print RationalSimplex.J
#print RationalSimplex.Schlafli
#print Periods.Compatible
#print Periods.Presentation
#print PathAction.Data
#print Dyadic.Covers

#print axioms SimplexGeometry.normals_spec
#print axioms SimplexGeometry.dihedral_gram
#print axioms SimplexGeometry.unitBall_pos
#print axioms RationalSimplex.period_eq
#print axioms PathAction.Data.loop_action
#print axioms PathAction.Data.independent
#print axioms Dyadic.shift
#print axioms Dyadic.spans₂
#print axioms Periods.rigidity
#print axioms Periods.fixedLine
#print axioms RationalSimplex.published
#print axioms RationalSimplex.counterexample
