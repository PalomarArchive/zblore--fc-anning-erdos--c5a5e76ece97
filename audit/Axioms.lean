/-
Copyright 2026 Zayn Blore.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import AnningErdos

/-!
# Axioms of the main results

Fails if the main result, or a key lemma, comes to depend on anything beyond Lean's three
standard axioms.
-/

/--
info: 'ErdosUlamProblem.erdos_ulam_problem.variants.anning_erdos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosUlamProblem.erdos_ulam_problem.variants.anning_erdos

/--
info: 'AnningErdos.finite_of_dist_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnningErdos.finite_of_dist_sub

/--
info: 'AnningErdos.eq_zero_of_inner_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnningErdos.eq_zero_of_inner_eq_zero
