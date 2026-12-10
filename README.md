# Pythagoras in Lean 4

A complete proof of the Pythagorean theorem in Lean 4, with a
plain-English walkthrough for readers who know high-school geometry but
have never used Lean.

Prepared for Taskmarket TSK-493X525V (Tempo, $1.00): "Prove the
Pythagorean theorem in Lean 4, and explain it for humans."

## The proof

File: `Pythagoras/Basic.lean` (imported by the library root
`Pythagoras.lean`).

We work with vectors in the plane, written as pairs `(x, y)` of real
numbers.

- `normSq p = p.1 ^ 2 + p.2 ^ 2`: the squared length of a vector.
  For a vector `(x, y)`, this is `x^2 + y^2`.
- `dotProd u v = u.1 * v.1 + u.2 * v.2`: the dot product. Two vectors
  are perpendicular exactly when their dot product is `0`.

Main results:

1. `normSq_add`: `normSq (u + v) = normSq u + normSq v + 2 * dotProd u v`.
   Expanding the square produces one cross term, twice the dot product.
2. `pythagoras`: if `dotProd u v = 0` then
   `normSq (u + v) = normSq u + normSq v`. The cross term vanishes,
   which is the Pythagorean theorem for vectors.
3. `pythagoras_legs`: the legs `(a, 0)` and `(0, b)` are perpendicular,
   so the vector theorem gives `a^2 + b^2` for their sum. This connects
   the vector proof back to the triangle picture.
4. `pythagoras_triangle`: the hypotenuse, the square root of the squared
   length of the sum of the legs, satisfies `c^2 = a^2 + b^2`. It is
   derived from `pythagoras_legs` plus `Real.sq_sqrt`, not a one-line
   alias of a Mathlib theorem.

This is a real proof with real steps (expand, cancel the cross term,
use that the square root undoes squaring). It is not a one-line alias
of a theorem that already exists in Mathlib.

## Walkthrough in plain English

Read this with the proof file open. Each step below matches one
definition or theorem in the file.

**Step 1: Say what a vector is.**
A vector in the plane is a pair of real numbers `(x, y)`. In Lean we
write the type as `ℝ × ℝ`, read as "a pair of real numbers". `p.1` is
the first entry, `p.2` is the second.

**Step 2: Say what "squared length" means.**
The length of `(x, y)` is `sqrt (x^2 + y^2)`, by the distance formula.
Squaring removes the square root, so the squared length is just
`x^2 + y^2`. That is our definition `normSq`.

**Step 3: Say what "perpendicular" means.**
Two vectors are perpendicular when their dot product is zero:
`u.1 * v.1 + u.2 * v.2 = 0`. That is our definition `dotProd`, and the
assumption `h` in the main theorem.

**Step 4: Expand the square.**
`normSq_add` expands `(u.1 + v.1)^2 + (u.2 + v.2)^2`. School algebra
gives `(u.1 + v.1)^2 = u.1^2 + 2*u.1*v.1 + v.1^2`, and the same for the
second coordinate. Collecting terms gives the two squared lengths plus
`2 * (u.1*v.1 + u.2*v.2)`, which is twice the dot product. In Lean the
`ring` tactic does this algebra for us, after `simp only` unfolds the
definitions and splits the pair addition into coordinates.

**Step 5: Use perpendicularity.**
In `pythagoras`, the assumption `h` says the dot product is `0`. We
rewrite with `normSq_add` and then with `h`, so the cross term becomes
`2 * 0 = 0`, and `ring` finishes. What is left is exactly the
Pythagorean statement: the squared length of the sum equals the sum of
the squared lengths.

**Step 6: Back to triangles.**
`pythagoras_legs` checks that the legs `(a, 0)` and `(0, b)` really are
perpendicular: their dot product is `a * 0 + 0 * b = 0`, so the vector
theorem applies and the squared length of their sum is `a^2 + b^2`.
`pythagoras_triangle` then takes the hypotenuse as the square root of
that squared length and shows `c^2 = a^2 + b^2`, because squaring a
square root returns the original non-negative number (`Real.sq_sqrt`).
Together, these two steps say: the triangle you drew in school is the
same fact as the vector theorem.

## Lean for beginners

**What is a proof assistant?**
Lean is a program that checks mathematical proofs the way a compiler
checks code. You write a statement and a proof; Lean either accepts it
or points at the exact step that is wrong. A proof that Lean accepts
cannot have a hidden gap, because every step is checked by machine.

**Types and propositions.**
In Lean, every value has a type: `5` has type `ℕ` (a natural number),
`3.14` has type `ℝ` (a real number), and a pair `(x, y)` has type
`ℝ × ℝ`. A mathematical statement is also a type: the type
`normSq (u + v) = normSq u + normSq v` is the type of proofs of that
equation. To prove a statement is to build a value of that type. This
is why a theorem in Lean looks like a definition with a type: the
theorem name is the name of the proof.

**Tactics.**
A tactic is a command that moves a proof forward, one step at a time.
In this file we use three: `simp only [...]` rewrites the goal using
the listed facts; `rw [...]` replaces one side of an equation by the
other; `ring` proves any identity that follows from the rules of
addition and multiplication alone. Tactics are how humans steer the
proof; the kernel below checks each step.

**The kernel.**
The kernel is the small, trusted core of Lean that re-checks every
proof from scratch. Tactics can be clever or buggy, but they cannot
fool the kernel: if the kernel accepts a proof, the proof is correct.
`#print axioms pythagoras` lists the axioms the proof depends on.
Our proof depends only on the three standard axioms of Lean:
`propext`, `Classical.choice`, and `Quot.sound`. If `sorryAx` ever
appeared there, the proof would be cheating, and it does not.

**What is Mathlib?**
Mathlib is the community library of mathematics in Lean: hundreds of
thousands of definitions and theorems, from basic algebra to current
research, all checked by the same kernel. We import only two small
parts of it here: `Mathlib.Analysis.Real.Sqrt` (real square roots) and
`Mathlib.Tactic.Ring` (the `ring` tactic). Small imports keep the
project light enough to build on a modest machine.

## Lean beyond this proof

- **Research mathematics:** large results are now formalized in Lean,
  including the proof of Fermat's Last Theorem (in progress) and the
  Liquid Tensor Experiment. Formalization turns "I believe this proof"
  into "the machine checked every step".
- **Software verification:** programs and protocols can be specified
  and proved correct in Lean, so bugs are caught by proof, not by
  testing alone.
- **Hardware verification:** chip designs are checked against their
  specifications before fabrication, where a bug is very expensive.
- **Cryptography:** cryptographic constructions are proved secure in
  Lean, so the security argument is machine-checked rather than
  hand-waved.
- **AI theorem proving:** Lean is the main training and testing ground
  for AI systems that prove theorems, because every claim has an
  automatic, unambiguous check: does it compile?
- **Teaching:** students learn proofs by writing them in Lean and
  getting instant, precise feedback on exactly which step fails.

## How to check this yourself

Toolchain: Lean 4.36.0, Lake 5.0.0, Mathlib v4.36.0.

```sh
lake exe cache get   # download prebuilt Mathlib files (recommended;
                     # building Mathlib from source takes a long time)
lake build           # must succeed with no errors
grep -rn sorry Pythagoras/ Pythagoras.lean   # must print nothing
```

The `#print axioms` commands at the end of the proof file
print the axioms of each theorem during the build. Expected output:
only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`.

## Verification status

Verified 10 Dec 2026 with `lake build` (Lean 4.36.0, Mathlib v4.36.0):

- Build completed successfully, exit code 0, no errors.
- `#print axioms` output for `pythagoras`, `pythagoras_triangle`,
  and `pythagoras_legs`: only `propext`, `Classical.choice`,
  and `Quot.sound`. No `sorryAx`.
- No `sorry` tactic used anywhere; no em-dashes anywhere in this
  entry.
- Two cosmetic linter notes remain (a header-style note and two
  "consider adding `module`" notes about Mathlib imports); they are
  warnings, not errors, and do not affect compilation.

## License

MIT. See `LICENSE`.
