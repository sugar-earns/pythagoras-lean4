# Pythagoras in Lean 4

A Lean 4 proof of the Pythagorean theorem, written for Taskmarket
task TSK-493X525V. The proof is in `Pythagoras/Pythagorean.lean`. It
compiles with no errors, no `sorry`, and no new axioms.

## How to check it

You need Lean 4.36.0 and Mathlib v4.36.0, both pinned by this project
(`lean-toolchain` and `lakefile.toml`).

```sh
lake exe cache get   # fetch the precompiled Mathlib oleans
lake build           # build this project and check the proof
```

The last line of the proof file runs `#print axioms pythagorean`. It
reports only the three standard axioms Lean always relies on
(`propext`, `Classical.choice`, `Quot.sound`). There is no `sorryAx`,
so the proof is complete, and no new axiom is introduced anywhere.

## The theorem

```lean
theorem pythagorean {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪A - C, B - C⟫_ℝ = 0) :
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2
```

`A`, `B`, and `C` are points in the Euclidean plane. The hypothesis
`⟪A - C, B - C⟫_ℝ = 0` says the angle at `C` is a right angle: the
vectors from `C` to `A` and from `C` to `B` have inner product zero.
The conclusion is the familiar relation: the square of the hypotenuse
`AB` equals the sum of the squares of the legs `AC` and `BC`. Distance
here is the ordinary Euclidean distance, and `‖x‖` is the length of a
vector.

## How the proof works, step by step

The proof has two parts: a vector lemma, then the triangle.

### 1. Perpendicular vectors add like Pythagoras

The lemma is `norm_add_sq_of_inner_eq_zero`. It says that for any two
vectors `x` and `y` in a real inner product space, if their inner
product is zero, then `‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2`.

The calculation goes like this:

```lean
‖x + y‖ ^ 2 = ⟪x + y, x + y⟫_ℝ
```

The squared length of a vector is its inner product with itself. That
is the lemma `real_inner_self_eq_norm_sq`, used backwards.

```lean
            = ⟪x, x⟫_ℝ + ⟪x, y⟫_ℝ + ⟪y, x⟫_ℝ + ⟪y, y⟫_ℝ
```

Expanding the inner product of a sum with itself gives four terms:
each part of the first sum paired with each part of the second. That
is the lemma `inner_add_add_self`.

```lean
            = ‖x‖ ^ 2 + 0 + 0 + ‖y‖ ^ 2
```

Now the hypothesis does its work. The two cross terms `⟪x, y⟫_ℝ` and
`⟪y, x⟫_ℝ` are both zero: the first is zero by the hypothesis, and the
second equals the first because the real inner product is symmetric
(`real_inner_comm`). The two remaining terms are self inner products,
so they become squared lengths again.

```lean
            = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

Adding zero changes nothing, and the lemma is proved. Notice that
nothing here quotes a ready made Pythagoras theorem from Mathlib. The
algebra is done out in the open, one rewrite at a time.

### 2. From vectors to the triangle

The triangle proof applies the lemma to the two leg vectors. The
hypotenuse vector `A - B` is the sum of the leg vectors:

```lean
A - B = (A - C) + (C - B)
```

That is plain vector arithmetic, handled by the `abel` tactic. The
two leg vectors are perpendicular: the hypothesis says `A - C` is
perpendicular to `B - C`, and flipping the second leg to `C - B` only
changes the sign of the inner product (`inner_neg_right`), so it stays
zero.

Finally, distance is the length of the difference vector
(`dist_eq_norm_sub`), and the length of `C - B` equals the length of
`B - C` (`norm_sub_rev`), which turns the lemma's conclusion into
exactly the statement about the three side lengths.

## A beginner guide to how Lean works

Lean is a proof assistant: a program that checks mathematical proofs
with complete rigour. You write the proof in a formal language, and
Lean either accepts it or tells you exactly where it fails. A proof
that Lean accepts is correct by construction, because every step has
been checked against the rules of logic.

### Types and propositions

In Lean, every value has a type. A natural number has type `ℕ`, a real
number has type `ℝ`, and a point in the plane has type
`EuclideanSpace ℝ (Fin 2)`. A proposition, a statement that can be
true or false, is also a type: the type `dist A B ^ 2 = dist A C ^ 2 +
dist B C ^ 2` is the type of proofs of that equation. To prove a
statement means to produce a value of that type. That is the
propositions as types idea: a proof is a program, and its type is the
statement it proves.

### Tactics

A tactic is a command that builds a proof step by step, working
backwards from the goal. In this file you can see several:

- `rw` rewrites the goal using an equation, replacing one side with
  the other.
- `calc` chains a sequence of equalities, so a calculation reads top
  to bottom like on paper.
- `have` introduces an intermediate fact and proves it before moving
  on.
- `abel` solves goals that follow from the rules of addition and
  subtraction alone.
- `ring` proves equalities that follow from the rules of addition and
  multiplication alone.

Each tactic transforms the goal into simpler goals, until nothing is
left to prove.

### The kernel

Behind the tactics sits the kernel, a small and trusted checker at the
heart of Lean. Tactics produce proof terms, and the kernel rechecks
every proof term from scratch, independently of the tactics that built
it. That is why a Lean proof is trustworthy even though the tactics
are complicated: only the kernel's verdict matters, and the kernel is
deliberately small. If the kernel accepts a proof, the proof is valid.
The command `#print axioms` lists every axiom a proof depends on, so
you can see there is nothing hidden.

### Mathlib

Mathlib is the community library of formalised mathematics for Lean.
It contains definitions and theorems from across mathematics: numbers,
algebra, analysis, geometry, topology, and much more. This proof uses
a small corner of it: inner product spaces, the Euclidean plane, and
the basic facts about distance and norms, plus the `abel` and `ring`
tactics. The proof file imports only those modules, and the
`lake exe cache get` command downloads precompiled versions so you do
not have to build the library yourself.

## Where Lean is used beyond this

- **Research mathematics.** Large formalisation projects record
  modern results in Lean, from the proof of Fermat's Last Theorem now
  in progress to the classification work in the Liquid Tensor
  Experiment. A formalised theorem can be reused by anyone, with its
  correctness already checked.
- **Verifying software and hardware.** Programs and circuits can be
  modelled in Lean and proved correct, so bugs are caught by proof
  rather than by testing alone. Compilers, operating system kernels,
  and cryptographic code are all targets for this kind of work.
- **Cryptography.** Protocols and primitives can be specified and
  proved secure in a proof assistant, which gives stronger guarantees
  than a paper argument that a reader might misread.
- **AI theorem proving.** Machine learning systems are trained to
  write Lean proofs, and Lean's kernel gives an objective check on
  what they produce, which makes it a natural meeting point for AI
  and mathematics.
- **Teaching.** Because Lean gives immediate feedback, students can
  learn proof by doing: a wrong step is flagged at once, and a
  finished proof is a certificate that the argument is airtight.

## Versions

- Lean 4.36.0 (see `lean-toolchain`)
- Mathlib v4.36.0 (see `lakefile.toml`)
- Check with `lake build`
