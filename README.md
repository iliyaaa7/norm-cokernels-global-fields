# From the idèle class norm index to infinitely many nonsplit places

Iliya Ravesh · December 2026

The manuscript answers [MathOverflow 507309](https://mathoverflow.net/questions/507309). It deduces infinitude of the divisor, idèle, and field norm cokernels from the abelian class field norm theorem, openness of local norms, and weak approximation. For each prime dividing the Galois degree it constructs infinitely many valuation coordinates that give an infinite elementary abelian quotient.

- [Manuscript (PDF)](paper/MO507309.pdf)
- [LaTeX source](Manuscript.tex)
- [Lean source](MO507309.lean)
- [Left to Solve problem](https://lefttosolve.com/p/mo-507309)

## Reproduce the formal checks

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO507309.lean
```

The Lean file checks the local-to-global argument, transfer across finite fibers, and infinitude of the quotient from finite-coordinate approximation. The arithmetic inputs are explicit parameters to these lemmas. The manuscript supplies the completed-field argument and cites the class field norm theorem.

OpenAI Codex assisted in developing the proof, writing the Lean code, and drafting the manuscript.

## Formal target

[VerifiedTarget.lean](VerifiedTarget.lean) proves the full abstract implication in the Left to Solve statement. Run `lake env lean VerifiedTarget.lean` after setup. The proof constructs restricted local lifts, passes to an intermediate field and uses finite representatives to obtain all three infinite cokernels. It assumes the arithmetic inputs specified by the statement, including weak approximation over intermediate fields and the cyclic norm-index equivalences. Instantiating these structures with actual fields remains outside the formalization. OpenAI Codex assisted with this proof.
