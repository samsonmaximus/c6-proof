# Auditing the headline theorem

A formal proof is only as good as its statement. This note lists what to check so that
`Erdos811.erdos811_C6_proved` means what the paper says, and that it is not true for a trivial reason.

## 1. The theorem proved is the theorem stated

`lean/Erdos811/Remaining/Final.lean` ends with

```lean
theorem erdos811_C6_proved :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ χ : Colouring (Fin (6 * d + 1)), Balanced d χ → HasRainbowC6 χ := ...
example : type_of% @erdos811_C6 := erdos811_C6_proved
#print axioms Erdos811.erdos811_C6_proved
```

The `example` makes Lean confirm that the proved theorem has exactly the type of the target
`erdos811_C6` in `Statement.lean`. That target is a stub with `sorry`, and it is the only `sorry` in the
development. The `#print axioms` line must list `propext`, `Classical.choice`, `Quot.sound` and
`native_decide` axioms (named `…._native.native_decide.ax_…`) only, and no `sorryAx`. The rebuild script checks this
automatically (stage `axioms`).

## 2. The definitions mean what they should

All of them are in `lean/Erdos811/Statement.lean`, about 60 lines.

- **`Colouring V := TopEdgeLabeling V (Fin 6)`.** This is Mathlib's type of labellings of the edges of the
  complete graph on `V`, the same type Mathlib uses for Ramsey theory. There are no values on the diagonal,
  and `χ.get x y h = χ.get y x h.symm` holds by construction.
- **`Balanced d χ`.** For each colour `c`, the graph of `c`-coloured edges is `d`-regular (Mathlib's
  `IsRegularOfDegree`). `balanced_iff_card` unfolds this to: for all `c` and `v`, exactly `d` vertices `w ≠ v`
  have `χ(vw) = c`.
- **`HasRainbowC6 χ`.** There is an injective `f : Fin 6 ↪ V` (six distinct vertices) such that the six
  colours `χ(f i, f (i+1))`, with `i+1` computed mod 6, are pairwise distinct. The six edges
  `f0f1, …, f5f0` of a closed walk on six distinct vertices form a 6-cycle, so this is a rainbow $C_6$
  (`hasRainbowC6_iff` unfolds it).
- **`Fin (6 * d + 1)`.** The vertex set has $6d+1$ elements, as balance forces (`Balanced.card_eq`).

The definitions are also tested on examples:

| Lemma | What it shows |
|---|---|
| `χ13_balanced` | the cyclic colouring of $K_{13}$ is balanced with $d = 2$ |
| `χ13_hasRainbowC6` | and it has a rainbow $C_6$ (the cycle 0–1–3–6–2–7 with differences 1, …, 6) |
| `χ13_hex13'_not_rainbow` | the cycle 0–1–2–3–4–5 in the same colouring is not rainbow (so the predicate is not trivially true) |
| `not_balanced_of_odd` | for odd $d$ no balanced colouring exists (handshake lemma) |

## 3. The hypothesis is not vacuous

If balanced colourings of $K_{6d+1}$ existed for only finitely many $d$, the theorem would be true for no
reason. `lean/Erdos811/Nonvacuous.lean` rules this out:

```lean
theorem exists_balanced_iff (d : ℕ) : (∃ χ : Colouring (Fin (6 * d + 1)), Balanced d χ) ↔ Even d
theorem hypothesis_satisfiable (d₀ : ℕ) : ∃ d ≥ d₀, ∃ χ : Colouring (Fin (6 * d + 1)), Balanced d χ
```

The witness is the cyclic colouring. Put the $6d+1$ vertices on a circle and colour the edge $xy$ by its
circular distance minus one, mod 6. Each colour gets $d/2$ of the distances $1, …, 3d$, and every vertex
has two neighbours at each distance. These theorems use only the three standard axioms, with no
`native_decide`. Together with the main theorem, they give infinitely many $d$ for which balanced colourings
exist and every one of them has a rainbow $C_6$.

## 4. What remains to be trusted

- Lean's kernel, and for the 1,835 `native_decide` calls, Lean's compiler. Each of those calls runs a checker
  written in Lean whose soundness is proved in Lean, on concrete certificate data.
- That the build you check is the build of this repository. Rebuild it yourself with
  `lean/scripts/rebuild_from_clone.sh all` (README, Level 3).
