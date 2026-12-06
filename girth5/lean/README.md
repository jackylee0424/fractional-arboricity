# Lean proof: BKKP Conjecture 1.3 is false

**Status (2026-12-06): complete.** `Bkkp.bkkp_conjecture13_false : ¬ BKKPConjecture13` and its
variants build with Lean 4.29.1 + Mathlib v4.29.1, with no `sorry`, no `native_decide`, no
`axiom`; `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound` (no
`Lean.ofReduceBool`). Clean build: about 4 minutes with 8 threads, peak RSS about 20 GB.

The conjecture (Bonamy–Kardoš–Kelly–Postle, arXiv:2009.12189 v1, Conjecture 1.3): *every planar
graph of girth at least five has fractional vertex-arboricity at most 10/7.*

## Main theorems (`G5Bkkp/Main.lean`)

```lean
theorem Bkkp.bkkp_conjecture13_false          : ¬ BKKPConjecture13           -- LP form of va_f
theorem Bkkp.bkkp_conjecture13_bkkp_false     : ¬ BKKPConjecture13BKKP       -- BKKP's measure form
theorem Bkkp.bkkp_conjecture13_attained_false : ¬ BKKPConjecture13Attained   -- ∃ fractional 10/7-arborization
theorem Bkkp.bkkp_conjecture13_girth_false    : ¬ BKKPConjecture13Girth      -- hypothesis 5 ≤ G.girth

-- the witness G_7 (JSON edge list on Fin 79)
theorem Bkkp.G5.G7.planar          : IsPlanar G79
theorem Bkkp.G5.G7.five_le_egirth  : 5 ≤ G79.egirth
theorem Bkkp.G5.G7.weight_le       : IsAcyclicSet G79 F → ∑ v ∈ F, wOf W79 v ≤ 847   -- total 1211
theorem Bkkp.G5.G7.lower           : (IsFracArborization G79 c x → 173/121 ≤ c) ∧
                                     (IsMeasureArborization G79 c φ → 173/121 ≤ c)
def     Bkkp.G5.G7.iso             : G79 ≃g Gk 7

-- the family G_k (k copies of B11 between two hubs), all k
theorem Bkkp.Gk_spec (k : ℕ) (hk : 3 ≤ k) :
    IsPlanar (Gk k) ∧ 5 ≤ (Gk k).egirth ∧
      (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricity (Gk k) ∧
      (26 * k - 9 : ℝ) / (18 * k - 5) ≤ fracVertexArboricityBKKP (Gk k)
theorem Bkkp.exists_planar_girth5_gt (c : ℝ) (hc : c < 13 / 9) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      IsPlanar G ∧ 5 ≤ G.egirth ∧ c < fracVertexArboricity G ∧ c < fracVertexArboricityBKKP G
```

`173/121 > 10/7` because `173 · 7 = 1211 > 1210 = 10 · 121`. `(26k − 9)/(18k − 5) > 10/7` iff
`k ≥ 7`, and it tends to `13/9`; so the supremum of `va_f` over planar graphs of girth at least 5
is at least `13/9` (stated as `exists_planar_girth5_gt`, since no upper bound is formalised and
`sSup` of an unbounded set of reals is `0` in Mathlib). Only lower bounds on `va_f` are proved;
an exact LP computation says `va_f(G_k) = (26k − 9)/(18k − 5)`, which is not formalised.

## Witness

| Lean | JSON (sha256) | n | m | bound |
|---|---|---|---|---|
| `G7.G79 = gOf 79 E79` | `../witnesses/G7.json` (`f84481e8…`) | 79 | 126 | `va_f ≥ 173/121` |
| block `B = gOf 13 EB` | `../witnesses/B11.json` (`9e94fcd5…`) | 13 | 18 | per-state facts |

`E79`, `W79` (weights × 1211) and `EB` are copied verbatim into `G5Bkkp/Data.lean` (full sha256
in its header); `check_data.py` re-checks this against the JSON files independently of the
generator.

## Definitions (meant to be audited)

- `G5Bkkp/Statement.lean` is a verbatim copy of `../../lean/Bkkp/Statement.lean` (checked with
  `diff`): `IsPlanar` (a straight-line plane drawing; equivalent to planarity for finite simple
  graphs by Fáry, and trivially sound for a refutation), `IsAcyclicSet` (the induced subgraph is
  Mathlib-`IsAcyclic`), `IsFracArborization`/`fracVertexArboricity` (the LP form, `sInf` over a
  nonempty set), `IsMeasureArborization`/`fracVertexArboricityBKKP` (BKKP's measure form, in its
  most permissive reading). See `../../lean/README.md` for why these are faithful.
- `G5Bkkp/Conj13.lean`: the statements.
  - `BKKPConjecture13 := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsPlanar G → 5 ≤ G.egirth → fracVertexArboricity G ≤ 10/7`; `…BKKP` with
    `fracVertexArboricityBKKP`; `…Attained` with `∃ x, IsFracArborization G (10/7) x`.
  - **Girth.** Mathlib's `egirth` is the infimum of cycle lengths in `ℕ∞` (`⊤` for forests).
    `five_le_egirth_iff : 5 ≤ G.egirth ↔ NoShortCycle G` (every cycle `G.Walk v v` with
    `IsCycle` has length ≥ 5), the literal meaning of "girth at least five", forests included.
    Mathlib's `girth = egirth.toNat` is `0` for forests; `five_le_egirth_iff_girth :
    5 ≤ G.egirth ↔ G.IsAcyclic ∨ 5 ≤ G.girth`. `BKKPConjecture13Girth` uses `5 ≤ G.girth`
    (forests excluded, a weaker conjecture); it is refuted too.
- `G5Bkkp/Family.lean`: `GV k = Bool ⊕ (Fin k × Fin 11)` (hubs `inl false`, `inl true`; inner
  vertex `j + 2` of copy `i` is `inr (i, j)`); `Gk k`: `x ~ y` iff the block vertices
  `loc x ~ loc y` in `B` and `x, y` are not inner vertices of different copies. `iso : G79 ≃g
  Gk 7` (vertex `2 + 11 i + j` ↦ `inr (i, j)`) is checked by the kernel on all 79² pairs, so the
  family is exactly the construction of the witness.

## How the proof works

| File | Role |
|---|---|
| `Statement.lean`, `Duality.lean`, `Planar.lean` | copied: definitions, weak duality (both forms), integer drawing certificate |
| `Check.lean`, `CheckSound.lean` | core-Lean Boolean checkers and their soundness (planarity, cycle certificates from `../../planar/lean/`; new: `enumG`, `blockLeaf`, `pathOk`) |
| `Data.lean` | generated data (re-checked by the kernel and by `check_data.py`) |
| `Block.lean` | the per-state facts of B11 (kernel enumeration of its 2^13 subsets) |
| `Family.lean` | `G_k`, the forest bound, the lower bound, girth (all `k`) |
| `Drawing.lean` | a straight-line plane drawing of every `G_k` |
| `G7.lean` | the 79-vertex JSON witness: drawing check, isomorphism to `Gk 7`, transfer |
| `Conj13.lean`, `Main.lean`, `Axioms.lean` | statements, theorems, axiom audit |

- **Weights** (scaled by `k(26k − 9)`): hubs `(2k − 1)k`, block vertices `2…5`: `2k`, `6…12`:
  `2k − 1` (`k = 7`: 91, 14, 13; total 1211; exactly the JSON weights × 1211).
- **Block facts** (`Block.block_facts`): for an acyclic vertex set `S` of B11 with `c` inner
  vertices, `n7` of them among `6…12`: no hub: `c < 9 ∨ (c = 9 ∧ n7 ≥ 5)`; one hub:
  `c < 8 ∨ (c = 8 ∧ n7 ≥ 4)`; both hubs: `c < 8 ∨ (c = 8 ∧ n7 ≥ 5)`, and if the hubs are not
  joined in `B[S]`, `c < 7 ∨ (c = 7 ∧ n7 ≥ 5)`. The kernel runs `enumG` over all subsets in the
  order `0…12` (14,322 nodes), pruned when one of 21 listed cycles (each re-checked by `cycOk`)
  closes; leaves that need the "joined" case show one of 6 listed hub-to-hub paths (re-checked
  by `pathOk`). Soundness (`enumG_sound`) is by induction for every membership test.
  For `k ≥ 3` these give the weight bounds `18k − 5`, `16k − 4`, `16k − 5` and (split) `14k − 5`.
- **Gluing** (`Family.weight_le`): the restriction of an acyclic `F` to copy `i` is acyclic in
  `B` (an injective homomorphism `B[S_i] → G_k[F]`); if both hubs are in `F`, at most one copy
  joins them (`not_two_joined`: two copies would give two hub-to-hub paths in the forest `G_k[F]`
  with different interior vertices, contradicting `IsAcyclic.path_unique`). Summing, every
  acyclic set weighs at most `18k² − 5k` (all four cases are tight); duality gives
  `va_f ≥ (26k² − 9k)/(18k² − 5k)`.
- **Girth** (`Family.five_le_egirth`, all `k`): a cycle of length 3 or 4 is a triangle or a
  4-cycle `a b c d` (`a ≠ c`, `b ≠ d`); projecting by `loc` gives one in `B`, unless it is
  `p x q x'` through two copies of one inner vertex, which needs a common neighbour of the hubs
  in `B`. The three facts about `B` are `decide +kernel`.
- **Planarity**, twice: (i) `G7.planar`, the integer drawing `Q79` (networkx FPP layout, jittered)
  checked by the kernel; (ii) `Drawing.planar_Gk` for every `k`: the inner vertices of copy `i`
  are drawn in the box `[−10, 10] × [11i, 11i + 10]` with the hubs' neighbours on its left/right
  sides and the hubs at `(∓11, 0)`; fans live in the strips `|x| ∈ [10, 11]` and touch the boxes
  only at their endpoints (real-geometry proof; the drawing of one copy is an integer
  certificate).

## Negative controls (`dev/NegControls.lean`)

All compile, i.e. the checks return `false` on: the block with an added edge closing a 4-cycle
(`B_sq` statement fails); the witness with an added edge closing a 4-cycle (`0 3 19 14`: the
isomorphism check fails); a block vertex adjacent to both hubs; a raised weight (vertex 5 from 14
to 15: the weight identification fails); each of the five state bounds lowered by one (the
enumeration fails, so all five bounds are tight); the enumeration without path certificates, or
without the cycles of vertex 12; a fake cycle and a fake path certificate; the drawing with
vertices 0 and 2 swapped, and with vertex 40 moved onto vertex 41. Positive control: the same
enumeration with unchanged bounds passes.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```
cd girth5/lean
lake exe cache get        # Mathlib binaries
ulimit -s unlimited       # the kernel evaluates large certificate checks
lake build                # prints the axiom audit (G5Bkkp/Axioms.lean)
lake env lean --tstack=4000000 dev/NegControls.lean   # corrupted-data controls
python check_data.py G5Bkkp/Data.lean ../witnesses/B11.json ../witnesses/G7.json
```

## Caveats

- `IsPlanar` is the straight-line definition (as in `../../lean/`); Fáry's theorem, which makes it
  equivalent to topological planarity, is not formalised (only needed to argue the conjecture is
  not weakened; the refutation direction needs nothing).
- The measure form is BKKP's definition in its most permissive reading (`φ v ⊆ [0, k]`, forest
  for almost every `α`), so the refutation holds for every reading.
- Only lower bounds on `va_f` are proved (no upper bound / exact value of `va_f(G_7)`).
