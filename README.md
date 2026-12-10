# SVF grammar model

This repository holds a Lean 4 model of the grammar that SVF's CFL alias analysis solves
(`svf/include/CFL/grammar/PAGGrammar.txt`, unchanged on SVF master `898fda36`). It states what
that grammar can derive, against a reference semantics: field-sensitive, inclusion-based
points-to over flattened field indices, which is what SVF's Andersen analysis computes.

The model was written for SVF's handling of GEPs whose field is not known, such as byte-offset
GEPs (`getelementptr i8, ptr %p, i64 8`; SVF-tools/SVF#1657, #1978, #1980). It shows that the
current grammar cannot express a sound "floor" for them. It then proposes grammar rules that can,
and proves them sound for programs without loads, and with loads relative to the grammar's own
matched-label reasoning.

## Results

All proofs are in [`SvfGrammar.lean`](SvfGrammar.lean). They use no `sorry`; `floor_sound`
and `D_mono` depend on no axioms, the others only on `propext`. `D E .none` is the grammar as in
SVF, `D E .rooted` adds the proposed rules below, and `D E .anchored` adds the same rules in
their anchored form.

| Theorem | Statement |
|---|---|
| `V_same_path` | In a graph without loads, stores and field-0 GEPs, `V` relates only nodes with the same path of field labels: labels are matched pair by pair, never added. |
| `vgep_floor_unsound` | The grammar reads a variant GEP as a copy (`copy -> vgep`). A pointer moved by a variant GEP into field 1 therefore does not alias a pointer to field 1, although the reference says it may. Making byte-offset GEPs variant is not a sound floor for CFL with this grammar. |
| `chain_gap` | A field reached by two GEPs (`gep_1` then `gep_1`) does not alias the same field reached by one (`gep_2`), although both are the same flattened field. |
| `D_mono` | The proposed rules below only add derivations. |
| `floor_sound` | With the proposed rules, in a program without loads, every alias of the reference is derived, unless both pointers reach the same field without a variant GEP. That remaining case is the grammar's own, with the gap of `chain_gap`. |
| `floor_fixed` | With the proposed rules, the example of `vgep_floor_unsound` is derived. |
| `anchored_iff` | The anchored form of the rules (below) derives exactly the same `V` as the rules, on any graph whose edges carry terminal labels, loads and stores included. So `floor_sound_anchored` and `D_mono_anchored` hold as well. |
| `floor_sound_loads` | With loads and stores, the extended grammar derives every alias of the reference, given that the grammar as in SVF derives the aliases of value flows without a variant GEP (premise `hm`). The proposed rules leave no obligation of their own. `loadEx_hm` and `loadEx_alias` show the premise satisfiable in a program with a load and a variant GEP. |

## The proposed rules

`Fo` is a flow from an object to a pointer, with field labels erased. `Ft` is such a flow that
passes a variant GEP. The new `V` alternatives make every pointer reached through a variant GEP
from an object alias every pointer derived from that object:

```
Fo    -> addr | Fo F | Fo gep_i;
Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar;
Ft    -> Fo vgep | Ft F | Ft gep_i;
Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar;
V     -> ... | Ftbar Fo | Fobar Ft;
```

Rooting the erased flow at objects bounds `Fo` by objects times pointers, the size of a
field-insensitive points-to relation. SVF's grammar reader accepts the rules as written: they can
be added to `PAGGrammar.txt` without code changes, and SVF instantiates `gep_i` for every field
index its graph builder registers. Because SVF derives `Fo` from every object, whether or not a
variant GEP is reached from it, the rules cost CFL time even where no variant GEP occurs.

The anchored form writes the same two alias paths with nonterminals whose every derivation
contains a variant GEP edge, so a bottom-up solver derives them only around variant GEPs. In SVF
(master `898fda36`) it is accepted as written and derives the same verdicts and the same number of
alias edges as the rules above, on every file of SVF's Test-Suite, as `anchored_iff` predicts. It
is not cheaper, though: on the C++ container tests with variant GEPs it takes 1.11 to 1.28 times
the CFL time of the rules above, and up to 1.86 times when byte-offset GEPs are also variant.

```
Ab1 -> vgepbar | Ab1 Fbar | Ab1 gepbar_i;      Af1 -> vgep | F Af1 | gep_i Af1;
Ab2 -> Ab1 addrbar;                            Af2 -> addr Af1;
Ab3 -> Ab2 addr | Ab3 F | Ab3 gep_i;           Af3 -> addrbar Af2 | Fbar Af3 | gepbar_i Af3;
Ab  -> Ab3 | Fbar Ab | gepbar_i Ab;            Af  -> Af3 | Af F | Af gep_i;
V   -> ... | Ab | Af;
```

## What the model does not cover

- Loads, unconditionally. With loads, soundness is relative to the premise `hm`: the grammar as
  in SVF must derive the aliases of value flows without a variant GEP, which is not proved and
  which `chain_gap` shows can fail. The proof uses `F store V load` and its reverse, not
  `Memflow`.
- The PEG grammar (`PEGGrammar.txt`) and its graph builder.
- Whether the POCR solvers agree with the plain solver.
- Precision and cost.
- SVF's normalizer (`CFGNormalizer`). It is assumed to keep the grammar's language.
- Attribute instantiation. An attributed production `X_i` is read here for every label, while
  SVF instantiates it only for the labels its graph builder registers. A non-derivation in the
  model is therefore one in SVF too, but a derivation in the model need not be.
- Field-insensitive statements. That a defined access through such a pointer stays inside the
  same object is assumed, not proved.

## Building

Lean `v4.33.1` (see `lean-toolchain`), no dependencies:

```
lake build
```

## Examples for SVF

[`examples/`](examples/) has the two counterexamples as inputs for SVF:
- `floor.c`: a variable offset into a struct, which SVF makes a variant GEP already.
- `chain1.ll`: two nested field GEPs against one, written by hand because Clang emits nested
  constant GEPs.

`examples/run.sh <SVF checkout built in build-gcc/> <LLVM 21.1.0 bin>` runs Andersen and the four
CFL modes on both files. [`examples/result-master.txt`](examples/result-master.txt) is the
result on SVF master (`f9f032a4` and `898fda36` give the same ten results):
- Andersen passes both.
- CFL plain, POCR and hybrid fail both.
- PEG fails `chain1.ll` and passes `floor.c`.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
