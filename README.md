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

A second file models SVF's other CFL alias analysis, the PEG grammar (`PEGGrammar.txt`) over the
graph of `buildBiPEGgraph`, whose builder handles a variant GEP with a bounded backward walk. It
shows where that walk loses aliases: beyond seven constraint edges, and at any depth for a pointer
that passes through memory by two different pointers. Both predictions were confirmed in SVF.

Seven further files (below) treat a GEP to field 0, chains of GEPs whose labels differ but sum to
the same field, byte offsets, a binary form of the flow rules, what PEG's `V` means, and the limits
of the field-0 repair.

## Results

The proofs about `PAGGrammar.txt` are in [`SvfGrammar.lean`](SvfGrammar.lean). They use no `sorry`; `floor_sound`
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

## The PEG grammar and its variant-GEP walk

[`SvfPeg.lean`](SvfPeg.lean) models `PEGGrammar.txt` (`DP`) and the graph that
`AliasCFLGraphBuilder::buildBiPEGgraph` builds for it (`PEdge`), loads and stores included. That
builder adds no edge for a variant GEP `q = p + ?`. Instead `connectVGep(src, dst, 8)` walks
backward from `p` over constraint in-edges of every kind, at depths 0 to 7, and adds `gep_k` edges
to `q` from every visited node with an address in-edge from an object `o`, one for each field `k`
of `o`. A store `*p = r` adds a copy edge from `r` into the node for `*p`, and a load `q = *p` one
from that node into `q`; the node for `*p` is the object whose address `p` takes, or else a dummy
node per store or load. The proofs use no `sorry`; `isolated` depends on no axioms,
`peg_walk8_unsound` on `propext`, `Classical.choice` and `Quot.sound`, the others only on `propext`.

| Theorem | Statement |
|---|---|
| `isolated` | On any graph, a node that no edge touches is related by any derivation only to itself. |
| `into_gep_only` | If every edge into a node `t` is one `gep_i` edge from `s`, and every `gepbar_i` edge starts at `t`, then `V` relates no other node to `t`. |
| `peg_walk8_unsound` | A pointer copied eight times from `&o` and then moved by a variable offset may alias `&o->f1`, but no PEG edge touches it, so PEG derives no alias. The bound of the walk makes PEG unsound. |
| `peg_walk7_alias` | With seven copies the walk reaches `&o`, and PEG derives the alias. |
| `peg_load_unsound` | `&o` stored through one copy of a cell's address and loaded back through another, then moved by a variable offset, may alias `&o->f1`, but PEG derives no alias, two constraint edges from the load. The walk follows the load to its own pointer and on to the cell's address, never to the store's pointer; it adds only `gep_0` edges from the one-field cell. |
| `peg_load_alias` | When the store and the load go through the same pointer, the walk follows the store's in-edge to `&o`, and PEG derives the alias. |
| `DP.toDV` | The rooted rules for PEG (below) only add derivations to `PEGGrammar.txt`. |
| `pegv_sound` | With a `vgep` edge for each variant GEP instead of the walk (`PEdgeV`), `PEGGrammar.txt` with the rooted rules (`DV`) derives every alias of the reference, loads and stores included, given that its own rules derive the aliases of value flows without a variant GEP. |
| `walk8_rooted`, `memEx_rooted` | The two aliases the walk misses (`peg_walk8_unsound`, `peg_load_unsound`) are derived. |
| `memEx_matched`, `memEx_sound` | The premise of `pegv_sound` holds in the memory example, so `pegv_sound` applies to it. |

So the walk is unsound for two reasons. The bound is one; a larger bound moves it. The other is
that a pointer which passes through memory is found only if the store goes through a pointer the
walk visits, which no bound changes: which stores feed a load is an alias question, the one the
analysis is answering.

The repair is to leave that question to the grammar. The builder adds a variant GEP as a `vgep`
edge, as it does for `PAGGrammar.txt`, and `PEGGrammar.txt` gets the rooted rules over its own `F`,
which already passes through memory (`copy M copy`, with `M -> addr V addrbar`). The PEG grammar
has no `copy -> vgep`, so `Fo` and `Fobar` pass variant GEPs themselves:

```
Fo    -> addr | Fo F | Fo gep_i | Fo vgep;
Fobar -> addrbar | Fbar Fobar | gepbar_i Fobar | vgepbar Fobar;
Ft    -> Fo vgep | Ft F | Ft gep_i;
Ftbar -> vgepbar Fobar | Fbar Ftbar | gepbar_i Ftbar;
V     -> ... | Ftbar Fo | Fobar Ft;
```

`DP.toDV` depends on no axioms; `walk8_rooted`, `memEx_rooted` and `memEx_matched` on `propext`;
`pegv_sound` and `memEx_sound` on `propext`, `Classical.choice` and `Quot.sound`.

### The PEG walk in SVF

These predictions were registered before a run on SVF master `898fda36` (GCC 11.4 Release build,
Clang 21.1.0, `-O0` without `optnone`, `mem2reg`), on twelve small programs with one `MAYALIAS`
check each: `&o` passed through k nested calls before the variable offset (k = 1 to 10), stored
and loaded through two pointers (`put(&cell, &o)` and `get(&cell)`), or through one (a global).
The distance `d` was read from SVF's own constraint graph before any analysis ran.
- PEG passes exactly when `d` is at most 7: each call level is one copy edge, so k = 1 to 7 pass
  and 8 to 10 fail.
- PEG fails the two-pointer program and passes the one-pointer program. In the first, its only
  edge into the offset pointer is `gep_0` from `&cell`.
- Andersen passes all twelve; CFL with `PAGGrammar.txt` fails all twelve in all three solvers
  (`vgep_floor_unsound`); with the rules proposed below it passes all twelve.
- Not predicted: compiled as SVF's Test-Suite compiles (`generate_bc.sh` keeps `optnone`, so
  `mem2reg` changes nothing), each call level costs three constraint edges (a copy, a store and a
  load), and PEG passes only up to two call levels.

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

## Field 0, chain sums, byte offsets and grammar shape

Seven further files build on the two above. They use no `sorry`; their main theorems depend on no
axioms or on `propext`, `Classical.choice` and `Quot.sound` only. "The floor rules" are the
proposed rules below. Each file's header lists what it does not cover.

| File | Theorems | Statement |
|---|---|---|
| [`SvfField0.lean`](SvfField0.lean) | `field0_gap`, `peg_field0_gap` | A pointer to a struct and a pointer to its first field hold the same address, but no grammar modelled relates them: neither `PAGGrammar.txt`, with or without the floor rules, nor `PEGGrammar.txt`, with the walk or the rooted rules (SVF-tools/SVF#1987). |
| | `zero_mono`, `field0_fixed`, `peg_field0_fixed` | The repair `copy -> gep_0; copybar -> gepbar_0` only adds derivations, and derives that alias in both grammars. |
| | `field0_floor_sound`, `field0_sound_loads` | With the repair and the floor rules, every alias of the reference is derived in a program without loads, except where two GEP chains with the same sum and different labels reach one field (`chain_gap`); with loads, relative to the premise `hm`. |
| [`SvfChainSum.lean`](SvfChainSum.lean) | `unary_floor_sound`, `unary_sound_loads` | Read `gep q p k` as `k` unit GEPs along a spine of nodes shared by every GEP from `p`, with `q` a copy of spine node `k`, so a GEP to field 0 is a copy. With the floor rules, master's grammar then derives every alias of the reference in a program without loads, chain sums and the first field included; with loads, relative to `hm`. |
| | `runsum_copy_gap` | Summing runs of consecutive GEP edges instead leaves underived a field reached through a copy between two GEPs. |
| [`SvfFlowSplit.lean`](SvfFlowSplit.lean) | `split_iff`, `peg_split_iff` | Rewriting `V -> Fbar V F` as `V -> Fbar V \| V F`, and likewise the `Memflow`, `Memflowbar` and `Memcpy` rules, derives exactly the same edges of every symbol in both grammars. The binary rules leave SVF's normalizer no temporary symbol to add. |
| [`SvfRooted.lean`](SvfRooted.lean) | `floor_covers`, `rooted_covers`, `rooted_le_floor` | With byte GEPs (`q = p + C` bytes) and a field layout per object, two abstractions cover the reference: the floor (every byte GEP is variant) and a rooted rule (a byte GEP from a pointer to a known field becomes a constant GEP to the field it reaches). The rooted rule refines the floor. |
| | `floor_cfl_sound`, `rooted_cfl_sound` | In a program without loads, with the spine and the floor rules, CFL derives every alias of the byte-offset reference under either abstraction. |
| | `rooted_without_spine_loses` | Without the spine, the rooted rule loses an alias that the floor finds (a nested member against the same byte offset), so in CFL the rooted rule needs the spine first. |
| [`SvfPegValue.lean`](SvfPegValue.lean) | `nullEx_peg`, `nullEx_pag` | PEG relates two loads of one location even when nothing was stored there; the PAG grammar does not. This is one way in which PEG's `V` differs from the reference; `peg_relates_apart` below is another. |
| [`SvfField0Copy.lean`](SvfField0Copy.lean) | `vEx_zc_master_loses`, `vEx_zc_floor` | A builder that emits a copy edge for a GEP to field 0, as the spine does, loses an alias with master's grammar, which reads `gep_0 F vgep` as `gep_1`. The floor rules restore it, so such a builder must land after them. |
| [`SvfField0Limits.lean`](SvfField0Limits.lean) | `hm_not_general` | The premise `hm` of `field0_sound_loads` fails on `chainEx`, so that theorem stays conditional. |
| | `slots_same_graph`, `slots_apart`, `slots_meet`, `forced` | Two programs that differ only in a byte step get the same constraint graph when the step is dropped. In one the pointers alias, in the other they do not. An analysis that reads only that graph and finds the alias also reports it in the other program, so reading `gep_0` as a copy costs NOALIAS answers that hold. Keeping the offset (`slots_rooted_apart`) separates the two. |
| | `walk_zero_lost`, `peg_relates_apart` | With the walk of `connectVGep`, which adds `gep_0` edges of its own, the repair relates two pointers to different objects. Master's PEG grammar can also relate such pointers without the repair. |

## What the model does not cover

- Loads, unconditionally. With loads, soundness is relative to the premise `hm`: the grammar as
  in SVF must derive the aliases of value flows without a variant GEP, which is not proved and
  which `chain_gap` shows can fail. The proof uses `F store V load` and its reverse, not
  `Memflow`.
- For the PEG grammar: SVF's skip of stores of the null pointer; pointers with several address
  in-edges, where SVF's store and load each take one and the model takes all; any statement that
  the PEG grammar derives every alias within the walk's reach. For the walk, the results are
  counterexamples and their positive controls; for the rooted rules, `pegv_sound` is relative to
  the premise that PEG's own rules derive the aliases of value flows without a variant GEP.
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

[`examples/`](examples/) has the counterexamples of both files as inputs for SVF:
- `floor.c`: a variable offset into a struct, which SVF makes a variant GEP already.
- `chain1.ll`: two nested field GEPs against one, written by hand because Clang emits nested
  constant GEPs.
- `peg-chain7.c`, `peg-chain8.c`: `&o` passed through seven or eight nested calls before the
  variable offset (`peg_walk7_alias`, `peg_walk8_unsound`).
- `peg-mem-split.c`, `peg-mem-same.c`: `&o` stored and loaded back through two pointers, or
  through one (`peg_load_unsound`, `peg_load_alias`).

`examples/run.sh <SVF checkout built in build-gcc/> <LLVM 21.1.0 bin>` runs Andersen and the four
CFL modes on all six files. [`examples/result-master.txt`](examples/result-master.txt) is the
result on SVF master `898fda36` (GCC 11.4 Release build with assertions; Clang 21.1.0):
- Andersen passes all six.
- CFL plain, POCR and hybrid fail all six.
- PEG passes `floor.c`, `peg-chain7.c` and `peg-mem-same.c`, and fails `chain1.ll`,
  `peg-chain8.c` and `peg-mem-split.c`.

The `floor.c` and `chain1.ll` results are the same as those of the earlier version of the script,
which defined `MAYALIAS` instead of declaring it, on `f9f032a4` and `898fda36`.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
