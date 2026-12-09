#!/bin/bash
# Run SVF's Andersen and CFL analyses on the two examples of SvfCflGrammar.lean.
#   bash run.sh <SVF checkout built in build-gcc/> <LLVM 21.1.0 bin directory>
# floor.c is compiled at -O0 without optnone and promoted with mem2reg; chain1.ll is hand-written,
# because Clang 21 emits &g.in.b as nested constant GEPs, not as one GEP with three indices.
set -u
SVF=$1; LLVM=$2; G=$SVF/svf/include/CFL/grammar
here=$(cd "$(dirname "$0")" && pwd); work=$(mktemp -d)
cp "$here"/chain1.ll "$here"/floor.c "$work"/ && cd "$work"
printf '%s\n' 'void MAYALIAS(void *p, void *q) {}' > aliascheck.h
"$LLVM"/clang -S -emit-llvm -O0 -Xclang -disable-O0-optnone -g0 floor.c -o floor.ll
"$LLVM"/opt -S -passes=mem2reg floor.ll -o floor.m2r.ll
for f in chain1.ll floor.m2r.ll; do
  for cmd in "wpa -ander" "cfl -grammar=$G/PAGGrammar.txt" "cfl -grammar=$G/PAGGrammar.txt -pocr-alias" \
             "cfl -grammar=$G/PAGGrammar.txt -pocr-hybrid" "cfl -grammar=$G/PEGGrammar.txt -peg-transfer"; do
    set -- $cmd
    tool=$1; shift
    if (timeout 60 "$SVF"/build-gcc/bin/$tool "$@" -stat=false "$f" >out.txt 2>&1) 2>/dev/null; then r=pass; else r=FAIL; fi
    printf '%-14s %-40s %s\n' "$f" "$tool ${*##*/}" "$r"
  done
done
rm -rf "$work"
