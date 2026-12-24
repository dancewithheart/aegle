#!/bin/bash
# The server must survive errors, exhausted memory and stopped checks.
cd "$(dirname "$0")"; export AGDA_DIR=${AGDA_DIR:-~/.agda}; D=$PWD; R=$D/run-test; mkdir -p $R; rm -f $R/pipe; mkfifo $R/pipe
( cd tree; exec $D/agda-server $R/pipe src/Warm.agda --safe --without-K +RTS -M${MEM:-3G} -A64M -N1 -RTS ) > $R/log 2>&1 &
S=$!; echo $S > $R/server.pid; trap 'kill $S' EXIT
until grep -q '^ready' $R/log; do kill -0 $S || { tail $R/log; exit 1; }; sleep 0.2; done
H='{-# OPTIONS --safe --without-K #-}'
# Unary arithmetic by symbolic evaluation: uses memory without end.
printf '%s\nmodule Big where\nopen import Agda.Builtin.Nat\nopen import Agda.Builtin.Equality\nopen import Agda.Builtin.List\nup : Nat → List Nat\nup zero = []\nup (suc n) = n ∷ up n\nlen : List Nat → Nat\nlen [] = 0\nlen (x ∷ xs) = suc (len xs)\np : len (up 100000000) ≡ 100000000\np = refl\n' "$H" > tree/src/Big.agda
rm -f tree/_build/2.10.0/agda/src/{Use,Arithmetic/WidthFlat,Arithmetic/A10Towers}.agdai tree2/_build/2.10.0/agda/src/{Use,Arithmetic/WidthFlat}.agdai
echo "two worktrees at once:"; ./agda-ask $R tree/src/{Use,Wrong,Arithmetic/WidthFlat}.agda 2>&1 | grep agda-ask & 
./agda-ask $R tree2/src/{Use,Hole,Arithmetic/WidthFlat}.agda 2>&1 | grep agda-ask; wait %2 2>/dev/null
echo "time limit:"; LIMIT=2 ./agda-ask $R tree/src/Big.agda 2>&1 | tail -n1
echo "memory:"; LIMIT=40 ./agda-ask $R tree/src/Big.agda 2>&1 | tail -n2
echo "still serving:"; ./agda-ask $R tree/src/Arithmetic/A10Towers.agda 2>&1 | tail -n1
sleep 0.3; echo "children left: $(pgrep -P $S | wc -l)"; grep Private_Dirty /proc/$S/smaps_rollup; ls $R
