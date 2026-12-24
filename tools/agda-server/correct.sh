#!/bin/bash
# One loaded Agda serving two worktrees: each answer must equal that of a separate Agda.
cd "$(dirname "$0")"; export AGDA_DIR=${AGDA_DIR:-~/.agda}
BIN=$PWD/${1:-agda-fork}; A=$PWD/tree; B=$PWD/tree2
STOCK="$HOME/.local/opt/agda/current/bin/agda --safe --without-K"
rm -rf $B; cp -a $A $B
H='{-# OPTIONS --safe --without-K #-}'; EQ='open import Agda.Builtin.Equality
open import Agda.Builtin.Bool'
for T in $A $B; do v=true; [ $T = $B ] && v=false
printf '%s\nmodule Dep where\n%s\nx : Bool\nx = %s\n' "$H" "$EQ" $v > $T/src/Dep.agda
printf '%s\nmodule Use where\n%s\nopen import Dep\np : x ≡ true\np = refl\n' "$H" "$EQ" > $T/src/Use.agda
printf '%s\nmodule Wrong where\n%s\np : true ≡ false\np = refl\n' "$H" "$EQ" > $T/src/Wrong.agda
printf '%s\nmodule Hole where\n%s\np : true ≡ true\np = ?\n' "$H" "$EQ" > $T/src/Hole.agda
printf '%s\nmodule Post where\n%s\npostulate p : true ≡ false\n' "$H" "$EQ" > $T/src/Post.agda
( cd $T; $STOCK src/Dep.agda >/dev/null </dev/null )
rm -f $T/_build/2.10.0/agda/src/Arithmetic/WidthFlat.agdai; done
printf '%s\nmodule Warm where\nimport Dep\n' "$H" > $A/src/Warm.agda
grep -hoE '^ *(open )?import [^ ]+' $A/src/Arithmetic/WidthFlat.agda | sed -E 's/^ *(open )?/  /; s/^  //' >> $A/src/Warm.agda
F="Use Wrong Hole Post Arithmetic/WidthFlat"
( cd $A; for T in $A $B; do for m in $F; do echo $T/src/$m.agda; done; done |
  $BIN src/Warm.agda --safe --without-K +RTS -M6G -A64M -N1 -RTS ) | grep '^/\|^loaded'
for T in $A $B; do tail -n1 $T/src/Arithmetic/WidthFlat.agda.out
  md5sum < $T/_build/2.10.0/agda/src/Arithmetic/WidthFlat.agdai; rm $T/_build/2.10.0/agda/src/Arithmetic/WidthFlat.agdai; done
echo "separate Agda:"
for T in $A $B; do cd $T; for m in $F; do rm -f _build/2.10.0/agda/src/$m.agdai
  $STOCK src/$m.agda >/dev/null </dev/null; echo "$T/src/$m.agda $?"; done
  md5sum < _build/2.10.0/agda/src/Arithmetic/WidthFlat.agdai; done
