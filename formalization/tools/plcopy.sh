#!/bin/bash
# copy with --need, switch to PLProfile, compile each; print errors
cd /home/claude/takagi-real-bases/formalization
export PATH=$HOME/.elan/bin:$PATH
for f in "$@"; do
  python3 /home/claude/tools/profcopy.py --need $f > /dev/null
  sed -i 's/^variable \[Profile\]$/variable [PLProfile]/' Takagi/Prof/$f.lean
done
