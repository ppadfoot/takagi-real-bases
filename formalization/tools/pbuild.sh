#!/bin/bash
# build Prof modules in order; auto-add NoCancel; stop at first other failure
cd /home/claude/takagi-real-bases/formalization
export PATH=$HOME/.elan/bin:$PATH
for f in "$@"; do
  for attempt in 1 2 3 4 5 6 7 8 9 10; do
    out=$(timeout 3000 lake build Takagi.Prof.$f 2>&1)
    if echo "$out" | grep -q "error:"; then
      if echo "$out" | grep -q "failed to synthesize"; then
        fixed=$(echo "$out" | python3 /home/claude/tools/ncfix.py)
        if [ -n "$fixed" ]; then echo "  nc $fixed"; continue; fi
      fi
      echo "FAIL $f"
      echo "$out" | grep -E "error" | grep -v "^error: Lean exited\|build failed\|rcases tactic failed: x✝" | head -40
      exit 1
    else
      echo "ok $f"; break
    fi
  done
done
