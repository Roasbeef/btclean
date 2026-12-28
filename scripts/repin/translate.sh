#!/usr/bin/env bash
# translate.sh <old-pin commit> <label>: move a whole btclean tree at the old pin to the new pin.
# The result is left in /home/user/work/t-<label>, uncommitted.
set -euo pipefail
W=/home/user/work
export OLD=$W/old-$2 NEW=$W/t-$2
for d in "$OLD" "$NEW"; do git -C /home/user/btclean worktree add -q --detach "$d" "$1"; done
mkdir -p "$NEW/.lake" && ln -sfn /home/user/btclean/.lake/packages "$NEW/.lake/packages"
cd $W
python3 covered.py > logs/$2-covered.log
python3 auipc.py > /dev/null
bash repin.sh > logs/$2-repin1.log 2>&1
python3 extra.py > logs/$2-extra.log
bash repin.sh > logs/$2-repin2.log 2>&1
python3 leftover.py > logs/$2-leftover.log 2>&1 || true
grep -E "Error|covered bases" logs/$2-repin2.log logs/repin.log || true
git -C "$NEW" diff --shortstat
