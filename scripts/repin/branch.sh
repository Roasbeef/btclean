#!/usr/bin/env bash
# branch.sh <name> <branch>: merge an old-pin branch into the merged round it forked from, translate the
# result, and print a commit whose parents are the switch branch and the old-pin branch.
set -euo pipefail
W=/home/user/work; R=/home/user/btclean; name=$1; head=$(git -C $R rev-parse origin/$2)
export OLD=$W/old-$name NEW=$W/t-$name
if [ ! -d "$OLD" ]; then
for d in "$OLD" "$NEW"; do git -C $R worktree add -q --detach "$d" 971d0d01a; done
git -C "$OLD" merge -q --no-edit "$head" || { echo "CONFLICTS"; git -C "$OLD" diff --name-only --diff-filter=U; exit 3; }
fi
[ -d "$NEW" ] || git -C $R worktree add -q --detach "$NEW" 971d0d01a
git -C "$NEW" reset -q --hard 2>/dev/null; git -C "$NEW" checkout -q --detach "$(git -C "$OLD" rev-parse HEAD)"
mkdir -p "$NEW/.lake" && ln -sfn $R/.lake/packages "$NEW/.lake/packages"
cd $W
python3 covered.py > logs/$name-covered.log
python3 auipc.py > /dev/null
bash repin.sh > logs/$name-repin1.log 2>&1
python3 extra.py > logs/$name-extra.log
bash repin.sh > logs/$name-repin2.log 2>&1
python3 leftover.py > logs/$name-leftover.log
grep -E "covered bases" logs/repin.log || true
git -C "$NEW" add -A
git -C "$NEW" diff --cached --stat HEAD | tail -1
