#!/usr/bin/env bash
# Apply the whole re-pin to the trial worktree from a clean checkout.
set -euo pipefail
export NEW=${NEW:-/home/user/work/repin} OLD=${OLD:-/home/user/btclean}
cd "$NEW"
git checkout -q -- .
python3 /home/user/work/patch.py > /dev/null
python3 /home/user/work/tramp.py
python3 /home/user/work/repin.py . -w > /home/user/work/logs/repin.log
python3 /home/user/work/gofix2.py > /home/user/work/logs/gofix.log
python3 /home/user/work/hexcode.py
python3 /home/user/work/merge.py
python3 /home/user/work/rows.py
python3 /home/user/work/spendfix.py > /dev/null
go -C Verification/ISA run . -write /home/user/work/art-newn 2>&1 | tail -3
go -C Verification/ISA run . /home/user/work/art-newn > /dev/null
python3 /home/user/work/autofix.py . /home/user/work/logs/autofix-input.log -w
python3 /home/user/work/handfix.py
# The pinned source commit and toolchain. Re-signing the commits changes only these hashes, not the binaries.
sed -i 's/4024e5693afc1284a35e3e4107b7e490ab2a666c/45552f566e31c0a23cc67e4b0cd6bf9a9d1f9ad4/; s/containing 4024e569/containing 45552f56/; s/go1\.26\.11/go1.26.12/' Verification/ISA/prepare.sh Verification/ISA/p2pkh/run.sh
sed -i 's/4024e5693afc1284a35e3e4107b7e490ab2a666c/45552f566e31c0a23cc67e4b0cd6bf9a9d1f9ad4/' Verification/Btcd/generate_txscript.py
sed -i 's/go1\.26\.11/go1.26.12/g' Verification/Btcd/generate*.py
python3 /home/user/work/readme_pin.py
bash /home/user/work/goose.sh
git diff --shortstat
echo "without images: $(git diff --shortstat -- . ':!*Images*' ':!Verification/ISA/*.tsv')"
