# Moving btclean to a new btcd build

These scripts moved the pin from btcd 4024e569 (Go 1.26.11) to 45552f56 (Go 1.26.12).
They are working tools, not part of the build. Their paths point at the session that
wrote them: the work directory is `/home/user/work` and the old tree is
`/home/user/btclean`. Change those before you run them elsewhere.

## Inputs

1. Build both binaries of each pin: `build.sh <rev> <toolchain> <label>` (labels `pin` and `new26n`).
2. Compare them with `cmpbin.go.txt` (save it as `main.go` in its own module, with
   `golang.org/x/arch`), once per architecture:
   `cmpbin bin/pin/btcd-$a bin/new26n/btcd-$a anonn-$a.tsv refsn-$a.tsv > cmp-new26n-$a.tsv`
3. `covered.py` and `auipc.py` (read the old tree).

## Translation

`repin.sh` resets the tree in `$NEW` to its index, then runs every step on it. Run it,
then `extra.py`, then `repin.sh` again. `translate.sh <old-pin commit> <label>` does all
of this on fresh worktrees. `branch.sh` does it for a branch that is still at the old pin
(its base commit is hardcoded).

- `repin.py` translates the address literals of hand-written modules.
- `patch.py`, `tramp.py`, `merge.py`, `rows.py` update the extractor, its trampoline names and data rows.
- `gofix2.py`, `hexcode.py`, `spendfix.py` handle the literals `repin.py` does not.
- `autofix.py` follows address sums that changed shape, from the errors in `autofix-input.log`.
- `handfix.py` holds the remaining edits, each with its reason.
- `leftover.py` lists old addresses that are still present. Some are coincidences.

`changed-code-modules.txt` lists the modules that use images of functions whose code really
changed. The list is not complete: `RV64/Chain/BtcdConnectLogs.lean` is missing from it.
