#!/bin/bash
# checks.sh <module>... : audit, implicit fields, axioms of names given after --
cd /home/user/btclean; export PATH=/opt/lean/lean-4.34.1-linux/bin:$PATH
mods=(); names=(); t=0
for a in "$@"; do if [ "$a" = "--" ]; then t=1; elif [ $t = 0 ]; then mods+=("BtcLean.Impl.ISA.X86.Chain.$a"); else names+=("$a"); fi; done
echo "== audit"; timeout 110 lake env lean --run /tmp/audit.lean "${mods[@]}" 2>&1 | tail -4 | cut -c1-300
{ for m in "${mods[@]}"; do echo "import $m"; done; tail -n +2 /tmp/ck.lean; } > /tmp/ck_now.lean
echo "== fields"; timeout 58 lake env lean /tmp/ck_now.lean 2>&1 | grep -v "^$" | cut -c1-200 | sort -u | tail -5
{ echo "import Tests.AxiomCommand"; for m in "${mods[@]}"; do echo "import $m"; done; for n in "${names[@]}"; do echo "#assert_axioms BtcLean.Impl.ISA.X86.Chain.$n"; done; } > /tmp/ax_now.lean
echo "== axioms"; timeout 58 lake env lean /tmp/ax_now.lean 2>&1 | tail -5 | cut -c1-300
echo "== long"; python3 /tmp/long.py $(git ls-files -m -o --exclude-standard | grep "\.lean$" | grep -v AxiomAudit)
echo "== dup"; python3 /mnt/project-files/btclean-checks/duplicate-source-names.py 2>/dev/null > /tmp/dup.out; wc -l < /tmp/dup.out
