# address(hex, no 0x) size(dec)
llvm-objdump -d --no-show-raw-insn --start-address=0x$1 --stop-address=$((0x$1+$2)) /tmp/x86/bitcoind | sed 1,6d | sed 's/<.*//' | sed 's/^ *//' | tr '\t' ' ' | tr -s ' '
