# Regenerate the Goose snapshots at the new commit. Run from the tree being translated.
P=/home/user/btclean/.lake/packages/perennial
cd Verification/Btcd
for g in txscript blockchain secp; do GOFLAGS= GOENV=off python3 -B generate_$g.py $P /home/user/roasbeef/btcd --write | tail -1; done
for g in sha256 sha256_marshal hmac; do GOFLAGS= GOENV=off python3 -B generate_$g.py $P --write | tail -1; done
