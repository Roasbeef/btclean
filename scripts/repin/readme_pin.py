# The pin table and links in Verification/ISA/README.md.
p='Verification/ISA/README.md'; s=open(p).read()
for o,n in [("`5f08d32a3528a30e10b483182bd11d31a923b8e355bdc146d1373aedfd0c575e` | `0x2f3a20`","`1c4c29ffc5f73743f84de63d5789e5e887841281b79313b144bd9cd0849a92c7` | `0x2f9398`"),
    ("`f38feea639256b2bed6c406afcf9d8593f1248345422daac2d7e7a78cd20bb69` | `0x7c1640`","`4de8b93a7eb92aa83896322cd5ce81a9f7d2d91e32734f4266d5f0e8cbebecd7` | `0x7c8b80`"),
    ("[btcd 4024e569](https://github.com/Roasbeef/btcd/tree/4024e5693afc1284a35e3e4107b7e490ab2a666c)","[btcd 45552f56](https://github.com/Roasbeef/btcd/tree/45552f566e31c0a23cc67e4b0cd6bf9a9d1f9ad4)"),
    ("directly from Git. Both Linux builds use Go 1.26.11,","directly from Git. Both Linux builds use Go 1.26.12,")]:
    assert s.count(o)==1,o; s=s.replace(o,n)
open(p,'w').write(s)
