import BtcLean.Impl.ISA.RV64.SegwitCalls
import BtcLean.Impl.ISA.RV64.SegwitPrologue

/-!
  # The write calls of the btcd BIP143 serializer on RV64

  Each call loads the writer from the frame and the entry of Write from the
  method table. The blocks differ in the source and the length.

  Checked claims:
  * Every block enters Write with the digest, the stated slice and its own
    return link.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {z : Word} {msg : List UInt8} {r : Nat → Word}

/-- Finish a block that enters Write. The arguments are the seat, the stack
and thread registers, and a proof for a load of the source. -/
local macro "enter_write " h:ident stack:ident thread:ident byte:term : tactic =>
  `(tactic|
    (repeat refine ⟨by first | exact Seat.get $h (by decide) | exact (Seat.method $h).1 |
      exact $byte, ?_⟩
     exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, $stack, $thread, rfl⟩, rfl, rfl, rfl, rfl⟩))

/-- The scratch object with four bytes, for the version. -/
theorem sendVersion (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 138, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 156) sp g m u ∧ Sends d (r 10) 4 8 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The first cached hash. -/
theorem sendPrevouts (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (hashesAt : readLE m (sp + 144) 8 = z) (byte : DataAccess p.readable z 1) :
    CheckedArrives p ⟨here + 184, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 208) sp g m u ∧ Sends d z 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, hashesAt, h.method.2]
  enter_write h stack thread byte

/-- The zero hash in place of the first cached hash. -/
theorem sendNoPrevouts (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 212, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 232) sp g m u ∧ Sends d (r 10) 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The second cached hash. -/
theorem sendSequences (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (hashesAt : readLE m (sp + 144) 8 = z) (byte : DataAccess p.readable z 1) :
    CheckedArrives p ⟨here + 264, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 292) sp g m u ∧ Sends d (z + 32) 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, hashesAt, h.method.2]
  enter_write h stack thread byte

/-- The zero hash in place of the second cached hash. -/
theorem sendNoSequences (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (zeroAt : readLE m (sp + 176) 8 = z) :
    CheckedArrives p ⟨here + 296, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 316) sp g m u ∧ Sends d z 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, zeroAt, h.method.2]
  enter_write h stack thread trivial

/-- The transaction id in the record of the signed input. -/
theorem sendTxid (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (byte : DataAccess p.readable (r 11) 1) :
    CheckedArrives p ⟨here + 344, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 366) sp g m u ∧ Sends d (r 11) 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread byte

/-- The output index in its own object. -/
theorem sendVout (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 414, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 432) sp g m u ∧ Sends d (r 10) 4 4 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The amount in the scratch object. -/
theorem sendAmount (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 864, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 880) sp g m u ∧ Sends d (r 11) 8 8 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The sequence of the signed input in the scratch object. -/
theorem sendSequence (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 916, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 932) sp g m u ∧ Sends d (r 11) 4 8 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The hash of one output in its own object. -/
theorem sendSingle (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (zeroAt : readLE m (sp + 192) 8 = z) :
    CheckedArrives p ⟨here + 1082, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 1102) sp g m u ∧ Sends d z 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, zeroAt, h.method.2]
  enter_write h stack thread trivial

/-- The zero hash in place of the hash of the outputs. -/
theorem sendNoOutputs (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (zeroAt : readLE m (sp + 176) 8 = z) :
    CheckedArrives p ⟨here + 1106, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 1126) sp g m u ∧ Sends d z 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, zeroAt, h.method.2]
  enter_write h stack thread trivial

/-- The third cached hash. -/
theorem sendOutputs (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d)
    (hashesAt : readLE m (sp + 144) 8 = z) (byte : DataAccess p.readable z 1) :
    CheckedArrives p ⟨here + 1130, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 1158) sp g m u ∧ Sends d (z + 64) 32 32 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, hashesAt, h.method.2]
  enter_write h stack thread byte

/-- The lock time in the scratch object. -/
theorem sendLockTime (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 1216, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 1232) sp g m u ∧ Sends d (r 11) 4 8 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The hash type in the scratch object. -/
theorem sendHashType (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 1268, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 1284) sp g m u ∧ Sends d (r 11) 4 8 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The length of the expanded P2WPKH script. -/
theorem sendPrefix (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 498, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 516) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The opcode OP_DUP. -/
theorem sendDup (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 536, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 554) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The opcode OP_HASH160. -/
theorem sendHash160 (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 574, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 592) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The push of 20 bytes. -/
theorem sendPush (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 610, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 628) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The opcode OP_EQUALVERIFY. -/
theorem sendEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 710, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 728) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

/-- The opcode OP_CHECKSIG. -/
theorem sendCheckSig (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g)
    (tabAt : readLE m (sp + 208) 8 = tab) (sinkAt : readLE m (sp + 216) 8 = d) :
    CheckedArrives p ⟨here + 748, r, m⟩ (fun u =>
      Enters btcdRV64ShaWriteBase (here + 766) sp g m u ∧ Sends d (r 10) 1 1 u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [stack, tabAt, sinkAt, h.method.2]
  enter_write h stack thread trivial

end BtcLean.Impl.ISA.RV64.Segwit
