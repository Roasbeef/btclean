import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The write calls of the btcd BIP143 serializer on x86-64

  Each call loads the writer from the frame and the entry of Write from the
  method table. The blocks differ in the source and the length.

  Checked claims:
  * Every block enters Write with the digest, the stated slice and its own
    return address.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {z : Word} {msg : List UInt8} {s : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- Finish a block that enters Write. The arguments are the seat, the bound of
the addresses, the stack depth and a proof for a load of the source. -/
local macro "enter_write " h:ident user:ident deep:ident at_:ident byte:term : tactic =>
  `(tactic|
    (repeat refine ⟨by first | exact Seat.get $user $h (by decide) |
      exact (Seat.method $user $h).1 | exact below $user (Seat.frame $h) $deep |
      exact $byte, ?_⟩
     exact ⟨by dsimp only; decide, _, .refl, ⟨⟨rfl, rfl, ($at_).thread, ($at_).low, ($at_).high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, rfl, rfl, rfl, rfl⟩))

/-- The scratch object with four bytes, for the version. -/
theorem sendVersion (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 141) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 179) sp g s.mem u ∧ Sends d (s.regs 0) 4 8 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The first cached hash. -/
theorem sendPrevouts (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 209) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (hashesAt : readLE s.mem (sp + 120) 8 = z) (byte : UserSpan p.readable z 1) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 246) sp g s.mem u ∧ Sends d z 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, tabAt, sinkAt, (h.method user).2, hashesAt]
  enter_write h user deep at_ byte

/-- The zero hash in place of the first cached hash. -/
theorem sendNoPrevouts (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 258) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 291) sp g s.mem u ∧ Sends d (s.regs 0) 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The second cached hash. -/
theorem sendSequences (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 312) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (hashesAt : readLE s.mem (sp + 120) 8 = z) (byte : UserSpan p.readable z 1) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 354) sp g s.mem u ∧ Sends d (z + 32) 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, tabAt, sinkAt, (h.method user).2, hashesAt]
  enter_write h user deep at_ byte

/-- The zero hash in place of the second cached hash. -/
theorem sendNoSequences (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 356) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (zeroAt : readLE s.mem (sp + 152) 8 = z) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 394) sp g s.mem u ∧ Sends d z 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2, zeroAt]
  enter_write h user deep at_ trivial

/-- The transaction id in the record of the signed input. -/
theorem sendTxid (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 438) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (byte : UserSpan p.readable (s.regs 3) 1) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 470) sp g s.mem u ∧ Sends d (s.regs 3) 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ byte

/-- The output index in its own object. -/
theorem sendVout (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 496) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 529) sp g s.mem u ∧ Sends d (s.regs 0) 4 4 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The amount in the scratch object. -/
theorem sendAmount (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1043) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1073) sp g s.mem u ∧ Sends d (s.regs 3) 8 8 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The sequence of the signed input in the scratch object. -/
theorem sendSequence (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1091) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1123) sp g s.mem u ∧ Sends d (s.regs 3) 4 8 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The hash of one output in its own object. -/
theorem sendSingle (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1272) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1305) sp g s.mem u ∧ Sends d (s.regs 3) 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The zero hash in place of the hash of the outputs. -/
theorem sendNoOutputs (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1307) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (zeroAt : readLE s.mem (sp + 152) 8 = z) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1346) sp g s.mem u ∧ Sends d z 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2, zeroAt]
  enter_write h user deep at_ trivial

/-- The third cached hash. -/
theorem sendOutputs (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1348) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d)
    (hashesAt : readLE s.mem (sp + 120) 8 = z) (byte : UserSpan p.readable z 1) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1389) sp g s.mem u ∧ Sends d (z + 64) 32 32 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, addZero, at_.stack, tabAt, sinkAt, (h.method user).2, hashesAt]
  enter_write h user deep at_ byte

/-- The lock time in the scratch object. -/
theorem sendLockTime (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1407) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1439) sp g s.mem u ∧ Sends d (s.regs 3) 4 8 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The hash type in the scratch object. -/
theorem sendHashType (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1454) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 1486) sp g s.mem u ∧ Sends d (s.regs 3) 4 8 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The length of the expanded P2WPKH script. -/
theorem sendPrefix (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 600) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 636) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The opcode OP_DUP. -/
theorem sendDup (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 651) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 687) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The opcode OP_HASH160. -/
theorem sendHash160 (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 702) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 738) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The push of 20 bytes. -/
theorem sendPush (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 753) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 789) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The opcode OP_EQUALVERIFY. -/
theorem sendEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 895) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 930) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

/-- The opcode OP_CHECKSIG. -/
theorem sendCheckSig (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 945) sp g s)
    (tabAt : readLE s.mem (sp + 192) 8 = tab) (sinkAt : readLE s.mem (sp + 200) 8 = d) :
    CheckedArrives p s (fun u =>
      Enters btcdAMD64ShaWriteBase (here + 978) sp g s.mem u ∧ Sends d (s.regs 0) 1 1 u) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [zeroAdd, at_.stack, tabAt, sinkAt, (h.method user).2]
  enter_write h user deep at_ trivial

end BtcLean.Impl.ISA.X86.Segwit
