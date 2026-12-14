import BtcLean.Impl.ISA.X86.EngineWitnessDigestReply

/-!
  # The x86-64 hash caller after allocation

  Checked claims:
  * A checked CALL uses the popped public-key slice and its exact capacity.
  * The result pointer is saved in the same frame before the callee sees
    the link back to opcodeHash160.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (priorSpan)
open BtcLean.Impl.Btcd.RiscV (readLE_store64)

/-- The caller resumes after allocating its result and invokes the
pinned scriptcrypto.Hash160 on the original slice. -/
structure DigestCall (sig : List UInt8) (signature key : Script.Token) (out t : State) : Prop where
  /-- The linked instructions start at the allocator's actual reply. -/
  via : ∃ back, DigestReply out back ∧ CheckedTrace permissions back t
  /-- The next PC is the linked hash routine. -/
  pc : t.pc = btcdAMD64Hash160Base
  /-- RSP points at the pushed link. -/
  top : t.regs 4 = hashFrame + 288
  /-- The saved dispatcher frame remains at RBP. -/
  base : t.regs 5 = hashFrame + 392
  /-- The goroutine pointer and FS base are unchanged. -/
  thread : t.regs 14 = 0x6000 ∧ t.fsBase = 0
  /-- The runtime's zero vector survives. -/
  zero : t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- RAX points inside the unlocking script's second push. -/
  ptr : t.regs 0 = sliceBase 0xc000 signature.byteSize sig.length key.opcode
  /-- RBX holds the exact payload size. -/
  len : t.regs 3 = word key.data.length
  /-- RCX holds the reloaded slice capacity. -/
  cap : t.regs 1 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- The caller resumes at the copy from the digest return area. -/
  link : readLE t.mem (t.regs 4) 8 = btcdAMD64OpcodeHash160Base + 103
  /-- The handler saved its fresh result pointer before the call. -/
  result : readLE t.mem (hashFrame + 384) 8 = window 4
  /-- Only the cleared result, its saved pointer and the link change. -/
  memory : t.mem = hashInvoke (zeroDigest out.mem) hashFrame (window 4)

/-- A typed allocation followed by the checked instruction sequence
reaches the linked HASH160 routine with the selected key slice. -/
theorem RequestAt.invokeWith
    (run : RequestAt m i sig h signature key v out)
    (code : Loaded live old m btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160
      (UserSpan permissions.executable btcdAMD64OpcodeHash160Base btcdAMD64OpcodeHash160.size))
    (reply : ∃ back, DigestReply out back) :
    ∃ t, DigestCall sig signature key out t := by
  obtain ⟨back, answer⟩ := reply
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, call⟩, _⟩ := run.1
  have req := run.2.1
  have image := code.after run.2.2.1
  obtain ⟨pc, stack, base, thread, tls, lo, hi, keeps⟩ := answer.abi
  rw [run.2.2.2.2.1] at pc
  rw [req.top, BitVec.add_assoc] at stack
  have text := keeps.mapped (priorSpan (by decide +kernel)) image.1
  obtain ⟨_, len, cap, ptr, _⟩ := req.saved frameApart
  obtain ⟨_, t, trace, dest, top, bp, g, fs, low, high, src, size, room, mem⟩ :=
    invokeHash (r := back.regs) (f := back.flags) (fs := back.fsBase) (sp := hashFrame)
      text image.2.1 (writable (by decide) (by decide)) (readable (by decide)) stack
      ((keeps.read (priorSpan (by decide))).trans ptr)
      ((keeps.read (priorSpan (by decide))).trans len)
      ((keeps.read (priorSpan (by decide))).trans cap)
  rw [← pc] at trace
  rw [answer.pointer, answer.written] at mem
  refine ⟨t, ⟨back, answer, trace⟩, dest, top, bp.trans (base.trans req.base),
    ⟨g.trans (thread.trans (req.thread.trans call.thread.1)),
      fs.trans (tls.trans (req.tls.trans call.thread.2))⟩,
    ⟨low.trans (lo.trans (req.lo.trans call.zero.1)),
      high.trans (hi.trans (req.hi.trans call.zero.2))⟩, src, size, room, ?_, ?_, mem⟩
  · rw [mem, top, hashInvoke, readLE_store64]
  · simp (disch := decide) only [mem, hashInvoke, DisjointRead.read_field, readLE_store64]

/-- The concrete allocator response is followed by a checked path to
scriptcrypto.Hash160 with the same public key saved by the pop. -/
theorem RequestAt.invoke
    (ok : Segment.ordered 0
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)) = true)
    (run : RequestAt (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
      i sig h signature key v out) :
    ∃ t, DigestCall sig signature key out t :=
  run.invokeWith (DigestLayout.code ok 31 rfl (by decide +kernel)) (run.respondToHash ok)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
