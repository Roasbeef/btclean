import BtcLean.Impl.ISA.RV64.EngineWitnessDigestReply
import BtcLean.Impl.ISA.RV64.ExecuteHashInvoke

/-!
  # Resume RV64 opcodeHash160 at the reached allocation link

  The fresh digest object belongs to a different window from
  the active engine and stack. The handler resumes with x10
  pointing there and reloads all three input words from its frame.

  Checked claims:
  * One deterministic allocation lies between the pop and the hash call.
  * The checked caller gives the linked routine the original key slice.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {s w : State}

/-- A checked call to scriptcrypto.Hash160 follows the allocation reply.
Its caller's frame contains the new object pointer. -/
structure DigestCall (sig : List UInt8) (signature key : Script.Token) (w t : State) : Prop where
  /-- The actual runtime response resumes the caller and allocates fresh storage. -/
  reply : ∃ r, digestReply w = some r ∧ Next.Resumes (prior 4) w r ∧
    r.regs 10 = window 4 ∧ Allocated permissions (prior 4) (hashBase old + 136) (window 4) 20 ∧
    CheckedTrace permissions r t
  /-- The checked call enters the linked Hash160 symbol. -/
  pc : t.pc = btcdRV64Hash160Base
  /-- The return link points at the copy into the allocated array. -/
  link : t.regs 1 = btcdRV64OpcodeHash160Base + 94
  /-- The handler frame remains on the stack. -/
  stack : t.regs 2 = hashBase old + 136
  /-- The original goroutine survives the call. -/
  thread : t.regs 27 = 0x6000
  /-- The slice points into the second unlocking push. -/
  ptr : t.regs 10 = sliceBase 0xc000 signature.byteSize sig.length key.opcode
  /-- The supplied length is precisely the second payload size. -/
  len : t.regs 11 = word key.data.length
  /-- The slice retains its original capacity. -/
  cap : t.regs 12 = sliceCapacity signature.byteSize sig.length key.opcode
  /-- Only zeroing the new object and saving its pointer change memory. -/
  mem : t.mem = hashBuffer (zeroDigest w.mem) (hashBase old) (window 4)

/-- The reached allocation uses the modeled reply, then checked handler
instructions pass the popped slice to Hash160. -/
theorem AtRequest.invokeHash (req : AtRequest sig signature key s w)
    (typ : ObjectCall permissions (hashBase old + 136) 0x6000
      (btcdRV64OpcodeHash160Base + 82) btcdRV64DigestTypeBase btcdRV64DigestType 20 w)
    (image : Loaded live old w.mem btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)) :
    ∃ t, DigestCall sig signature key w t := by
  obtain ⟨r, call, res, obj⟩ := digestRuntime s _ req.trace typ
  have reply : r = resume w (window 4) (zeroDigest w.mem) := by
    unfold digestReply at call
    split at call
    · exact (Option.some.inj call).symm
    · contradiction
  have ptr : r.regs 10 = window 4 := by rw [reply]; rfl
  rw [ptr] at obj
  obtain ⟨pc, stack, thread, keeps⟩ := id res
  have safe := outside (b := hashBase old) (k := 296)
    (by decide) (by decide) image.2.2.1 image.2.2.2
  have text := keeps.mapped (priorSpan (by decide +kernel)) image.1
  have saved := req.saved separateHash
  obtain ⟨_, len, cap, data, _, _⟩ := saved
  obtain ⟨t, trace, dest, link, top, g, p, l, c, mem⟩ :=
    hashInvoke (r := r.regs) text image.2.1 safe (readable (by decide)) hashFrame.1 hashFrame.2
      (stack.trans req.stack) ((keeps.read (priorSpan (by decide))).trans data)
      ((keeps.read (priorSpan (by decide))).trans len)
      ((keeps.read (priorSpan (by decide))).trans cap)
  rw [← req.link, ← pc] at trace
  refine ⟨t, ⟨r, call, res, ptr, obj, trace⟩, dest, link, top,
    g.trans (thread.trans req.thread), p, l, c, ?_⟩
  rw [ptr, reply] at mem
  exact mem

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
