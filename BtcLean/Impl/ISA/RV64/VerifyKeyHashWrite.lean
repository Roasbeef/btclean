import BtcLean.Impl.ISA.RV64.VerifyKeyHashShaCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriteLink

/-!
  # RV64 Core reaches SHA-256 Write

  The linked constructor returns through its own stack check.
  The caller loads the key bounds from the live third slot of
  the grown stack, then calls Write with their difference.

  Checked claims:
  * The receiver holds the specification IV and zero count.
  * The Write payload is exactly the key of the selected input.
  * The link, stack and mapped code all belong to this same run.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequenceFixture (live kept)
open Core.SequencePool (reader)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual Write arguments, loaded code and retained data
at the call following the constructor. -/
structure Writing (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (x : State)
    (start : State → Prop := AtHashAt sig hash signature key ptr address array fresh) : Prop where
  /-- The constructor and the call to Write occur on the same path. -/
  prior : ∃ t call out back u v w,
    ConstructorAt sig hash signature key ptr address array fresh t call out back u v start ∧
    Initialized v w ∧ CheckedTrace permissions w x ∧ x.mem = w.mem ∧
    (∀ j, j ∉ [1, 10, 11, 12] → x.regs j = w.regs j)
  /-- The call reaches the linked method. -/
  target : x.pc = coreRV64Sha256WriteBase
  /-- The link returns to the capacity check. -/
  link : x.regs 1 = coreRV64EvalScriptBase + 13016
  /-- The caller still uses the interpreter stack. -/
  top : x.regs 2 = child sp
  /-- The receiver is saved in x8. -/
  saved : x.regs 8 = receiver
  /-- The first argument addresses the receiver. -/
  context : x.regs 10 = receiver
  /-- The second argument points to the key copy. -/
  data : x.regs 11 = fresh
  /-- The third argument is the key length in bytes. -/
  length : x.regs 12 = word key.length
  /-- The constructor established the initial SHA-256 state. -/
  initial : Core.Sha.Initial x.mem receiver
  /-- The whole receiver is readable. -/
  read : Span permissions.readable receiver 104
  /-- The whole receiver is writable. -/
  write : Span permissions.writable receiver 104
  /-- The key bytes are readable in a disjoint allocation. -/
  input : Core.Heap.Fresh live permissions.readable permissions.writable 0 0 fresh key.length
  /-- The top stack slot contains the exact supplied key. -/
  item : Core.Output.Holds x.mem (array + 48) fresh (fresh + word key.length) key
  /-- All three occupied slots and their payloads remain live. -/
  stack : ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Inherited permissions live x.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4
  /-- The output range still spans exactly twenty bytes. -/
  result : Core.Output.Header x.mem (child sp + 816) (reader 20) (reader 20 + 20) (reader 20 + 20)
  /-- The interpreter bytes are ready for the return. -/
  image : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript x.mem
  /-- The interpreter is executable. -/
  exec : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size
  /-- All six crypto symbols remain loaded and executable. -/
  helpers : HashText x.mem

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back u v : State} {start : State → Prop}

/-- The constructor returns to the actual script and the interpreter
passes the top key to the linked Write method. -/
theorem ConstructorAt.write (before : ConstructorAt sig hash signature key ptr address array fresh
    t call out back u v start) :
    ∃ x, Writing sig hash signature key ptr address array fresh x start := by
  have path := before
  obtain ⟨ready, ctor, slot, cell, value, _, _, _, header, _, _, r, dst, stack⟩ := before
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, exec⟩, _⟩ := ready
  obtain ⟨w, returned⟩ := ctor.initialize cell value exec
  have run := returned
  obtain ⟨_, pc, top, saved, keyPtr, _, mem, initial, image, helpers⟩ := returned
  have frame : Scan.Framed v.mem w.mem (child sp + -32) 1488 := by
    rw [mem]
    exact constructed_frame _
  have active := stack.afterFrame frame (kept (by decide)) (by rw [dst]; exact away (by decide))
  have third := active.contents.1.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  obtain ⟨x, trace, target, link, ctx, data, length, same, unchanged⟩ :=
    writeLink image exec saved (keyPtr.trans slot) active.contents.2.2 third
  rw [← pc] at trace
  refine ⟨x, ⟨t, call, out, back, u, v, w, path, run,
    trace, unchanged, same⟩, target, link, (same 2 (by decide)).trans top,
    (same 8 (by decide)).trans saved, ctx, data, length, unchanged.symm ▸ initial,
    readable (by decide), writable (by decide) (by decide),
    active.contents.2.1.fresh (by simp), unchanged.symm ▸ third,
    ⟨r, dst, unchanged.symm ▸ active⟩, ?_, trace.mapped image exec.2, exec, helpers.after trace⟩
  rw [unchanged, mem]
  apply header.after
  intro i hi
  have gap : DisjointRead receiver 104 (child sp + 816) 24 := away (by decide)
  have callee : DisjointRead (child sp + -32) 32 (child sp + 816) 24 := away (by decide)
  exact constructed_read _ (callee.field i 8 hi) (gap.field i 8 hi)

/-- After the constructor returns, the interpreter calls Write
on the copied key with the independent initial SHA-256 state. -/
theorem writeEntry {sig hash signature key : List UInt8}
    (entry : Constructor sig hash signature key) :
    ∃ ptr address array fresh x, Writing sig hash signature key ptr address array fresh x := by
  obtain ⟨ptr, address, array, fresh, t, call, out, back, u, v, before⟩ := entry
  exact ⟨ptr, address, array, fresh, before.write⟩

/-- Two nonempty pushes and a 20-byte locking hash reach Write
with the selected key and the freshly initialized receiver. -/
theorem callWrite {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ ptr address array fresh x, Writing input.scriptSig.code.val hash signature.data key.data
      ptr address array fresh x :=
  writeEntry (callSha seq pk size)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
