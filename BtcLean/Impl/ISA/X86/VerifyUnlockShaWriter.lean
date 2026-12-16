import BtcLean.Impl.ISA.X86.VerifyUnlockShaSource

/-!
  # The x86-64 P2PKH caller at SHA-256 Write

  The initialized receiver and its selected byte range come from the
  same two interpreter invocations. This claim ends at the first
  instruction of Write.

  Checked claims:
  * The linked constructor returns and EvalScript calls the writer.
  * The input bytes are the copied public key from the unlocking script.
  * The active stack, unread script and zeroed result survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Core.SequencePool (reader)
open Core.StackItems (withRegion)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment interval)

variable {array fresh : Word} {last ctor back : State}

variable {dst : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The returned constructor and the CALL to Write preserve the
allocated result vector, the script cursor and the RIPEMD constants. -/
theorem ShaCall.kept
    (h : ShaCall sig hash signature key array ptr address fresh last ctor)
    (size : hash.length = 20) (keep : ShaFrame ctor.mem dst.mem) :
    Core.Output.Header dst.mem (sp + 960#64) (reader 20) (reader 20 + 20)
      (reader 20 + 20) ∧
    (∀ i : Nat, i < 20 → dst.mem (reader 20 + word i) = 0) ∧
    Core.ScriptRange dst.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172])) ∧
    Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV dst.mem := by
  have ctx : DisjointRead (sp + 1488#64) 104 (sp + 960#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have temp : DisjointRead (sp - 24) 24 (sp + 960#64) 24 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨h.result.after fun i hi => keep _ _ (ctx.field i 8 hi) (temp.field i 8 hi), ?_,
    h.rest.after ?_, ?_⟩
  · intro i hi
    exact (keep.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) hi).trans (h.bytes i hi)
  · intro i hi
    have bound : i < 23 := by simpa [size] using hi
    exact keep.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) bound
  intro i hi
  exact (keep.byte (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) hi).trans ((h.constants size).2 i hi)

/-- The P2PKH handler reaches the pinned Write method with the
computed initial SHA state and the original second push as input. -/
structure Writing (sig hash signature key : List UInt8) (array ptr address fresh : Word)
    (last ctor back dst : State) : Prop where
  /-- Both interpreters lead to the mapped constructor. -/
  prior : ShaCall sig hash signature key array ptr address fresh last ctor
  /-- The checked constructor returns to EvalScript+9555. -/
  init : Constructed ctor back
  /-- The checked caller selects the key and calls Write. -/
  call : WriteAt fresh key back dst
  /-- Both hash objects retain their linked methods. -/
  text : HashText dst.mem
  /-- The calling interpreter is still present. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript dst.mem
  /-- Write can execute at the actual PC. -/
  exec : UserSpan permissions.executable dst.pc coreAMD64Sha256Write.size
  /-- The SysV stack is aligned at entry. -/
  aligned : (dst.regs 4).toNat % 16 = 8
  /-- The callee can read the pushed link. -/
  link : UserSpan permissions.readable (dst.regs 4) 8
  /-- The context, guard and return slot contain all writes since construction began. -/
  frame : ShaFrame ctor.mem dst.mem
  /-- All three items remain in their original order and allocations. -/
  stack : MainStack permissions live dst.mem sp array 4
    [(ptr, signature), (address, key), (fresh, key)]
  /-- R13 still selects the third vector. -/
  source : ShaInput permissions sp (reader 20) fresh key dst
  /-- The writer receives the exact readable range in RSI and RDX. -/
  input : WriterInput key dst
  /-- The result vector is still the twenty-byte allocation. -/
  result : Core.Output.Header dst.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (reader 20 + 20)
  /-- The digest destination is still zero. -/
  bytes : ∀ i : Nat, i < 20 → dst.mem (reader 20 + word i) = 0
  /-- The 23 unread locking bytes are intact. -/
  rest : Core.ScriptRange dst.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The later RIPEMD constructor can still load its constants. -/
  constants : Mapped coreAMD64Ripemd160IVBase coreAMD64Ripemd160IV dst.mem
  /-- The allocator still tracks three payloads. -/
  supply : Supply dst.mem 3

/-- From the two encoded pushes and locking script, the interpreter
calls SHA-256 Write on precisely the second push. -/
theorem writeSha {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ array ptr address fresh last ctor back dst,
      Writing input.scriptSig.code.val hash signature.data key.data array ptr address fresh
        last ctor back dst := by
  obtain ⟨array, ptr, address, fresh, last, ctor, h⟩ := callSha seq pk size
  obtain ⟨back, done⟩ := h.construct size
  obtain ⟨dst, step⟩ := h.writeAt done
  have keep : ShaFrame ctor.mem dst.mem := by rw [step.mem]; exact done.frame.push _
  have stack := keep.stack h.stack
  have slot : back.regs 13 = ctor.regs 13 := done.2.2.2.2.2.2.2.1
  have src := h.input keep (step.regs.2.trans slot)
  have trace := done.trace.trans step.path
  obtain ⟨result, bytes, view, constants⟩ := h.kept size keep
  exact ⟨array, ptr, address, fresh, last, ctor, back, dst, h, done, step,
    h.text.path trace, Eval.preserve trace h.code (executable (by decide) (by decide +kernel)),
    by rw [step.pc]; exact executable (by decide) (by decide +kernel),
    by rw [step.top]; decide, by rw [step.top]; exact readable (by decide),
    keep, stack, src, step.input src stack (seq.bounds key (by simp)),
    result, bytes, view, constants, h.supply.path trace⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
