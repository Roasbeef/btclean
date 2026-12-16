import BtcLean.Impl.ISA.X86.VerifyUnlockPopDepth

/-!
  # The matched comparison leaves the original two payloads

  Each admissible hash and comparison service execution reaches the
  ordinary position increment. The next unread byte is OP_CHECKSIG.

  Checked claims:
  * `passComparison` retains the signature, public key and interpreter frame.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
variable {t : State}

/-- A checked matching comparison leaves the signature and key available
at the ordinary loop boundary, with one unread locking-script byte. -/
structure PassedEqual (hash signature key : List UInt8) (array ptr address : Word)
    (target u checked : State) : Prop where
  /-- The checked test, helper and delete response precede the depth test. -/
  via : ∃ t back, BooleanResult hash signature key array ptr address target u t ∧
    BooleanRelease signature key array ptr address t back ∧
    CheckedTrace permissions back checked
  /-- Control reaches the ordinary position increment. -/
  pc : checked.pc = coreAMD64EvalScriptBase + 723
  /-- The original segment base survives. -/
  tls : checked.fsBase = 0x6000
  /-- The script and frame registers retain their caller values. -/
  regs : Eval.Live sp (registers 6) checked.regs
  /-- The stack again owns the signature and public key. -/
  stack : MainStack permissions live checked.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The same reader allocation survives. -/
  space : DataAllocation (occupied live array 4 [(ptr, signature), (address, key)])
    permissions (reader 20) 20
  /-- The reader has no current data and retains capacity 20. -/
  readerAt : Core.Output.Header checked.mem (sp + 288#64) (reader 20) (reader 20) (reader 20 + 20)
  /-- Both sets of caller saves are intact. -/
  caller : Caller checked.mem
  /-- The external reads and interpreter frame are preserved. -/
  reads : ComparedReads target.mem checked.mem
  /-- The branch charged precisely three non-push opcodes. -/
  count : (readLE checked.mem (sp + 100#64) 4).truncate 32 = 3
  /-- The next cursor points to the script's final byte. -/
  iter : readLE checked.mem (sp + 184#64) 8 = data + 24
  /-- The only remaining opcode is OP_CHECKSIG. -/
  rest : Core.ScriptRange checked.mem (data + 24) (data + 25) [172]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching hash removes the true result and preserves the original
signature and public key at +723 under every admitted comparison reply. -/
theorem passComparison {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ checked,
        PassedEqual hash signature.data key.data array ptr address target u checked) := by
  apply (placeBoolean seq pk size).extend
  intro array ptr address fresh call result target invoked out u site released
  rintro ⟨t, test⟩
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  obtain ⟨back, pop⟩ := test.pop handler size same
  have keep := pop.reads test.reads
  have stack := pop.main test
  obtain ⟨checked, path, pc, mem, tls, regs⟩ := pop.depth handler keep stack size
  refine ⟨checked, ⟨t, back, test, pop, path⟩, pc, tls, regs, mem.symm ▸ stack,
    released.readerSpace, ?_, mem.symm ▸ pop.caller test.caller, mem.symm ▸ keep, ?_, ?_, ?_⟩
  · rw [mem]
    apply handler.empty.after
    intro i hi
    rw [BitVec.add_assoc]
    rw [← BitVec.ofNat_add]
    exact keep.2 _ _ (by rw [BitVec.toNat_ofNat]; omega)
  · rw [mem, keep.2 _ _ (by decide), handler.count]
  · rw [mem, keep.2 _ _ (by decide), handler.iter]
  rw [mem]
  apply test.rest.after
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  have eq := pop.read (a := data + 24) (n := 1)
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
