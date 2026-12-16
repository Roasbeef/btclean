import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdFinished

/-!
  # Core's local HASH160 vector on x86-64

  The caller has received the digest, with the original three stack
  items still in place. Installing the digest in the stack comes later.

  Checked claims:
  * The interpreter resumes at EvalScript+9658 with exactly HASH160(key).
  * The constructor and service frames preserve all earlier loop fields.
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
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

/-- The linked interpreter resumes with the actual output vector,
the three still-live items and its unread script and loader state. -/
structure Hashed (hash signature key : List UInt8) (array ptr address fresh : Word)
    (call result : State) : Prop where
  /-- The finalizer returned through its pushed link. -/
  pc : result.pc = coreAMD64EvalScriptBase + 9658
  /-- The stack and thread live at the same addresses. -/
  top : result.regs 4 = sp ∧ result.regs 5 = sp + 1840 ∧ result.fsBase = 0x6000
  /-- The script register, output address and ABI direction flag survive. -/
  saved : result.regs 12 = call.regs 12 ∧ result.regs 13 = reader 20 ∧
    result.directionFlag = false
  /-- The local vector holds the specification digest of the second push. -/
  digest : Core.Output.Holds result.mem (sp + 960#64) (reader 20) (reader 20 + 20)
    (Hash160.hash160 key)
  /-- This allocation cannot overlap any live payload or stack storage. -/
  space : StackCopy.DataAllocation (Core.StackItems.withRegion
    (withItems live [(ptr, signature), (address, key), (fresh, key)]) array 96)
    permissions (reader 20) 20
  /-- The original signature, key and copy remain represented. -/
  stack : MainStack permissions live result.mem sp array 4
    [(ptr, signature), (address, key), (fresh, key)]
  /-- The next 23 locking bytes still hold the committed push and checks. -/
  rest : Core.ScriptRange result.mem (data + 2) (data + 25) (20 :: (hash ++ [136, 172]))
  /-- The interpreter text remains mapped. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript result.mem
  /-- The interpreter text remains executable. -/
  exec : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size
  /-- The allocator and resolved helper state still account for three payloads. -/
  supply : Supply result.mem 3
  /-- The first 960 bytes of the interpreter frame, including the stack
  argument, cursor and counters, agree with entry to SHA-256 Write. -/
  fields : ∀ i n : Nat, i + n ≤ 960 →
    readLE result.mem (sp + word i) n = readLE call.mem (sp + word i) n

/-- The complete result vector is available to the subsequent interpreter
code without changing the original stack, script or active loop fields. -/
theorem RipemdFinished.hashed (h : RipemdFinished key scratch ripemd fin result)
    (h₀ : RipemdAt key call done ripemd)
    (live : RipemdLive hash signature key array ptr address fresh ripemd.mem)
    (size : hash.length = 20) : Hashed hash signature key array ptr address fresh call result := by
  obtain ⟨fs, bp, script, buf⟩ := h.saved
  refine ⟨h.pc, ⟨h.top.1, bp, fs⟩, ⟨script.trans h₀.regs.2.2, buf, h.top.2⟩,
    h.holds live, live.space, h.effects.stack live.stack live.space,
    live.rest.after ?_, h.effects.image live.code, executable (by decide) (by decide +kernel),
    live.supply.frame h.effects.keeps, ?_⟩
  · intro i hi
    have bound : i < 23 := by simpa [size] using hi
    exact h.effects.byte (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) bound
  intro i n bound
  refine (h.effects _ _ ?_ ?_ ?_).trans (h₀.effects _ _ ?_ ?_ ?_)
  all_goals
    refine DisjointRead.field (base := sp) (n := 960) ?_ i n bound
    exact separate (by decide) (by decide) (by decide)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Each of the four method entries precedes its own choice of scratch.
The continuation receives the original SHA Write entry and the result
on the same path. -/
def HashThrough (sig hash signature key : List UInt8)
    (next : Word → Word → Word → Word → State → State → Prop) : Prop :=
  ShaThrough sig hash signature key fun array ptr address fresh call ripemd =>
    ∃ back writer, RipemdReady key ripemd back ∧ RipemdWriting key ripemd back writer ∧
      ∀ third, ∃ out fin, RipemdWritten key third ripemd writer out ∧
        RipemdFinishing key ripemd out fin ∧
        ∀ fourth, ∃ result, RipemdFinished key fourth ripemd fin result ∧
          Hashed hash signature key array ptr address fresh call result ∧
          next array ptr address fresh call result

/-- On the selected P2PKH scripts the interpreter resumes with
HASH160 of the second unlocking push. Both constructors execute their
linked bytes. Each Write and Finalize uses the explicit service model. -/
theorem hashReturned {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    HashThrough input.scriptSig.code.val hash signature.data key.data
      (fun _ _ _ _ _ _ => True) := by
  apply (callRipemd seq pk size).continueWith
  intro array ptr address fresh call done ripemd entered kept _
  obtain ⟨back, ready⟩ := entered.construct kept.constants
  obtain ⟨writer, writing⟩ := ready.write kept
  refine ⟨back, writer, ready, writing, fun third => ?_⟩
  obtain ⟨out, written⟩ := writing.returned third
  obtain ⟨fin, final⟩ := written.finalizing writing kept
  refine ⟨out, fin, written, final, fun fourth => ?_⟩
  obtain ⟨result, returned⟩ := final.returned fourth
  exact ⟨result, returned, returned.hashed entered kept size, trivial⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
