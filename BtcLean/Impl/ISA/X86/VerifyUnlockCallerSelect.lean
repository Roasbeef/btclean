import BtcLean.Impl.ISA.X86.VerifyUnlockCallerRead
import BtcLean.Impl.ISA.X86.VerifyUnlockBoolean

/-!
  # Both concrete return frames at the Boolean selector

  The locking interpreter must eventually restore the registers
  from entry at the verifier's +523 link. The verifier itself has
  a second set of saves for its own external caller.

  Checked claims:
  * Every admissible comparison and both operand releases preserve
    both return frames through the checked Boolean selection.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry : State}

variable {u out : State}

/-- The writes from the comparison and two sized deletes leave
both actual caller frames intact. -/
theorem ReleasedOperands.caller
    (h : ReleasedOperands hash signature key ptr address array fresh v out u)
    (tested : Compared hash signature key ptr address array fresh v back out)
    (old : Caller v.mem) : Caller u.mem := by
  obtain ⟨_, first, second⟩ := h.via
  apply old.after
  intro a n _ gap _ obj _
  have link : DisjointRead (sp - 8) 8 a n := gap.storeField 4096 8 (by decide)
  have endAt : DisjointRead (sp + 1992#64) 8 a n := obj.storeField 8 8 (by decide)
  rw [second.readAt link endAt, first.readAt link endAt, tested.frame _ _ gap]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every existing comparison continuation can recover the save
areas directly from the same reached states and response choices. -/
theorem ComparedThrough.caller
    {P : Word → Word → Word → Word → State → State → Prop}
    (h : ComparedThrough sig hash signature key P) (size : hash.length = 20) :
    ComparedThrough sig hash signature key (fun array ptr address fresh v u =>
      Caller u.mem ∧ P array ptr address fresh v u) := by
  apply HashThrough.extend h
  intro array ptr address fresh last ctor back call ripemd done fin result fourth write sha ripe _
  rintro ⟨target, invoked, selected, library, choices⟩
  have frame := selected.prior.caller (write.caller sha ripe) size
  refine ⟨target, invoked, selected, library, fun ret reply scratch volatile => ?_⟩
  obtain ⟨abi, out, u, tested, released, more⟩ := choices ret reply scratch volatile
  exact ⟨abi, out, u, tested, released, released.caller tested frame, more⟩

/-- Boolean selection retains the original interpreter return
registers and outer verifier saves for either comparison outcome. -/
theorem selectWithCaller {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array _ _ _ _ u => ∃ w,
        Selected (decide (Hash160.hash160 key.data = hash)) array u w ∧ Caller w.mem) := by
  apply ((selectBoolean seq pk size).caller size).extend
  intro array ptr address fresh call result target invoked out u _ _
  rintro ⟨keep, w, chosen⟩
  exact ⟨w, chosen, chosen.mem.symm ▸ keep⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
