import BtcLean.Impl.ISA.RV64.VerifyKeyHashCallerEntry
import BtcLean.Impl.ISA.RV64.VerifyKeyHashImport
import BtcLean.Impl.ISA.RV64.EvalDupEnterHash

/-!
  # The linked RV64 Core verifier at OP_HASH160

  The script object and the dispatch table are protected across
  the unlocking calls and vector growth. The second opcode uses
  word 90 of the table and charges operation two.

  Checked claims:
  * The verifier reaches EvalScript + 1630 with the original
    signature and two disjoint copies of the key.
  * The saved opcode and resolved memset target are intact.
  * The unread suffix is precisely the 20-byte push followed by
    OP_EQUALVERIFY and OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live kept access)

set_option maxRecDepth 65536

/-- The original two-push verifier reaches OP_HASH160, preserving
the three occupied slots, the rest of the program and the saved
interpreter frame. The script pointer and the next reader fields
remain available for the commitment push. -/
def AtHashAt (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (t : State) : Prop :=
  let tail := 20 :: (hash ++ [136, 172])
  ∃ old v w,
    DupPrefix sig (169 :: tail) (Script.Token.readAll sig)
      [(ptr, signature), (address, key)] old v ∧
    Eval.Dup.Step permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)
      old address array fresh [(ptr, signature), (address, key)] key v w ∧
    CheckedTrace permissions w t ∧ t.pc = coreRV64EvalScriptBase + 1630 ∧
    t.regs 11 = 169 ∧ t.regs 12 = 169 ∧ t.regs 23 = word 1 ∧
    readLE t.mem (child sp + 208) 8 = 0x10000 + 2 ∧
    readLE t.mem (child sp + 72) 8 = 2 ∧
    Core.ScriptRange t.mem (0x10000 + 2) (0x10000 + 25) tail ∧
    Core.Output.Header t.mem (sp + 56) array (array + 72) (array + 96) ∧
    Core.Output.Holds t.mem array ptr (ptr + word signature.length) signature ∧
    Core.Output.Holds t.mem (array + 24) address (address + word key.length) key ∧
    Core.Output.Holds t.mem (array + 48) fresh (fresh + word key.length) key ∧
    DisjointRead address key.length fresh key.length ∧
    Text.Mapped coreRV64OperatorNewBase coreRV64OperatorNew t.mem ∧
    TextAccess permissions coreRV64OperatorNewBase coreRV64OperatorNew.size ∧
    readLE t.mem (child sp + 204) 4 = 169 ∧
    Import permissions t.mem 0 sp (regs 15) VerifyWitness.fill ∧
    ∃ r saved, r 10 = sp + 56 ∧
      Eval.Payload.Sequence.Registers r (child sp) (0x10000 + 25) 1 t.regs ∧
      Eval.ExitFrame permissions saved t.mem coreRV64EvalScriptBase (child sp)
        0x6028 0xc0ffee r ∧
      Eval.Payload.Sequence.Inherited permissions live t.mem r
        [(ptr, signature), (address, key), (fresh, key)] array 4 ∧
      r 11 = 0x3000 ∧ Eval.Dup.ReaderFields t.mem (child sp) 0 ∧
      Caller r t.mem ∧
      ∀ {a code}, LoadedText permissions live
        (VerifySequenceFixture.memory (118 :: 169 :: tail)) sp (regs 15) a code →
        DisjointRead 0x2000 4096 a code.size → Text.Mapped a code t.mem

/-- There is a reached hash entry with the indicated script bytes,
signature and key. -/
def AtHash (sig hash signature key : List UInt8) : Prop :=
  ∃ ptr address array fresh t, AtHashAt sig hash signature key ptr address array fresh t

/-- Two nonempty pushes and the selected P2PKH program reach the
hash handler with the exact signature and key from scriptSig. -/
theorem enterHash {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AtHash input.scriptSig.code.val hash signature.data key.data := by
  obtain ⟨old, ptr, address, v, array, fresh, w, path, run, _, _, _, _, rest,
      _, _, _, _, gap,
      ⟨u, saved, call, keep, outer, copy, loop, exit, prior, images, mask, stack⟩, _⟩ :=
    duplicate seq pk size
  have length := Spend.keyHashLength size
  rw [Spend.keyHashEncoding size] at length
  have small := length.le.trans (show 25 ≤ 10000 from by decide)
  have table := dispatch (sig := input.scriptSig.code.val) small
  obtain ⟨mapped, safe, childGap, _⟩ := table.after (by decide) call keep
  have ctx := (lockingContext small call keep).1
  rw [length] at ctx
  have dst := call.2.2.1
  have obj := call.2.2.2.1
  obtain ⟨t, trace, pc, first, second, state, cursor, charge, opcode, frame, current, suffix,
    reads, fields⟩ :=
    Eval.Dup.enterHashKeeping ctx (by rw [obj]; exact kept (by decide))
      (by rw [obj]; exact away (by decide))
      (by rw [dst, obj]; exact away (by decide)) loop exit prior images mask stack rest
      mapped table.2.1.1 childGap safe (by rw [dst]; exact away (by decide +kernel))
      (access (by decide))
  have slots := current.contents.1
  have third := slots.tail.tail.head
  rw [BitVec.add_assoc, show (24 : Word) + 24 = 48 from rfl] at third
  have header := current.header
  rw [dst] at header
  obtain ⟨span, code, exec⟩ := ctx.env.alloc
  have loaded := trace.mapped (images code exec span) exec.2
  have lib := afterTrace (afterCopy small call keep prior images) trace
  refine ⟨ptr, address, array, fresh, t, old, v, w, path, run, trace, pc, first, second,
    state.2.2.1, cursor, charge, suffix, header, slots.head, slots.tail.head, third, gap,
    loaded, exec, opcode, lib, u.regs, saved, dst, state, frame, current, obj, ?_,
    callerAtHash call outer copy reads frame, ?_⟩
  · rw [call.2.2.2.2.1] at fields
    exact fields
  intro a code text clear
  obtain ⟨orig, ex, outside, span⟩ := text
  have safe := Protected.ofText gaps.write ex span outside
  have before := (Core.SplitScript.frame _ input.scriptSig.code.val).mapped clear orig
  exact trace.mapped (images (safe.mapped keep before) ex span) ex.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
