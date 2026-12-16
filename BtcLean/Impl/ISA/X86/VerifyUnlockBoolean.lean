import BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands
import BtcLean.Impl.ISA.X86.VerifyUnlockBooleanData
import BtcLean.Impl.ISA.X86.EvalEqualSelect

/-!
  # The initialized Boolean selected on the reached comparison

  The selector uses the saved byte in R13B, independent of what
  the comparison and both sized deletes returned in RAX.

  Checked claims:
  * The selected header is the initialized static vector for the
    actual equality decision.
  * The first unused stack slot is available for that vector.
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
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior Contents Owned restrictFresh)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out first second pop : State}

variable {u w : State}

/-- The linked selector leaves the Boolean source in R14 and the
next available header in RBX. Both globals remain initialized. -/
structure Selected (yes : Bool) (array : Word) (u w : State) : Prop where
  /-- The actual selector executed after deleting the second operand. -/
  trace : CheckedTrace permissions u w
  /-- The spare path is at the source length calculation. -/
  pc : w.pc = coreAMD64EvalScriptBase + 17910
  /-- All stack items, reader and caller memory survive. -/
  mem : w.mem = u.mem
  /-- The active script and interpreter frame remain in registers. -/
  regs : Eval.Live sp (registers 6) w.regs
  /-- The original thread base is available. -/
  tls : w.fsBase = 0x6000
  /-- The direction flag remains clear. -/
  direction : w.directionFlag = false
  /-- The first unused header follows two occupied slots. -/
  next : w.regs 3 = array + 48
  /-- The conditional move reads its source from the linked global. -/
  source : w.regs 14 = Eval.Equal.boolVector yes
  /-- The comparison result itself is still live. -/
  bit : (w.regs 13).truncate 8 = if yes then 1 else 0
  /-- The loaded global headers represent [] and [1]. -/
  globals : BooleanData w.mem
  /-- The linked stack helper is available for the matching path. -/
  helper : Mapped coreAMD64PopStackBase coreAMD64PopStack w.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two-item prefix takes the checked spare-capacity path,
selecting the true vector precisely for the matching key hash. -/
theorem ReleasedOperands.select
    (h : ReleasedOperands hash signature key ptr address array fresh v out u)
    (start : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) :
    ∃ w, Selected (decide (Hash160.hash160 key = hash)) array u w := by
  obtain ⟨_, _, _, _, _, handler⟩ := start.1
  obtain ⟨source, image, _, arg⟩ := handler.loaded size h.reads
  obtain ⟨_, _, second⟩ := h.via
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have text := region_mapped image 17868 42
  have fetch := region_span ex (by decide +kernel : 17868 + 42 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Equal.select_eq] at text fetch
  have bit : (u.regs 13).truncate 8 = if decide (Hash160.hash160 key = hash) then 1 else 0 :=
    by simpa using h.equal
  have run := Eval.Equal.selectVector (f := u.flags) (fs := u.fsBase) _ text rfl fetch
    second.regs.2.1 second.stack arg h.stack.header bit (readable (by decide))
    (readable (by decide))
  rw [show coreAMD64EvalScriptBase + 17868#64 + 0 = u.pc from h.pc.symm] at run
  obtain ⟨_, w, path, pc, mem, seg, top, bp, script, saved, slot, src⟩ := run
  refine ⟨w, path, pc, mem, ⟨top.trans second.regs.1, bp.trans second.regs.2.1,
    script.trans second.regs.2.2⟩, seg.trans second.tls, path.direction.trans second.direction,
    slot, src, ?_, ?_, ?_⟩
  · rw [saved, bit]
  · rw [mem]
    exact (source.globals size).1
  rw [mem]
  exact (source.globals size).2

/-- The original P2PKH comparison selects the initialized true or
false vector for the actual key and the selected output commitment. -/
theorem selectBoolean {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array _ _ _ _ u =>
        ∃ w, Selected (decide (Hash160.hash160 key.data = hash)) array u w) := by
  apply (afterOperands seq pk size).extend
  intro array ptr address fresh call result target invoked out u site released _
  exact released.select site.prior size

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
