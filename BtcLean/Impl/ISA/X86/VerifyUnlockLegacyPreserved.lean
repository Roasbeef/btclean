import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyBranch

/-!
  # Checker data preserved by the x86-64 hash routine's stack writes

  Every SHA call can use its entire 4096-byte scratch area. The
  nested writer starts lower in memory. Both active intervals end
  below the helper's processed script and mode fields and leave
  the original vector buffers untouched.

  Checked claims:
  * Writes below the helper preserve the original caller, vectors,
    active script and saved mode fields.
  * The two linked hash destinations still have the original
    checker fields and a full representation of the transaction.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

/-- With the live source established, writes in either interval below
the helper preserve its stack, script code and initial result. -/
theorem CheckerData.belowAt {deep next : Bool} [supplied : Core.CallerMemory (BitVec 64)]
    (h : CheckerData hash signature key array ptr address m deep)
    (nested : Bool) (source : Source hash heap next)
    (frame : Scan.Framed m heap (if nested then 0x26058 else scratchAt (sp - 8))
      (if nested then 5256 else 3880))
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap next := by
  have script : DisjointRead (if nested then 0x26058 else scratchAt (sp - 8))
      (if nested then 5256 else 3880) scriptCode 32 := by
    cases nested <;> exact separate (by decide) (by decide) (by decide)
  refine ⟨source, ?_, ?_, ?_, ?_, ?_⟩
  · apply h.stack.after
    · apply h.stack.header.after
      intro j hj
      have gap : DisjointRead (if nested then 0x26058 else scratchAt (sp - 8))
          (if nested then 5256 else 3880) (sp + 1984#64) 24 := by
        cases nested <;> exact separate (by decide) (by decide) (by decide)
      exact frame _ _ (gap.field j _ hj)
    exact fun _ _ away => frame _ _ (away _ _ (by cases nested <;> exact held (by decide)))
  · unfold Core.Storage
    rw [frame (scriptCode + 28) 4 (script.field 28 4 (by decide)),
      frame scriptCode 8
        (by cases nested <;> exact separate (by decide) (by decide) (by decide))]
    exact h.storage
  · apply h.script.after
    intro j hj
    rw [Spend.keyHashDeletion_length size bound] at hj
    exact frame.byte script (by omega)
  · rw [frame helperSP 8
        (by cases nested <;> exact separate (by decide) (by decide) (by decide)),
      frame (helperSP + 44) 4
        (by cases nested <;> exact separate (by decide) (by decide) (by decide))]
    exact h.mode
  rw [frame (sp + 178) 1
        (by cases nested <;> exact separate (by decide) (by decide) (by decide))]
  exact h.initial

/-- Restricting scratch writes to the area below the helper preserves
the script, both operands and the live caller bytes. -/
theorem CheckerData.belowHelper {deep : Bool} [supplied : Core.CallerMemory (BitVec 64)]
    (h : CheckerData hash signature key array ptr address m deep)
    (frame : Scan.Framed m heap (scratchAt (sp - 8)) 3880)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap deep :=
  h.belowAt false (h.source.after
    (fun _ _ safe => frame _ _ (safe.2.storeField 0 3880 (by decide)))) frame size bound

/-- A nested hash call retains the original checker inputs and
the live part of the original interpreter's external data. -/
theorem CheckerData.belowWriter [supplied : Core.CallerMemory (BitVec 64)]
    (h : CheckerData hash signature key array ptr address m)
    (frame : Scan.Framed m heap 0x26058 5256)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap true := by
  apply h.belowAt true _ frame size bound
  obtain ⟨sig, a, b, p, q, old, s, lock, keep⟩ := h.source
  exact ⟨sig, a, b, p, q, old, s, lock, fun _ _ gap =>
    (frame _ _ (gap.2.storeField 0 5256 (by decide))).trans (keep _ _ gap.outer)⟩

/-- Whichever branch the machine took, its frame leaves both original
operands, the active script, caller and interpreter data available. -/
theorem LegacyDecision.memory
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    letI := Core.Legacy.caller tx i coin
    CheckerData hash signature key array ptr address d.mem := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  exact call.memory.belowHelper
    (fun _ _ gap => h.choice.frame _ _ (gap.storeField 2840 792 (by decide))) size bound

/-- The selected input, spent amount, amount address and body bytes
still match the caller at the chosen hash destination. -/
theorem LegacyDecision.fields
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Core.CheckerFields d.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt d.mem tx.body ∧ readLE d.mem (d.regs 9) 8 = coin.output.value.toBitVec := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨args, body⟩ :=
    Core.Legacy.fields limits selected ((h.memory size bound).source.keepsLegacy size)
  refine ⟨args, body, ?_⟩
  rw [h.arguments.2.2.2.2.1]
  exact args.amountValue

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
