import BtcLean.Impl.ISA.X86.VerifyItemEncodingRetained
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagExit

/-!
  # A DER error returns to the verifier at +523 with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The interpreter restores its caller and reports status 23.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (reader)
open Eval.Payload.Sequence (occupied)

/-- The interpreter releases the reader and returns the DER status,
with its own entry registers restored and both operands still live. -/
def ItemEncodingExit (signature key : List UInt8) (ptr address array : Word)
    (r : Nat → Word) (u v : State) : Prop :=
  (∃ back, Eval.Payload.ViaDelete permissions
      (Eval.Payload.Sequence.occupied live array 4 [(ptr, signature), (address, key)]) respond
      coreAMD64EvalScriptBase sp (reader 20) 20 u back ∧
      Returns permissions back (· = v)) ∧
  v.pc = coreAMD64VerifyScriptBase + 523 ∧ v.fsBase = 0x6000 ∧
  GetOp.Restored r v.regs ∧ v.regs 0 = 0 ∧
  v.mem = storeLE 8 u.mem (sp - 8) (coreAMD64EvalScriptBase + 1438) ∧
  readLE v.mem (registers 9) 4 = 23 ∧
  ItemStack permissions live v.mem sp array 4 [(ptr, signature), (address, key)]

/-- The actual DER failure, reader and saved frame yield a checked
return at VerifyScript +523 under the original caller's guard. -/
theorem ItemEncodingFailure.exit {r : Nat → Word}
    (h : ItemEncodingFailure flags signature key ptr address array s t u)
    (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (del : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete s.mem)
    (data : readLE s.mem (sp + 288#64) 8 = reader 20)
    (limit : readLE s.mem (sp + 304#64) 8 = reader 20 + word 20)
    (stack : r 4 = sp + 1848)
    (caller : Eval.Retained permissions s.mem sp 0x6000 (coreAMD64VerifyScriptBase + 523) r) :
    ∃ v, ItemEncodingExit signature key ptr address array r u v := by
  obtain ⟨back, via, pc, tls, bp, no, mem⟩ := h.release image del data limit
  have ex := executable (a := coreAMD64EvalScriptBase) (n := coreAMD64EvalScript.size)
    (by decide) (by decide +kernel)
  have kept : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript back.mem := by
    rw [mem]
    exact externalCode (fun _ _ safe => h.reads safe.2 (safe.1.2.2.2 (by decide)))
      image ex (held (by decide +kernel))
  have code := region_mapped kept 0 2048
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code run
  have retained := h.retained caller
  rw [← mem] at retained
  have ret := Eval.retireAfter (f := back.flags) (regs := back.regs) false code
    (readable (by decide)) stack retained bp no run
  rw [← pc, ← tls] at ret
  obtain ⟨before, v, path, dec, step, site, thread, restore, result, same⟩ := ret
  refine ⟨v, ⟨back, via, before, v, path, dec, step, rfl⟩, site, thread.trans tls,
    restore, result, same.trans mem, ?_, ?_⟩
  · have gap : DisjointRead (sp - 8) 8 (registers 9) 4 :=
      separate (by decide) (by decide) (by decide)
    rw [same, mem, gap.read_store, h.status]
  rw [same, mem]
  apply h.stack.after
  · apply h.stack.header.after
    intro j hj
    exact ((separate (by decide) (by decide) (by decide) :
      DisjointRead (sp - 8) 8 (sp + 1984#64) 24).field j _ hj).read_store _ _
  intro a n away
  exact (away (sp - 8) 8 (held (by decide))).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
