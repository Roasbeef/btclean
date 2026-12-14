import BtcLean.Impl.ISA.X86.VerifyPushFinish

/-!
  # Inputs to the locking script's data push on x86-64

  The verifier and interpreter share a relocated image. The empty
  first interpreter and call setup leave the copy import and the
  original script readable at the second interpreter entry.

  Checked claims:
  * The caller supplies the copy frame and live stack from that entry.
  * Only payloads longer than one byte require a resolved memmove.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- A larger item needs the resolved copy import and its response
for the actual reader buffer and newly allocated stack element. -/
def PushLibrary (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low err : Word) (m : Memory) (n : Nat) : Prop :=
  1 < n → Memmove.Resolved p bias move m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Protected live low sp err (bias + coreAMD64MemmoveSlot) 8 ∧
    ∀ buf, StackCopy.DataAllocation live p buf n →
      ∀ header, StackMove.Allocation (Eval.Payload.withBuffer live buf n) p header →
        Memmove.Runtime p (StackCopy.withHeader (Eval.Payload.withBuffer live buf n) header)
          move response

/-- The original import and its runtime contract still hold at the
second call, including separation from the execution-data stores. -/
theorem PushLibrary.after
    (h : PushLibrary p live response bias move sp low (r 9) s.mem n)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Payload.Library p live response bias move sp low (r 9) t.regs t.mem n := by
  intro many
  obtain ⟨⟨mapped, exec, access, value, bit⟩, code, ⟨slot, gap, safe⟩, runtime⟩ := h many
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, output, _⟩, kept, _⟩ := start
  refine ⟨⟨Eval.preserve path mapped exec, exec, access, (kept _ _ safe).trans value, bit⟩,
    code, slot, gap, ⟨stackPrefix safe.1 (by decide), ?_⟩, runtime⟩
  rw [output]
  exact outside_outputs safe (.inr rfl)

/-- The common caller obligations for copying an item follow from the
suffix and the linked stack helper's own frame and image. -/
theorem Suffix.copyInputs (h : Suffix p live remaining m bias sp low fs r flags items)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size) :
    Zero p live remaining m bias sp low fs canary r :=
  ⟨copy, image, truthPrefix h.text h.image, h.subset, h.release, h.frame, h.active, h.key.1,
    h.status⟩

/-- The reader's release targets the same sized delete as the
verifier at every common image bias. -/
theorem pushDelete (bias : Word) :
    GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) =
      bias + TokenizerImages.coreAMD64SizedDeleteBase := by
  rw [← Eval.Payload.deleteAddress, BitVec.add_assoc]
  rfl

/-- The live caller frame, actual script and mapped destructor
provide the interpreter's allocation and copy inputs. -/
theorem Zero.pushInputs
    (h : Zero p live remaining s.mem bias sp low fs canary r)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop bytes)
    (span : Span live data bytes.length) (gap : DisjointRead low 136 data bytes.length)
    (read : UserSpan p.readable data bytes.length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t) :
    Eval.Program p t.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) t.regs data stop bytes ∧
    Eval.Payload.Inputs p live t.mem t.regs (bias + coreAMD64EvalScriptBase) sp low fs
      (r 9) canary data bytes.length ∧
    Output.Header t.mem (t.regs 7) 0 0 0 ∧ Eval.Outside (r 9) (t.regs 9) (t.regs 7) 24 ∧
    (t.regs 2).truncate 32 &&& 64 = 0 ∧
    (⟨bias + coreAMD64EvalScriptBase, t.regs, t.flags, t.mem, fs⟩ : State) = t := by
  obtain ⟨prog, off, reserved, copy, header, apart, entry⟩ :=
    h.copyArguments ctx minimal locking path start
  refine ⟨prog, ⟨reserved, copy, ⟨span, gap, ?_⟩, read, reader, ?_⟩, header, apart, off, entry⟩
  · rw [start.1.2.2.2.2.2.1]
    exact locking.script.1.storeField 1984 24 (by decide)
  rw [pushDelete]
  exact ⟨h.release.2.2.mono h.subset, Eval.preserve path h.release.1 h.release.2.1, h.release.2.1⟩

end BtcLean.Impl.ISA.X86.Verify
