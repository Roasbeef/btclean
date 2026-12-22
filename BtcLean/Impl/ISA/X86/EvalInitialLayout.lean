import BtcLean.Impl.ISA.X86.EvalInitialSlots

/-!
  # The key needs a second slot in the x86-64 interpreter

  The old array is full because the signature already occupies its
  only slot. The reader allocation must remain available during growth.

  Checked claims:
  * The physical key reader and the null slot satisfy the helper inputs.
  * The old header and new payload remain outside the scratch area.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

/-- The occupied first header forces the full-array insertion path.
The new reader limits and original frame provide all required inputs. -/
theorem KeyRead.full
    (h : KeyRead p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop
      array cursor buf token s)
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary data k)
    (size : 0 < token.data.length ∧ token.data.length ≤ 520) :
    FullInputs p (inserting live buf token.data.length [(0, [])]) s.mem bias sp low fs
      canary (r 7) array buf 1 token.data.length token.data := by
  have next : Inputs p (inserting live buf token.data.length [(0, [])]) s.mem r
      (bias + coreAMD64EvalScriptBase) sp low fs err canary data k :=
    env.extend fun _ h => .inl (.inl h)
  have stored := h.slots
  have space := stored.contents.2.1.withReader stored.contents.2.2 stored.reader
  have access : UserSpan p.readable buf token.data.length := space.2.2.1.2.1
  have hdr := h.frame
  refine ⟨hdr.mapped prog.ready.text prog.ready.exec env.reserved.image, prog.ready.exec,
    next.reserved.image, next.copy, ?_, ⟨prog.access, prog.write, next.reserved.frame,
      next.reserved.away⟩, hdr.stack, hdr.refs.2.2, hdr.minimal, ⟨hdr.alt, hdr.endAlt⟩,
    stored.header, space.2.1, ⟨by decide, by decide⟩, h.reader, ⟨size.1, size.2, le_rfl⟩,
    ⟨access, StackItems.prior _ (bufferLive space.2.2), (space.2.2.apart env.copy.frame).flip,
      (space.2.2.apart env.copy.output.1).flip⟩⟩
  rw [show bias + coreAMD64SizedDeleteBase =
      GetOp.deletePC (bias + coreAMD64EvalScriptBase + 0xd3b0) by
    simp only [GetOp.deletePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact next.release

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
