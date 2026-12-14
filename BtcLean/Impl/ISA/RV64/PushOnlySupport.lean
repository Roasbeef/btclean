import BtcLean.Impl.ISA.RV64.PushOnly
import BtcLean.Impl.ISA.RV64.NextFailureAccess

/-!
  # The failed-read context for the RV64 push-only helper

  A premature end of a push creates an error in Next. Its two
  runtime calls must retain the scanner code, input bytes and
  both saved caller links. The scanner itself has made no external
  call when it reaches the failed read.

  Checked claims:
  * Checked prefix execution preserves the required code and names.
  * The nested writes miss the link saved by the constructor.
-/

namespace BtcLean.Impl.ISA.RV64.PushOnly

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

variable {p : Permissions} {m : Memory} {protect : Word → Prop} {sp g data : Word}
  {bytes : List UInt8} {s t : State}

/-- The error path has code and data for the two runtime calls
and retains the caller's links, scanner text and input script. -/
structure ErrorSupport (p : Permissions) (protect : Word → Prop) (m : Memory)
    (sp data : Word) (len : Nat) : Prop where
  /-- Next has its error data, mappings and protected ranges. -/
  layout : Next.ErrorLayout protect p.readable m sp (sp + 16)
  /-- Every possible failing opcode has the required permissions. -/
  access : ∀ op, Next.ErrorAccess p sp op
  /-- The string helper is executable. -/
  concat : Span p.executable btcdRV64ConcatString4Base btcdRV64ConcatString4.size
  /-- The boxing helper is executable. -/
  box : Span p.executable btcdRV64ConvTBase btcdRV64ConvT.size
  /-- The scanner instructions are protected from runtime writes. -/
  code : Span protect btcdRV64PushOnlyBase btcdRV64PushOnly.size
  /-- The scanner text lies outside the combined call frame. -/
  text : Scan.Clear sp btcdRV64PushOnlyBase btcdRV64PushOnly.size
  /-- The input script is live during the runtime calls. -/
  script : Span protect data len
  /-- The scanner's saved link remains live. -/
  link : Span protect sp 8
  /-- The incoming stack pointer holds the constructor's own link. -/
  caller : Span protect (sp + 104) 8

/-- The linked instructions and opcode names remain available
after any checked scanner prefix confined to its stack. -/
theorem ErrorSupport.after (ctx : ErrorSupport p protect s.mem sp data bytes.length)
    (access : Access p sp g data bytes) (path : CheckedTrace p s t)
    (frame : Framed s.mem t.mem (Next.frame sp) 224) :
    Next.ErrorLayout protect p.readable t.mem sp (sp + 16) := by
  have h := ctx.layout
  have ex := ctx.access 0
  let region : Footprint := ⟨Next.frame sp, 224, Next.frame sp + 112, sp + 16⟩
  have keep : region.Preserves protect s.mem t.mem := fun a n _ safe => frame a n safe.1
  have table := access.tables.2.2.1
  have names := keep.names h.names h.table ⟨table, (Scan.Clear.nested table).2⟩
  exact ⟨⟨CheckedTrace.mapped path h.code.1 access.next.2, h.code.2⟩,
    ⟨CheckedTrace.mapped path h.toString.1 ex.toString.2, h.toString.2⟩,
    ⟨CheckedTrace.mapped path h.toBox.1 ex.toBox.2, h.toBox.2⟩,
    ⟨CheckedTrace.mapped path h.concat.1 ctx.concat, h.concat.2⟩,
    ⟨CheckedTrace.mapped path h.box.1 ctx.box, h.box.2⟩,
    names, h.table, h.records, h.data, h.separate, h.receiver, h.link,
    h.saved, h.localArea, h.access, h.barrier, h.flag⟩

/-- Next writes below the scanner and inside its tokenizer. The
constructor's incoming link is immediately past that tokenizer. -/
theorem incomingAway (sp : Word) : (Next.writes sp (sp + 16)).Away (sp + 104) 8 := by
  have addr : Next.frame sp + 112 = sp + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, DisjointRead.atOffsets _ (by decide)⟩
  · have bound : DisjointRead (Next.frame sp + 0#64) 104 (Next.frame sp + 208) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero, Next.frame, BitVec.add_assoc] at bound
    exact bound
  · change Apart (Next.frame sp + 112) (sp + 104) 8
    rw [addr]
    exact DisjointRead.atOffsets _ (by decide)

end BtcLean.Impl.ISA.RV64.PushOnly
