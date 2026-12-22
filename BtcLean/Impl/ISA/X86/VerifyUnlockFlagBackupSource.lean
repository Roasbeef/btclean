import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupItem

/-!
  # The original pair remains available during the backup

  The three allocations are above all pre-existing caller and
  stack storage. At either iteration the link word is the only
  write below the new array. Earlier spills are below +1920.

  Checked claims:
  * Every original occupied payload is accessible and outside the link word.
  * Both original headers and all payload bytes survive both iterations.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems withRegion)

variable {flags : Script.Flags} {signature key bytes : List UInt8} {address : Word}
  {m out : Memory}

/-- An iteration only needs the selected payload from the first
interpreter return, with its original access permission. -/
theorem activePayload
    (h : FlagStack flags signature key ptr address m t)
    {buf : Word} (mem : (buf, bytes) ∈ [(ptr, signature), (address, key)]) :
    UserSpan permissions.readable buf bytes.length ∧ Span (occupied vector) buf bytes.length ∧
    DisjointRead (sp + 1864#64) 8 buf bytes.length := by
  have own := h.main.storage.2.1
  have alloc := own.fresh mem
  exact ⟨alloc.1.2.1, (own.span mem).mono fun _ x => before h (by decide) (.inl (.inl x)),
    (alloc.apart (held (by decide))).flip⟩

/-- All three pointer fields and all bytes of each original item
survive writes outside the prior storage or below +1920. -/
theorem activeStack
    (h : FlagStack flags signature key ptr address m t)
    (keep : Heap.Preserved (occupied vector) sp 1920 t.mem out) :
    MainStack permissions live out sp (Core.SequencePool.headers 2) 2
      [(ptr, signature), (address, key)] := by
  have header := h.main.header.after (out := out) fun i hi =>
    keep _ _ ((initial (held (by decide) : Span live (sp + 1984#64) 24)).field i 8 hi)
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead sp 1920 (sp + 1984#64) 24).field i 8 hi)
  obtain ⟨contents, own, alloc⟩ := h.main.storage
  have stack : Span live sp 1920 := held (by decide)
  have array : Span (occupied vector) (Core.SequencePool.headers 2) 48 :=
    (StackItems.regionSpan (withItems live [(ptr, signature), (address, key)])
      (addr := Core.SequencePool.headers 2) (n := 48) (by decide)).mono fun _ x =>
        before h (by decide) (.inl x)
  refine ⟨h.main.nonempty, h.main.fits, header, contents.after (StackItems.headersOfReads ?_)
    (own.protectedReads ?_), own, alloc⟩
  · intro i k fit
    exact keep _ _ (array.field i k fit) ((h.main.apart stack).field i k fit)
  intro a k region away
  exact keep _ _ (region.mono fun _ x => before h (by decide) (.inl (.inl x)))
    (away _ _ stack)

/-- Composing an iteration with earlier spills keeps the original
source and high verifier fields outside the spill region. -/
theorem Iteration.prior (h : Iteration second ptr bytes b u)
    (spills : Heap.Preserved (occupied vector) sp 1920 m b.mem) :
    Heap.Preserved (occupied vector) sp 1920 m u.mem :=
  spills.trans fun _ _ span gap => h.done.2.prior _ _ span (gap.storeField 1864 8 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
