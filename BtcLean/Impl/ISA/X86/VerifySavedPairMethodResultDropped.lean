import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedReader
import BtcLean.Impl.ISA.X86.VerifyUnlockTrueReleased

/-!
  # The terminal reader release preserves the Boolean

  The result occupies the first slot even if it has no payload.
  Check the header fields once and retain the allocated byte when present.

  Checked claims:
  * The original caller, stack result and status survive the release.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload)
open Eval.Checker
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader signatureBuffer)
open VerifyWitness (sp low)
open Eval.InlineInsert

variable {hash signature key : List UInt8} {ptr address array : Word} {flags : Script.Flags}
  {origin target u z back done next : State} {ok : Bool}
  [supplied : Core.CallerMemory (BitVec 64)]

open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)

variable {t first earlier loop alloc : State} {items : Items} {heap : Memory}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open Core.SequencePool renaming payload → poolPayload

variable {req : State}

/-- The reader release leaves the original guard, saved caller
frames and main item available for interpreter success. -/
structure ResultDropped (flags : Script.Flags) (hash signature key : List UInt8)
    (array : Word) (origin next back : State) (ok : Bool) : Prop where
  /-- The checked request used the full retained allocation. -/
  via : Eval.Payload.ViaDelete permissions (resultRegion array) respond
    coreAMD64EvalScriptBase sp (reader 20) 20 next back
  /-- The guard and register reloads are next. -/
  pc : back.pc = coreAMD64EvalScriptBase + 1438
  /-- The original segment and frame registers are intact. -/
  regs : back.fsBase = 0x6000 ∧ back.regs 4 = sp ∧ back.regs 5 = sp + 1840 ∧ back.regs 14 = 1
  /-- The retained array contains one item. -/
  head : Core.Output.Header back.mem (sp + 1984#64) array (array + 24) (array + 96#64)
  /-- The sole item represents the actual Boolean. -/
  item : VerifiedTop array back.mem ok
  /-- The original saved registers and return links survive. -/
  caller : Original flags signature key origin back.mem
  /-- The locking program and loader images survive. -/
  source : Source hash back.mem true
  /-- The interpreter reports a successful execution. -/
  status : (readLE back.mem (registers 9) 4).truncate 32 = 0

open Core.StackItems (regionSpan headersOfReads)

/-- The increment, success report and reader destruction leave both
possible result representations and the verifier caller intact. -/
theorem VerifiedItem.released
    (h : VerifiedItem flags hash signature key ptr address array origin target u z done next ok)
    (size : hash.length = 20) :
    ∃ back, ResultDropped flags hash signature key array origin next back ok := by
  obtain ⟨back, via, loc, tls, top, bp, yes, keep⟩ := h.freeReader size
  have same (a k) (span : Span (resultRegion array) a k)
      (link : DisjointRead (sp - 8) 8 a k) (pos : DisjointRead (sp + 108#64) 4 a k)
      (status : DisjointRead (registers 9) 4 a k) :
      readLE back.mem a k = readLE next.mem a k :=
    (keep _ _ span link).trans (Eval.final_read pos (fun _ => status))
  have sub : ∀ x, live x → resultRegion array x := fun _ x => .inl (.inl (.inl x))
  have header : Core.Output.Header back.mem (sp + 1984#64) array
      (array + 24) (array + 96#64) := by
    apply h.head.after
    intro i hi
    apply same
    · exact ((held (a := sp + 1984#64) (n := 24) (by decide)).field i 8 hi).mono sub
    all_goals exact (show DisjointRead _ _ (sp + 1984#64) 24 from
        separate (by decide) (by decide) (by decide)).field i 8 hi
  have first (i k : Nat) (bound : i + k ≤ 24) :
      readLE back.mem (array + word i) k = readLE next.mem (array + word i) k := by
    have fit := bound.trans (by decide : 24 ≤ 96)
    have full : Span (resultRegion array) array 96 :=
      (regionSpan reserved h.slots.2.1.1).mono fun _ x => .inl x
    exact same _ _ (full.field i k fit)
      ((h.slots.apart (held (by decide))).flip.field i k fit)
      ((h.slots.apart (held (by decide))).flip.field i k fit)
      ((h.slots.apart (held (by decide))).flip.field i k fit)
  refine ⟨back, via, loc, ⟨tls, top, bp, yes⟩, header, ?_, h.caller.after ?_,
    h.source.after ?_, ?_⟩
  · have item := h.item
    cases ok
    · change Core.Output.Header next.mem array 0 0 0 at item
      exact item.after (fun i hi => first i 8 hi)
    change MainStack permissions live next.mem sp array 4 [(poolPayload 2, [1])] at item
    obtain ⟨contents, owned, slots⟩ := item.storage
    refine ⟨item.nonempty, item.fits, header,
      contents.after (headersOfReads first) (owned.protectedReads ?_), owned, slots⟩
    intro a k span gap
    refine same _ _ (span.mono ?_) (gap _ _ (held (by decide))) (gap _ _ (held (by decide)))
      (gap _ _ (held (by decide)))
    intro x hx
    rcases hx with orig | ⟨member, belongs, byte⟩
    · exact sub _ orig
    rw [List.mem_singleton] at belongs
    subst member
    exact .inr byte
  · intro a k safe
    exact same _ _ (safe.1.mono fun _ x => .inl (.inl x))
      (safe.2.1.storeField 4096 8 (by decide))
      (safe.2.2.2.1.storeField 0 4 (by decide)) safe.2.2.2.2.2
  · intro a k ext
    exact same _ _ (ext.1.1.mono sub) (ext.2.storeField 4096 8 (by decide))
      (ext.1.2.2.1.storeField 108 4 (by decide)) (ext.1.2.2.2 (by decide))
  rw [keep _ _ ((held (by decide)).mono sub)
    (separate (by decide) (by decide) (by decide)), Eval.reportSuccess, ite_eq_right (by decide)]
  rw [Btcd.RiscV.readLE_store32]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
