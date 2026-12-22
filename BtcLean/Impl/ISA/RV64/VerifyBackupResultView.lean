import BtcLean.Impl.ISA.RV64.VerifyBackupResultExit
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueView
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseHeader

/-!
  # The RV64 caller reads the CHECKSIG item

  Checked claims:
  * A false result leaves one empty element.
  * A true result leaves one owned element containing the byte one.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (signatureBuffer)
variable {x y p final : State} {ok empty : Bool}

open Core.SequencePool (headers payload reader)
open KeyHash (trueStack falseStack AtResult ImageAt OperandsReleased TrueDepth)
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (readable)

open Core.StackItems (withRegion withItems Owned restrictFresh)
open VerifySequenceFixture (live imageIndex kept releases)
open VerifySequencePool (respond)
open KeyHash (trueStack_header falseStack_header)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- When the verifier sees a false result, the only element has no payload. -/
theorem ResultExit.falseHeader
    (h : ResultExit flags hash left right ptr address s v out empty false) :
    Core.Output.Header out.mem (sp + 56) (headers 4) ((headers 4) + 24) ((headers 4) + 96) ∧
    Core.Output.Header out.mem (headers 4) 0 0 0 ∧
    Core.Heap.Fresh live permissions.readable permissions.writable 0 0 (headers 4) 96 := by
  obtain ⟨z, _, _, depth, _⟩ := h.path
  obtain ⟨head, slot⟩ := falseStack_header depth.start.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  rw [h.mem, resultStack, ite_eq_right (by decide)]
  exact ⟨head.after fun i hi => (frame.field i 8 hi).read_store ..,
    slot.after fun i hi => (buffer.field i 8 hi).read_store ..,
    Eval.Payload.freshPrior depth.start.active.store.contents.2.2
      fun x old => .inl (moreLive x old)⟩

/-- The verifier owns the true byte, its header and all four array slots. -/
theorem ResultExit.trueView (h : ResultExit flags hash left right ptr address s v out empty true) :
    Verify.MainStack permissions live out.mem sp (headers 4) 4 [(payload 2, [1])] := by
  obtain ⟨z, _, _, depth, _⟩ := h.path
  obtain ⟨head, slot, byte⟩ := trueStack_header depth.start.active.store.header
  have frame : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
  have buffer : DisjointRead 0x4000 4 (headers 4) 24 := away (by decide)
  have data : DisjointRead 0x4000 4 (payload 2) 1 := away (by decide)
  have path := depth.path
  rw [ite_eq_left rfl] at path
  obtain ⟨_, _, _, _, _, alloc, _⟩ := path.path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, space, _⟩ := alloc.1
  have pool : Core.Heap.Fresh live permissions.readable permissions.writable 0 0
      (headers 4) 96 :=
    Eval.Payload.freshPrior depth.start.active.store.contents.2.2 fun x old => .inl (moreLive x old)
  have slots := restrictFresh (more := withItems live []) pool
    (fun _ h => by simpa [withItems] using h)
  have fresh : Core.Heap.Fresh (withRegion (withItems live []) (headers 4) 96)
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
    apply restrictFresh space
    rintro x (hx | hx)
    · have old : live x := by simpa [withItems] using hx
      exact .inl (.inl (.inl old))
    exact .inr hx
  obtain ⟨owned, storage⟩ :=
    Owned.nil.appendWithArray (bytes := [1]) (by decide) slots fresh
  rw [h.mem, resultStack, ite_eq_left rfl]
  refine ⟨by decide, by decide, head.after fun i hi => (frame.field i 8 hi).read_store ..,
    storage, owned, ?_⟩
  intro i hi
  have zero : i = 0 := by simp at hi; omega
  subst i
  refine ⟨slot.after fun i hi => (buffer.field i 8 hi).read_store .., ?_⟩
  intro j hj
  have zero : j = 0 := by change j < 1 at hj; omega
  subst j
  have one := (data.read_store (trueStack v.mem) 0).trans byte
  rw [readByte] at one
  change storeLE 4 (trueStack v.mem) 0x4000 0 (payload 2) = (1 : BitVec 8)
  simpa using congrArg (fun n : Word => n.truncate 8) one

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
