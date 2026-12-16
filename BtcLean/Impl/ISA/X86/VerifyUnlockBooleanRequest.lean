import BtcLean.Impl.ISA.X86.VerifyUnlockCallerSelect
import BtcLean.Impl.ISA.X86.EvalEqualSlot

/-!
  # The two routes out of the initialized Boolean globals

  The empty vector has zero length. The true object has exactly
  one byte. Only the latter path asks the allocator for storage.

  Checked claims:
  * Either header yields its initialized length.
  * The spare slot is writable and the request follows its actual
    checked instructions. The allocator is mapped at its linked PC.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The selected initialized header gives length zero or one. -/
theorem Selected.length (h : Selected yes array u w) :
    readLE w.mem (w.regs 14 + 8) 8 - readLE w.mem (w.regs 14) 8 = if yes then 1 else 0 := by
  rw [h.source]
  cases yes
  · change readLE _ (coreAMD64FalseVector + 8) 8 - readLE _ coreAMD64FalseVector 8 = 0
    rw [h.globals.2.1.2.1, h.globals.2.1.1]
    rfl
  change readLE _ (coreAMD64TrueVector + 8) 8 - readLE _ coreAMD64TrueVector 8 = 1
  rw [h.globals.1.1.2.1, h.globals.1.1.1]
  rfl

/-- The reached spare slot is cleared. Only selecting true results
in an allocation call, with mapped text and a saved return link. -/
structure BooleanRequest (yes : Bool) (array : Word) (w req : State) : Prop where
  /-- The checked path starts exactly at the selector's output. -/
  path : CheckedTrace permissions w req
  /-- The linked caller either skips allocation or passes size one. -/
  edge : Eval.Equal.SlotRequest w.mem w.regs w.fsBase (array + 48) yes req
  /-- The interpreter remains loaded. -/
  code : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript req.mem
  /-- The reached allocation, if any, has an executable image and valid SysV link. -/
  alloc : yes = true → Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew req.mem ∧
    UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size ∧
    LibraryEntry req (coreAMD64EvalScriptBase + 17952)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Checking the selected header and free slot gives the one-byte
request on a match and the direct empty arm on a mismatch. -/
theorem Selected.request (h : Selected yes array u w)
    (site : AtEqualVerify hash signature key ptr address array fresh call result v)
    (prior : ReleasedOperands hash signature key ptr address array fresh v out u)
    (size : hash.length = 20) : ∃ req, BooleanRequest yes array w req := by
  obtain ⟨_, _, _, _, _, handler⟩ := site.1
  obtain ⟨source, image, _⟩ := handler.loaded size prior.reads
  rw [← h.mem] at source image
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have read : UserSpan permissions.readable (w.regs 14) 24 := by
    rw [h.source]
    cases yes <;> exact readable (by decide)
  have write : UserSpan permissions.writable (w.regs 3) 24 := by
    rw [h.next]
    exact prior.stack.storage.2.2.2.1.field 48 24 (by decide)
  have link : UserSpan permissions.writable (w.regs 4 - 8) 8 := by
    rw [h.regs.1]
    exact writable (by decide) (by decide)
  obtain ⟨_, req, path, edge⟩ := Eval.Equal.requestSlot yes image h.pc ex h.length read write link
  rw [h.next] at edge
  refine ⟨req, path, edge, Eval.preserve path image ex, ?_⟩
  rintro rfl
  obtain ⟨_, _, _, _, _, _, _, _, top, _, mem⟩ := edge
  rw [h.regs.1] at top mem
  have exec : UserSpan permissions.executable coreAMD64OperatorNewBase coreAMD64OperatorNew.size :=
    executable (by decide) (by decide +kernel)
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have loaded := source.loaded (code := coreAMD64OperatorNew)
    (Segment.mappedWith (i := imageIndex coreAMD64OperatorNewBase) ok rfl) exec
    (held (by decide +kernel)) (by decide)
  refine ⟨Eval.preserve path loaded exec, exec, libraryEntry top (path.direction.trans h.direction)
    ?_ (by decide)⟩
  rw [mem]
  exact Btcd.RiscV.readLE_store64 _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
