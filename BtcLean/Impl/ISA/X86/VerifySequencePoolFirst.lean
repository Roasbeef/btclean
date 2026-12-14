import BtcLean.Impl.ISA.X86.VerifySequencePoolReader

/-!
  # The first checked x86-64 insertion

  From the actual reader request and the caller's zero count,
  the stack helper gets one header and its first payload. Bulk
  transfers use the linked import with the reached frame.

  Checked claims:
  * Both data-allocation sites share a fresh indexed response.
  * The initial header and payload are separate from the reader.
  * The copy stub and resolved slot meet the first caller's requirements.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

open StackCopy (DataAllocation)
open VerifyPairExample (resumed)

/-- Every reached payload allocation within the reserved region has
its own aligned, fresh slot and preserves the caller's retained bytes. -/
theorem Supply.payloadCall (h : Supply s.mem d) (space : Reserved d keep)
    (depth : d ≤ 1000) (size : n ≤ 520) (pc : s.pc = coreAMD64OperatorNewBase)
    (top : s.regs 4 = stack) (ret : readLE s.mem stack 8 = link)
    (site : link = coreAMD64StackCopyBase + 206 ∨ link = coreAMD64EvalScriptBase + 1824) :
    ∃ t, respond s = some t ∧ GetOp.Resumes keep s t ∧
      DataAllocation keep permissions (t.regs 0) n :=
  ⟨_, payloadAt pc top ret site h.1, give_keeps space depth s,
    space.payloadFresh access depth size⟩

private theorem firstSpace (size : n ≤ 520) :
    Reserved 0 (StackCopy.withHeader (withBuffer live (reader n) n) (headers 1)) := by
  have safe := (lower.empty.reserve size).array (count := 1) (by decide)
  rintro x (prior | array)
  · exact safe x (.inl (.inl prior))
  exact safe x (.inr array)

/-- The reader request fixes its address and the two following
allocations are fresh outside the reader and original live set. -/
theorem Supply.allocations (h : Supply s.mem 0) (size : n ≤ 520) :
    Allocations permissions live respond (0 + coreAMD64EvalScriptBase) sp low n s := by
  intro buf start via _ _
  obtain ⟨rfl, ready⟩ := h.reader size via
  constructor
  · intro call _ pc _ _ top _ ret arg
    exact ⟨_, headerAt (count := 1) pc top ret arg (by decide), resumed _ _ _,
      lower.firstHeader access size⟩
  intro fresh mid call before _ trace pc _ _ top _ ret _ _ _
  obtain ⟨rfl, after⟩ := ready.headers (count := 1) (by decide) before
  exact (after.path trace).payloadCall (firstSpace size) (by decide) size pc top ret (.inl rfl)

/-- Either interpreter's execution record is disjoint from the
resolved slot used by the first multi-byte insertion. -/
theorem Supply.firstLibraryAt {r : Nat → Word} {record : Word} (h : Supply s.mem 0)
    (area : s.regs 9 = sp + record) (site : record = 2176 ∨ record = 2304)
    (err : r 9 = 0x4000) :
    Library permissions live respond 0 move sp low (r 9) s.regs s.mem n := by
  intro _
  refine ⟨h.2, held (by decide +kernel), held (by decide),
      separate (by decide) (by decide) (by decide), ?_, fun _ _ _ _ => library _⟩
  rw [Eval.Numeric.SeparateData, Eval.Outside, area, err]
  rcases site with rfl | rfl <;>
    exact ⟨separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩

/-- The verifier's locking call places execution data away from the
resolved slot. The first multi-byte insertion therefore has its import. -/
theorem Supply.firstLibrary {r : Nat → Word} (h : Supply s.mem 0)
    (area : s.regs 9 = sp + 2304) (err : r 9 = 0x4000) :
    Library permissions live respond 0 move sp low (r 9) s.regs s.mem n :=
  h.firstLibraryAt area (.inr rfl) err

end BtcLean.Impl.ISA.X86.Verify.SequencePool
