import BtcLean.Impl.ISA.X86.EngineWitnessEqualPlace
import BtcLean.Impl.ISA.X86.ExecuteEqualExit

/-!
  # The x86-64 stack at the inner opcodeEqual return

  Checked claims:
  * The handler changes only the depth and the current slot after
    preparing its boolean result.
  * The saved frame pointer and original wrapper return link survive
    both pops, the comparison and either publication branch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {s t post : State} {bit : Bool} {a : Word} {n : Nat}

/-- Neither the updated depth nor the target header affects other reads. -/
theorem PlacedEqual.readAt (run : PlacedEqual bit t post)
    (depth : DisjointRead (window 0 + 296) 8 a n)
    (item : DisjointRead (StackPush.slot (window 2) 2) 24 a n) :
    readLE post.mem a n = readLE t.mem a n := by
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := run
  rw [mem]
  exact StackPush.read depth item _ _ _ _

/-- Even with an allocated byte, the only new write below the
engine address during encoding and publication is the nested link. -/
theorem PlacedEqual.lower (run : PlacedEqual bit t post) (enc : Encoded bit s t)
    (held : RV64.Span (prior 0) a n) (link : DisjointRead (equalFrame + 288) 8 a n) :
    readLE post.mem a n = readLE s.mem a n := by
  have engine : Allocated permissions (prior 0) old (window 0) 440 :=
    allocate (fun _ h => h) (by decide) (by decide)
  have array : Allocated permissions (prior 0) old (window 2) 72 :=
    allocate (fun _ h => lt_of_lt_of_le h (by decide : (window 0).toNat ≤ (window 2).toNat))
      (by decide) (by decide)
  rw [run.readAt ((engine.apart held).storeField 296 8 (by decide))
    ((array.apart held).storeField 48 24 (by decide)), enc.mem]
  exact boolHeap_keep _ _
    (held.mono fun _ b => lt_of_lt_of_le b (by decide : (window 0).toNat ≤ (window 6).toNat)) link

/-- Client code and both input scripts remain protected at this return. -/
theorem PlacedEqual.kept (run : PlacedEqual bit t post) (enc : Encoded bit s t)
    (prior : Core.Heap.Preserved live old 296 m s.mem) :
    Core.Heap.Preserved live old 296 m post.mem := by
  intro a n held gap
  exact (run.lower enc (held.mono initial)
    (outside (by decide) (by decide) held gap)).trans (prior _ _ held gap)

/-- The inner opcode's return clears both words of the error
interface and restores the wrapper frame. -/
def EqualBack (post out : State) : Prop :=
  Returns permissions post (· = out) ∧ out.pc = btcdAMD64OpcodeEqualVerifyBase + 37 ∧
  out.regs 4 = equalFrame + 416 ∧ out.regs 5 = equalFrame + 456 ∧ out.regs 14 = 0x6000 ∧
  out.fsBase = post.fsBase ∧ out.regs 46 = 0 ∧ out.regs 47 = 0 ∧
  out.mem = post.mem ∧ out.regs 0 = 0 ∧ out.regs 3 = 0

/-- The checked handler consumes the BP and return link installed
by this very invocation of opcodeEqualVerify. -/
theorem PlacedEqual.leave (run : PlacedEqual bit t post) (enc : Encoded bit s t)
    (check : Compared v s) (code : EqualCode post.mem) :
    ∃ out, EqualBack post out := by
  have saved : readLE post.mem (equalFrame + 400) 8 = equalFrame + 456 ∧
      readLE post.mem (equalFrame + 408) 8 = btcdAMD64OpcodeEqualVerifyBase + 37 := by
    obtain ⟨_, _, _, _, _, _, _, _, mem, _⟩ := check
    rw [run.lower enc (priorSpan (by decide)) (separate (by decide) (by decide) (by decide)),
      run.lower enc (priorSpan (by decide)) (separate (by decide) (by decide) (by decide)), mem]
    simp (disch := exact separate (by decide) (by decide) (by decide))
      only [comparedMemory, nippedWith, beforeSecond, equalSpill, beforeFirst, equalSaved,
        verifySaved, DisjointRead.read_store, readLE_store64, and_self]
  obtain ⟨_, pc, top, _, g, _, lo, hi, _⟩ := run
  have path := leaveEqual (r := post.regs) (f := post.flags) (fs := post.fsBase)
    code.equal.1 code.equal.2.1 (readable (by decide)) top saved.1 saved.2
  rw [← pc] at path
  obtain ⟨last, out, steps, ret, final, addr, rsp, bp, thread, fs, l, h, heap, nil⟩ := path
  exact ⟨out, ⟨last, out, steps, ret, final, rfl⟩, addr, rsp, bp, thread.trans g, fs,
    l.trans lo, h.trans hi, heap, nil⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
