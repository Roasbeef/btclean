import BtcLean.Impl.ISA.X86.ExecutePositiveDrop
import BtcLean.Impl.ISA.X86.ExecuteCondition

/-!
  # The surviving x86-64 Script number

  The alternate stack drop boxes an ignored error. Its conversion
  contract protects the original live bytes, the new item header
  and the one byte the Boolean test uses.

  Checked claims:
  * The number survives the conversion and the Step return.
  * The final condition call can still read that byte.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start u : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- The stack payload holds the number outside the stack frame and
engine. The final Boolean test can read the payload byte. -/
def Payload (p : Permissions) (old vm buf : Word) (n : Nat) (out : Memory) : Prop :=
  readLE out buf 1 = BitVec.ofNat 64 n ∧ UserSpan p.readable buf 1 ∧
    DisjointRead (child old) 440 buf 1 ∧ DisjointRead vm 440 buf 1

/-- Finishing Step and calling the final condition leave the number intact. -/
theorem Payload.check (data : Payload p old vm buf n m) :
    Payload p old vm buf n (checkCall (completedStep m vm) (child old)) := by
  obtain ⟨val, access, stack, engine⟩ := data
  exact ⟨((stack.storeField 376 8 (by decide)).read_store _ _).trans
    ((completedStep_framed _ _ _ _ engine).trans val), access, stack, engine⟩

/-- The saved callers, plain engine fields, main item and encoded
number survive the alternate stack drop and its conversion call. -/
theorem AfterPositive.data
    (req : AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (free : StackClear live old)
    (liveDrop : DropLive live during old vm main) (payload : Span during buf 1)
    (drop : Dropped during (beforeDrop t.mem (child old) vm) (child old) fs (r 14) u) :
    StepData live m old vm main (r 5) ra buf 1 9 1 u.mem ∧ Payload p old vm buf n u.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, result, header, slice, byte, kept⟩ := req
  have slots := result.saved regions clear item
  have storage := result.1
  have engine := (storage.apart regions.engine).flip
  have stack := (storage.apart regions.stack).flip
  have same := drop.read payload stack (engine.storeField 160 8 (by decide))
  refine ⟨⟨drop.saved liveDrop clear slots, ?_, ?_, ?_,
    drop.kept liveDrop free kept (fun _ _ alive => (returnedFrame h).engine.apart alive)⟩,
    same.trans byte, storage.access.1, stack, engine⟩
  · simp (disch := decide) only [Plain, drop.engine liveDrop clear]
    exact (result.counts regions h clear frame).1
  · simp (disch := decide) only [SliceAt, BitVec.add_assoc, drop.engine liveDrop clear]
    simpa only [SliceAt, BitVec.add_assoc] using header
  simp (disch := decide) only [SliceAt, drop.item liveDrop item (itemEngine h)]
  exact slice

end BtcLean.Impl.ISA.X86.Execute
