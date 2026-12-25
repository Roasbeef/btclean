import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.InterpreterMultiCounts
import BtcLean.Impl.ISA.X86.PieceTactic
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # The release of a byte vector on x86-64

  The destructor of a vector of bytes stores its stack guard and leaves with
  a jump to operator delete. VerifyScript calls it for the bytes of a nested
  witness program.

  Checked claims:
  * operator delete is entered as if the caller of the destructor had
    called it with the start and the size of the block.
  * The only other change is the guard below the frame of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec ptr guard back : Word}
  {n : Nat} {g : Nat → Word} {u : State}

/-- The entry of the destructor. -/
abbrev releaseEntry : Word := coreAMD64VectorReleaseBase

/-- The destructor passes the block of its vector to operator delete. -/
theorem releaseVector (linked : Linked p u.mem) (room : StackRoom p 4104 32 0 sp)
    (call : Calling (sp + 32#64) fs g m releaseEntry back u) (obj : u.regs 7 = vec)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 32) (fs + 40#64) 8)
    (canary : readLE u.mem (fs + 40#64) 8 = guard) (read : UserSpan p.readable vec 24)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 32) vec 24)
    (first : readLE u.mem vec 8 = ptr) (stop : readLE u.mem (vec + 16#64) 8 = ptr + word n)
    (some : ptr ≠ 0) :
    CheckedArrives p u (fun t =>
      Calling (sp + 32#64) fs g t.mem (HeapService.delete).base back t ∧ t.regs 7 = ptr ∧
      t.regs 6 = word n ∧ t.mem = storeLE 8 u.mem (sp + 8#64) guard) := by
  have ex := (linked .release).2
  replace linked := (linked .release).1
  simp only [Code.base, Code.image] at linked ex
  have r0 : UserSpan p.readable vec 8 := read.head 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have a0 : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 32) vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have a16 : DisjointRead (sp - BitVec.ofNat 64 4104) (4104 + 32) (vec + 16#64) 8 :=
    apart.field 16 8 (by decide)
  have link := call.link
  have at_ : sp + 32#64 - 8 = sp + 24#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]
    rfl
  have top := call.top
  obtain ⟨pc, r, f, m1, tls'⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [top, at_] at link
  rw [at_] at top
  have test : (ptr == 0#64) = false := by simpa using some
  x86_steps 1 linked ex room [top, obj, StackReads.foreign away, StackReads.foreign a0,
    StackReads.foreign a16, canary, first, stop, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [top, obj, StackReads.foreign away, StackReads.foreign a0,
    StackReads.foreign a16, canary, first, stop, test, Bool.false_eq_true, ↓reduceIte]
  x86_steps 2 linked ex room [top, obj, StackReads.foreign away, StackReads.foreign a0,
    StackReads.foreign a16, canary, first, stop, Counts.span, BitVec.sub_self,
    beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have still : readLE (storeLE 8 m1 (sp + 8#64) guard) (sp + 24#64) 8 = back := by
    stack_reads
    exact link
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only [HeapService.base]; decide, rfl, ?_, ?_,
    ?_⟩, rfl, Counts.distance _ _, rfl⟩
  · rw [at_]
    exact (store_same still).symm
  · dsimp only
    rw [at_]
    rfl
  · exact fun j mem => Eq.trans (by revert j; simp [calleeSaved, put_apply]) (kept j mem)

end BtcLean.Impl.ISA.X86.Witness
