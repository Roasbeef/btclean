import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.CheckSigLinked

/-!
  # The frame of x86-64 EvalChecksig

  The helper saves six registers and keeps 136 bytes of locals. Its
  body holds the two operand vectors, the flags and the two output
  pointers in callee-saved registers. The deepest callees are the
  secp256k1 functions, so the helper asks for 64 KiB of stack.

  Checked claims:
  * The saved slots survive every change that misses them.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The linked address of EvalChecksig. -/
abbrev here : Word := coreAMD64EvalCheckSigBase

/-- The stack bytes that the helper and its callees write: 64 KiB below
the stack pointer and the frame above it. -/
def stackRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 65536, 65720)

/-- The stack of the helper. Its link and four arguments lie above the
frame of 184 bytes. -/
abbrev Room (p : Permissions) (sp : Word) : Prop := StackRoom p 65536 184 40 sp

/-- The values in callee-saved registers during the body. -/
def live (version sig key flags err out : Word) : Nat → Word
  | 3 => version
  | 5 => sig
  | 12 => key
  | 13 => flags
  | 14 => err
  | _ => out

/-- The slots that the body reads back. The caller's registers are `r`. -/
structure Saved (m : Memory) (sp : Word) (r : Nat → Word) (checker guard version : Word) :
    Prop where
  /-- The checker object. -/
  checker : readLE m sp 8 = checker
  /-- The signature version. -/
  version : readLE m (sp + 44#64) 4 = version
  /-- The stack guard. -/
  guard : readLE m (sp + 120#64) 8 = guard
  /-- RBX. -/
  rbx : readLE m (sp + 136#64) 8 = r 3
  /-- RBP. -/
  rbp : readLE m (sp + 144#64) 8 = r 5
  /-- R12. -/
  r12 : readLE m (sp + 152#64) 8 = r 12
  /-- R13. -/
  r13 : readLE m (sp + 160#64) 8 = r 13
  /-- R14. -/
  r14 : readLE m (sp + 168#64) 8 = r 14
  /-- R15. -/
  r15 : readLE m (sp + 176#64) 8 = r 15

/-- The two ranges of saved slots. -/
def savedSlots (sp : Word) : List (Word × Nat) := [(sp, 8), (sp + 44#64, 4), (sp + 120#64, 64)]

variable {m heap : Memory} {sp checker guard version : Word} {r : Nat → Word}
  {rs : List (Word × Nat)}

/-- Changes elsewhere preserve the saved slots. -/
theorem Saved.after (h : Saved m sp r checker guard version) (keep : Changes rs m heap)
    (gap : ∀ q ∈ savedSlots sp, Clear rs q.1 q.2) : Saved heap sp r checker guard version := by
  have high : Clear rs (sp + 120#64) 64 := gap (sp + 120#64, 64) (by simp [savedSlots])
  have slot (q : Nat) (fit : q + 8 ≤ 64) :
      readLE heap (sp + 120#64 + BitVec.ofNat 64 q) 8 =
        readLE m (sp + 120#64 + BitVec.ofNat 64 q) 8 := keep.read (high.field q 8 fit)
  have s0 := slot 0 (by decide)
  have s1 := slot 16 (by decide)
  have s2 := slot 24 (by decide)
  have s3 := slot 32 (by decide)
  have s4 := slot 40 (by decide)
  have s5 := slot 48 (by decide)
  have s6 := slot 56 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s0 s1 s2 s3 s4 s5 s6
  exact ⟨(keep.read (gap (sp, 8) (by simp [savedSlots]))).trans h.checker,
    (keep.read (gap (sp + 44#64, 4) (by simp [savedSlots]))).trans h.version,
    s0.trans h.guard, s1.trans h.rbx, s2.trans h.rbp, s3.trans h.r12, s4.trans h.r13,
    s5.trans h.r14, s6.trans h.r15⟩

end BtcLean.Impl.ISA.X86.CheckSig
