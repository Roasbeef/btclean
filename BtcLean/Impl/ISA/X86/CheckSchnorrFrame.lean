import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.WalkTactic
import BtcLean.Impl.ISA.X86.XOnlyCall

/-!
  # The frame of x86-64 CheckSchnorrSignature

  The prologue saves six registers and the stack guard. It reads the last
  two arguments from the stack, checks the signature version and the
  length of the key, and branches on the length of the signature.

  Checked claims:
  * After the prologue the callee-saved registers hold the arguments.
  * The lengths 64 and 65 lead to the two calls of the key constructor.
    Every other length leads to the exit for the size error.
  * With the saved slots and the guard intact, control returns to the
    caller's link with the callee-saved registers restored.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of CheckSchnorrSignature. -/
abbrev here : Word := coreAMD64CheckSchnorrSignatureBase

/-- The function is mapped and executable. -/
abbrev Text (p : Permissions) (m : Memory) : Prop :=
  Mapped here coreAMD64CheckSchnorrSignature m ∧
    UserSpan p.executable here coreAMD64CheckSchnorrSignature.size

/-- The function writes its 152-byte frame and 49272 bytes below it. It
reads the return link and two arguments above the frame. -/
abbrev Room (p : Permissions) (sp : Word) : Prop := StackRoom p 49272 152 24 sp

/-- The words that the epilogue reads. -/
def saved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(88, guard), (104, g 3), (112, g 5), (120, g 12), (128, g 13), (136, g 14), (144, g 15),
    (152, back)]

/-- The registers of the function. RBX holds the checker, RBP the
signature, R12 the place for the error, R13 the execution data and R15D
the signature version. -/
def held (g : Nat → Word) (this sig err exec version : Word) : Nat → Word
  | 3 => this
  | 5 => sig
  | 12 => err
  | 13 => exec
  | 15 => version
  | j => g j

/-- The block for a signature of `len` bytes. -/
def branch (len : Word) : Word := if len = 64 then 368 else if len = 65 then 160 else 101

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs back guard exec err : Word}

/-- Close the goal after the prologue. -/
local macro "entered " link:ident : tactic =>
  `(tactic|
    (refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
     · simp [calleeSaved, put_apply, held]
     · spot_changes
     · simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat]
       refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [$link:ident]))

/-- The prologue and the choice by the length. -/
theorem enter (text : Text p m) (room : Room p sp) (top : r 4 = sp + 152#64) (leaf : Bool)
    (version : (r 9).truncate 32 = if leaf then 3#32 else 2#32) (size : r 8 = 32)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 49272) 49448 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 152#64) 8 = back)
    (execAt : readLE m (sp + 160#64) 8 = exec) (errAt : readLE m (sp + 168#64) 8 = err) :
    CheckedArrives p ⟨here, r, f, m, fs⟩ (fun t => t.pc = here + branch (r 2) ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 1 = r 1 ∧
      (∀ j ∈ calleeSaved, t.regs j =
        held r (r 7) (r 6) err exec (if leaf then 3 else 2) j) ∧
      Changes (spots sp [(88, 64)]) m t.mem ∧ Slots t.mem sp (saved r guard back)) := by
  obtain ⟨code, ex⟩ := text
  x86_steps 8 code ex room [top, StackReads.foreign away, canary, tls, true_and, execAt, errAt]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (r 9 + 18446744073709551614#64)) =
      if leaf then 1#64 else 0#64 := by
    have : (r 9 + 18446744073709551614#64).truncate 32 =
        (r 9).truncate 32 + (18446744073709551614#64).truncate 32 :=
      BitVec.setWidth_add (r 9) _ (by decide)
    rw [this, version]
    cases leaf <;> decide
  have full : BitVec.zeroExtend 64 (BitVec.truncate 32 (r 9)) =
      if leaf then 3#64 else 2#64 := by
    rw [version]
    cases leaf <;> decide
  rw [low]
  have pass : (!(decide ((BitVec.zeroExtend 64 (BitVec.truncate 32
      (if leaf then 1#64 else 0#64))).toNat < (BitVec.zeroExtend 64
        (BitVec.truncate 32 1#64)).toNat) || BitVec.zeroExtend 64 (BitVec.truncate 32
          (if leaf then 1#64 else 0#64)) == BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) =
            false := by
    cases leaf <;> decide
  rw [pass]
  simp only [Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 code ex room [size]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_steps 1 code ex room [full]
  unfold branch
  by_cases short : r 2 = 64
  · have yes : (r 2 == 64#64) = true := beq_iff_eq.mpr short
    rw [ite_eq_left short, ite_eq_left yes]
    entered link
  have no : ¬(r 2 == 64#64) = true := fun h => short (beq_iff_eq.mp h)
  rw [ite_eq_right short, ite_eq_right no]
  x86_steps 1 code ex room [top]
  by_cases long : r 2 = 65#64
  · have yes : (r 2 == 65#64) = true := beq_iff_eq.mpr long
    rw [ite_eq_left long, ite_eq_left yes]
    entered link
  have other : ¬(r 2 == 65#64) = true := fun h => long (beq_iff_eq.mp h)
  rw [ite_eq_right long, ite_eq_right other]
  entered link

/-- The epilogue. -/
theorem leave (text : Text p m) (room : Room p sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (slots : Slots m sp (saved g guard back)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨here + 116, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 160#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  obtain ⟨code, ex⟩ := text
  simp only [Slots, saved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at slots
  obtain ⟨s88, s104, s112, s120, s128, s136, s144, s152, -⟩ := slots
  x86_steps 1 code ex room [top, s88, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s104, s112, s120, s128, s136, s144,
    s152, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.CheckSchnorr
