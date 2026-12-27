import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CorePushOnlyRoom
import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.ScriptHashObject

/-!
  # What Core's IsPushOnly keeps on x86-64

  The function writes only to its own stack. So the code, the stack guard
  and the script do not change.

  Checked claims:
  * These facts survive every run that writes only to that stack.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {fs sp guard back obj data : Word} {code : List UInt8}

/-- The stack that the function writes, relative to its own frame. -/
def pushSlots : List (Word × Nat) := [(18446744073709551520#64, 152)]

/-- What does not change while the function runs. -/
structure PushEnv (p : Permissions) (fs guard obj data : Word) (code : List UInt8)
    (m : Memory) : Prop where
  /-- The function is mapped. -/
  linked : Linked p m
  /-- The reader is mapped. -/
  reader : CheckSig.Linked p m
  /-- The guard has its value. -/
  canary : readLE m (fs + 40#64) 8 = guard
  /-- The script. -/
  script : ScriptAt p m obj data code 1048576

/-- The written slots are in the used range. -/
private theorem slots_part : ∀ q ∈ spots sp pushSlots,
    Part q (sp - BitVec.ofNat 64 4032, 4096) := by
  intro q mem
  obtain rfl : q = (sp + 18446744073709551520#64, 152) := List.mem_singleton.mp mem
  have at_ : sp + 18446744073709551520#64 = sp - BitVec.ofNat 64 4032 + 3936#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [at_]
  exact Part.at_ (s := (sp - BitVec.ofNat 64 4032, 4096)) 3936#64 152
    (by dsimp only; decide)

/-- The function's own stores keep these facts. -/
theorem PushEnv.keep {s t : State} (h : PushEnv p fs guard obj data code s.mem)
    (fixed : PushRoom p fs sp back obj data code.length) (path : CheckedTrace p s t)
    (same : Changes (spots sp pushSlots) s.mem t.mem) :
    PushEnv p fs guard obj data code t.mem := by
  refine ⟨h.linked.trace path, h.reader.trace path, ?_, h.script.keep same
    (fun q mem => fixed.object.mono (slots_part q mem))
    fun q mem => fixed.bytes.mono (slots_part q mem)⟩
  exact (same.read (Clear.apart (r := (fs + 40#64, 8)) fun q mem =>
    fixed.away.mono (slots_part q mem))).trans h.canary

end BtcLean.Impl.ISA.X86.ScriptHash
