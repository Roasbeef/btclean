import BtcLean.Impl.ISA.RV64.CoreEvalLinked
import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreScriptHashObject

/-!
  # What Core's IsPushOnly keeps on RV64

  The function writes only to its own stack. So the code, the stack guard
  and the script do not change.

  Checked claims:
  * These facts survive every run that writes only to that stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open CoreEval (Linked)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {m heap : Memory} {sp cell guard obj data : Word} {code : List UInt8}

/-- The stack that the function writes, relative to its own frame. -/
def pushSlots : List (Word × Nat) := [(18446744073709551504#64, 208)]

/-- What does not change while the function runs. -/
structure PushEnv (p : Permissions) (sp cell guard obj data : Word) (code : List UInt8)
    (m : Memory) : Prop where
  /-- The function is mapped. -/
  linked : Linked p m
  /-- The reader is mapped. -/
  reader : CoreSpend.Linked p m
  /-- The guard has its value. -/
  seen : GuardSeen p m (sp - BitVec.ofNat 64 4000) (4000 + 96) cell guard
  /-- The script. -/
  script : ScriptAt p m obj data code 1048576
  /-- The script object is not on the stack. -/
  object : Apart (sp - BitVec.ofNat 64 4000, 4000 + 96) (obj, 32)
  /-- The script bytes are not on the stack. -/
  bytes : Apart (sp - BitVec.ofNat 64 4000, 4000 + 96) (data, code.length)
  /-- The script does not reach the end of the address space. -/
  ends : data.toNat + code.length < 2 ^ 64

/-- The written slots are in the used range. -/
private theorem slots_part : ∀ q ∈ spots sp pushSlots,
    Part q (sp - BitVec.ofNat 64 4000, 4000 + 96) := by
  intro q mem
  obtain rfl : q = (sp + 18446744073709551504#64, 208) := List.mem_singleton.mp mem
  have at_ : sp + 18446744073709551504#64 = sp - BitVec.ofNat 64 4000 + 3888#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [at_]
  exact Part.at_ (s := (sp - BitVec.ofNat 64 4000, 4000 + 96)) 3888#64 208
    (by dsimp only; decide)

/-- The function's own stores keep these facts. -/
theorem PushEnv.keep {s t : State} (h : PushEnv p sp cell guard obj data code s.mem)
    (path : CheckedTrace p s t) (same : Changes (spots sp pushSlots) s.mem t.mem) :
    PushEnv p sp cell guard obj data code t.mem :=
  ⟨h.linked.trace path, h.reader.trace path, h.seen.step same slots_part .refl,
    h.script.keep same (fun q mem => h.object.mono (slots_part q mem))
      fun q mem => h.bytes.mono (slots_part q mem), h.object, h.bytes, h.ends⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash
