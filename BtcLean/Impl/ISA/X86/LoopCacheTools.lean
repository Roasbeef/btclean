import BtcLean.Impl.ISA.X86.GoServicesCache
import BtcLean.Impl.ISA.X86.LoopLibrary

/-!
  # The library of the script loop serves btcd's signature cache on x86-64

  The library of the example adds replies for the hash opcodes and for the
  script loop to the library for CHECKSIG. None of them is at an entry point of
  the signature cache, so the cache gets the replies of the library for
  CHECKSIG.

  Checked claims:
  * The library of the example meets every contract that Exists and Add need.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.SigCache (CacheTools Slot)

variable {p : Permissions} {A : GoBump writerAssert} {H : GoHeap} {s : State} {d fee slots : Nat}
  {sc M base : Word} {f : Word × Array (BitVec 8)} {args : State → Prop}
  {result : State → Prop} {post : State → State → Prop}

/-- An entry point where neither the hash opcodes nor the script loop reply. -/
private def Away (base : Word) : Prop :=
  (base ≠ btcdAMD64Ripemd160Base ∧ base ≠ btcdAMD64Sha1SumBase ∧
    base ≠ btcdAMD64Hash160Base ∧ base ≠ btcdAMD64NewObjectBase) ∧ Quiet base

/-- A call at such an entry point has the replies of the library for CHECKSIG. -/
private theorem lift (pc : s.pc = base) (far : Away base) (h : Answers (library A) s result) :
    Answers (loopLibrary A) s result :=
  Library.over_pass (no_loop pc far.2 fun eq => absurd eq far.1.2.2.2)
    (Library.over_pass (no_reply pc far.1) h)

/-- A contract for a function at such an entry point holds for both libraries. -/
private theorem asks (far : Away f.1) (h : Asks p (library A) H d fee slots f args post) :
    Asks p (loopLibrary A) H d fee slots f args post := fun I start s e a r =>
  lift e.run.pc far (h I start s e a r)

/-- So does an atomic addition there. -/
private theorem atomic (far : Away base) (h : Atomic p (library A) base) :
    Atomic p (loopLibrary A) base := fun s pc call => lift pc far (h s pc call)

/-- The library of the example meets every contract that Exists and Add need,
if no routine relies on the place that its map returns. -/
theorem loop_cache_tools (slot : Slot p H slotAt) : CacheTools p (loopLibrary A) H d fee sc M :=
  have h := cache_tools (A := A) (d := d) (fee := fee) (sc := sc) (M := M) slot
  { enter := atomic (by unfold Away Quiet; decide) h.enter
    leave := atomic (by unfold Away Quiet; decide) h.leave
    wait := asks (by unfold Away Quiet; decide) h.wait
    wake := asks (by unfold Away Quiet; decide) h.wake
    lock := asks (by unfold Away Quiet; decide) h.lock
    unlock := asks (by unfold Away Quiet; decide) h.unlock
    find := fun hash size => asks (by unfold Away Quiet; decide) (h.find hash size)
    next := asks (by unfold Away Quiet; decide) h.next
    delete := asks (by unfold Away Quiet; decide) h.delete
    assign := fun hash sig key size valid =>
      asks (by unfold Away Quiet; decide) (h.assign hash sig key size valid)
    barrier := asks (by unfold Away Quiet; decide) h.barrier }

end BtcLean.Impl.ISA.X86.Services
