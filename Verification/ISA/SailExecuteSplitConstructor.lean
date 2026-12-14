import SailExecuteConstructor
import SailExecuteReturnLoaded

/-!
  # The same RV64 engine at both ends of the script switch

  Pair the constructor in its smaller image set. The execution
  then gains the terminal methods without changing its constructor
  requests, replies, saved registers or returned engine.

  Checked claims:
  * Extending the fetch region preserves all four allocation paths.
  * The final checked constructor return is valid under either policy.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open NewEngine (Returned ViaObject ViaStack)

set_option maxRecDepth 65536

variable {p : Permissions} {family : Word → Array (BitVec 8) → Prop}
  {live : Word → Prop} {respond : State → Option State} {m : Memory} {r : Nat → Word}
  {s t : State} {old g link typ ptr vm pair main alt script len cap : Word}
  {desc : Array (BitVec 8)} {n : Nat}

private theorem objectPath (sub : ExecSubset family)
    (via : ViaObject (executeOnly p) live respond old g link typ desc n ptr s t) :
    ViaObject (withinImages p family) live respond old g link typ desc n ptr s t := by
  obtain ⟨call, back, run, ⟨pc, ra, sp, thread, arg, image, ex, data⟩, reply, resume,
    result, alloc, tail⟩ := via
  exact ⟨call, back, sub.narrow run, ⟨pc, ra, sp, thread, arg, image,
    ⟨ex.1, ex.2.mono (sub.within p).1⟩, data⟩, reply, resume, result, alloc, sub.narrow tail⟩

private theorem stackPath (sub : ExecSubset family)
    (via : ViaStack (executeOnly p) live respond old g link n ptr s t) :
    ViaStack (withinImages p family) live respond old g link n ptr s t := by
  obtain ⟨call, back, run, ⟨pc, ra, sp, thread, arg, length, size, image, ex, data⟩,
    reply, resume, result, alloc, tail⟩ := via
  exact ⟨call, back, sub.narrow run, ⟨pc, ra, sp, thread, arg, length, size, image,
    ⟨ex.1, ex.2.mono (sub.within p).1⟩, data⟩, reply, resume, result, alloc, sub.narrow tail⟩

/-- The checked constructor return remains valid when the execution
phase admits additional fetches under the same data permissions. -/
theorem ExecSubset.returned (sub : ExecSubset family)
    (h : Returned (executeOnly p) live respond old vm pair main alt r m script len cap s) :
    Returned (withinImages p family) live respond old vm pair main alt r m script len cap s := by
  obtain ⟨_, _, _, _, success⟩ := execute_returned h
  obtain ⟨before, ⟨u, v, ⟨w, first, second⟩, third, fourth⟩, ret, last, _⟩ := h
  refine ⟨before, ⟨u, v, ⟨w, objectPath sub first, objectPath sub second⟩, stackPath sub third,
    stackPath sub fourth⟩, ret, ?_, sub.success success⟩
  obtain ⟨even, op, size, fetched, span, allowed, actual⟩ := last
  exact ⟨even, op, size, fetched, span.mono (sub.within p).1, allowed.mono (sub.within p), actual⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.ExecSubset.returned

end BtcLean.Impl.ISA.RV64.SailCheck
