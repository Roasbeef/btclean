import SailExecuteLayout

/-!
  # The RV64 constructor contracts under restricted fetch

  Keep the original responder. A call reached with fewer executable
  addresses is also reached under the original permissions. The
  data-access predicates for the returned storage are unchanged.

  Checked claims:
  * The existing newobject and makeslice contracts suffice.
  * All four allocation requests and the final return are still valid
    under the original permissions, with the same pointers and memory.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

variable {link typ ptr : Word} {desc : Array (BitVec 8)}

private theorem objectCall (req : ObjectCall (executeOnly p) old g link typ desc n s) :
    ObjectCall p old g link typ desc n s := by
  obtain ⟨pc, ra, sp, thread, arg, image, ex, data⟩ := req
  exact ⟨pc, ra, sp, thread, arg, image, ⟨ex.1, ex.2.mono (execute_within p).1⟩, data⟩

private theorem stackCall (req : StackCall (executeOnly p) old g link n s) :
    StackCall p old g link n s := by
  obtain ⟨pc, ra, sp, thread, arg, len, size, image, ex, data⟩ := req
  exact ⟨pc, ra, sp, thread, arg, len, size, image,
    ⟨ex.1, ex.2.mono (execute_within p).1⟩, data⟩

private theorem objectPath
    (via : ViaObject (executeOnly p) live respond old g link typ desc n ptr s t) :
    ViaObject p live respond old g link typ desc n ptr s t := by
  obtain ⟨call, back, prefixRun, req, reply, resume, result, alloc, suffixRun⟩ := via
  exact ⟨call, back, prefixRun.mono (execute_within p), objectCall req, reply, resume,
    result, alloc, suffixRun.mono (execute_within p)⟩

private theorem stackPath
    (via : ViaStack (executeOnly p) live respond old g link n ptr s t) :
    ViaStack p live respond old g link n ptr s t := by
  obtain ⟨call, back, prefixRun, req, reply, resume, result, alloc, suffixRun⟩ := via
  exact ⟨call, back, prefixRun.mono (execute_within p), stackCall req, reply, resume,
    result, alloc, suffixRun.mono (execute_within p)⟩

/-- The two constructors for the engine and script pair execute
under the original permissions as well. -/
theorem execute_pair
    (via : ViaPair (executeOnly p) live respond old vm pair r m s) :
    ViaPair p live respond old vm pair r m s := by
  obtain ⟨u, first, second⟩ := via
  exact ⟨u, objectPath first, objectPath second⟩

private theorem objects (runtime : ObjectRuntime p live respond s old g link typ desc n) :
    ObjectRuntime (executeOnly p) live respond s old g link typ desc n :=
  fun call trace req => runtime call (trace.mono (execute_within p)) (objectCall req)

private theorem stackRuntime (runtime : StackRuntime p live respond s old g link n) :
    StackRuntime (executeOnly p) live respond s old g link n :=
  fun call trace req => runtime call (trace.mono (execute_within p)) (stackCall req)

/-- Both existing object responses apply at the reached restricted calls. -/
theorem execute_objects (runtime : Objects p live respond old r m) :
    Objects (executeOnly p) live respond old r m :=
  ⟨objects runtime.1, fun _ _ via => objects (runtime.2 _ _ (objectPath via))⟩

/-- The actual object and primary stack pointers determine the
protected regions of both restricted stack allocation requests. -/
theorem execute_allocations (runtime : StackAllocations p live respond old r m) :
    StackAllocations (executeOnly p) live respond old r m := by
  intro vm pair u via
  obtain ⟨first, second⟩ := runtime vm pair u (execute_pair via)
  exact ⟨stackRuntime first, fun _ _ path => stackRuntime (second _ _ (stackPath path))⟩

/-- The restricted constructor path also returns the same engine under
the original permissions. This includes the final checked instruction. -/
theorem execute_returned
    (ret : Returned (executeOnly p) live respond old vm pair main alt r m script len cap s) :
    Returned p live respond old vm pair main alt r m script len cap s := by
  obtain ⟨before, ⟨u, v, pairRun, mainRun, altRun⟩, fetchRet, step, success⟩ := ret
  refine ⟨before, ⟨u, v, execute_pair pairRun, stackPath mainRun, stackPath altRun⟩,
    fetchRet, ?_, ?_⟩
  · obtain ⟨even, op, size, fetched, span, allowed, actual⟩ := step
    exact ⟨even, op, size, fetched, span.mono (execute_within p).1,
      allowed.mono (execute_within p), actual⟩
  obtain ⟨pc, top, thread, ptr, valid, ok, err, slots, backup, frame⟩ := success
  exact ⟨pc, top, thread, ptr, valid, ok, err, slots, backup, frame.engine, frame.array,
    frame.bytes, frame.unlocking, frame.locking, frame.pairSlot, frame.vmSlot,
    frame.saved, frame.kept⟩

/-- Each represented stack slot retains its slice and original readable bytes. -/
theorem execute_items
    (items : PushItems (executeOnly p) live m old main data n tokens heap) :
    PushItems p live m old main data n tokens heap := by
  intro i hi
  obtain ⟨header, payload, active⟩ := items i hi
  refine ⟨header, payload, ?_⟩
  intro pos
  have h := active pos
  exact ⟨h.access, h.backing, h.outside, h.limit, h.contents⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_pair
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_objects
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_allocations
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_returned
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_items

end BtcLean.Impl.ISA.RV64.SailCheck
