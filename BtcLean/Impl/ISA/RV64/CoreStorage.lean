import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # Storage calls inside the signature check of RV64 Core

  Each routine reaches a storage function with a complete frame. These
  rules update the record of its storage together with the bound on its
  changes, so that a routine proof only names the values it passes.

  Checked claims:
  * A request returns with one more block and one request less.
  * Resizing replaces a block and a release removes one.
  * A move of zero bytes changes only the stack below the call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {cell sp back data dst : Word} {mine rs news os : List (Word × Nat)}
  {k n c depth size : Nat} {g : Nat → Word} {u : State} {post : State → Prop}
  {s : HeapService} {pc : Word}

/-- The stack range that a storage function may change. -/
def callRange (sp : Word) : Word × Nat := (sp + 18446744073709547520#64, 4096)

/-- The scratch range is part of the routine's stack. -/
theorem StackFrame.scratch (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size) :
    ∀ r ∈ [callRange sp], Part r S := by
  intro r mem
  obtain rfl := List.mem_singleton.mp mem
  exact frame.slot _ _ fit

/-- The call of a storage function from a frame. -/
private theorem invoke (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m s.base back u)
    (even : back.toNat % 2 = 0) (needs : s.needs H u)
    (next : ∀ v, CallSite sp g back v → s.effect H u v → Served p lib post v) :
    Served p lib post u :=
  call.storage ses.cover (frame.room ses) fit even needs next

/-- malloc returns a new block. A large request uses up several units of the
room. -/
theorem requestLarge (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.malloc).base back u)
    (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + units n)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp g back v → H.Grant [callRange sp] u.mem v.mem n (v.regs 10) →
      HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value (by unfold largeLimit at limit; omega)
  refine invoke ses frame fit call even
    ⟨by rwa [count, value], by rwa [count, value], k,
      by rw [count, value]; exact work.room⟩ fun v site effect => ?_
  have effect : H.Grant [callRange sp] u.mem v.mem n (v.regs 10) := by
    simpa only [HeapService.effect, count, value, call.scratch, callRange] using effect
  exact next v site effect (work.grant effect (frame.scratch (by omega)) pos)
    (trail.grant effect fun q mem => List.mem_singleton.mp mem ▸ scratch)

/-- malloc returns a new block. -/
theorem request (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.malloc).base back u)
    (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v → H.Grant [callRange sp] u.mem v.mem n (v.regs 10) →
      HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u :=
  requestLarge ses frame fit call even (work.small limit) trail scratch count pos
    (limit.trans (by decide)) next

/-- realloc replaces a block. -/
theorem resize (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.realloc).base back u)
    (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem ((data, c) :: mine) (k + 1))
    (trail : HeapTrail H rs start u.mem news) (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (old : ∃ r ∈ rs ++ news, Part (data, c) r) (block : u.regs 10 = data)
    (count : u.regs 11 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v →
      H.Regrant [callRange sp] u.mem v.mem data c n (v.regs 10) →
      HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value (by unfold heapLimit at limit; omega)
  have live : H.block u.mem data c := work.live _ List.mem_cons_self
  refine invoke ses frame fit call even ⟨by rwa [count, value], by rwa [count, value],
    ⟨k, work.room⟩, c, block ▸ live⟩ fun v site effect => ?_
  have effect : H.Regrant [callRange sp] u.mem v.mem data c n (v.regs 10) := by
    have := effect c (block ▸ live)
    simpa only [count, value, block, call.scratch, callRange] using this
  exact next v site effect (work.regrant effect (frame.scratch (by omega)) pos)
    (trail.regrant effect (fun q mem => List.mem_singleton.mp mem ▸ scratch) old)

/-- free removes a block. -/
theorem giveBack (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.free).base back u)
    (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem ((data, c) :: mine) k)
    (trail : HeapTrail H rs start u.mem news) (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (old : ∃ r ∈ rs ++ news, Part (data, c) r) (block : u.regs 10 = data)
    (next : ∀ v, CallSite sp g back v → H.Release [callRange sp] u.mem v.mem data c →
      HeapWork H S base v.mem mine k → HeapTrail H rs start v.mem news → Served p lib post v) :
    Served p lib post u := by
  have live : H.block u.mem data c := work.live _ List.mem_cons_self
  refine invoke ses frame fit call even ⟨c, block ▸ live⟩ fun v site effect => ?_
  have effect : H.Release [callRange sp] u.mem v.mem data c := by
    have := effect c (block ▸ live)
    simpa only [block, call.scratch, callRange] using this
  exact next v site effect (work.release effect (frame.scratch (by omega)))
    (trail.release effect (fun q mem => List.mem_singleton.mp mem ▸ scratch) old)

/-- memmove with the count zero returns the destination. -/
theorem slide (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.move).base back u)
    (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine k) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r) (count : u.regs 12 = 0)
    (next : ∀ v, CallSite sp g back v → Changes [callRange sp] u.mem v.mem →
      v.regs 10 = u.regs 10 → HeapWork H S base v.mem mine k → HeapTrail H rs start v.mem news →
      Served p lib post v) :
    Served p lib post u := by
  have none : (u.regs 12).toNat = 0 := by rw [count]; rfl
  refine invoke ses frame fit call even ?_ fun v site effect => ?_
  · simp only [HeapService.needs, Copying, none]
    exact ⟨⟨(u.regs 11).isLt.le, by simp⟩, ⟨(u.regs 10).isLt.le, by simp⟩, by simp [DisjointRead],
      by simp [DisjointRead]⟩
  · obtain ⟨keep, -, result⟩ := effect
    rw [none, call.scratch] at keep
    have keep : Changes [callRange sp] u.mem v.mem := fun x gap => keep x
      (List.forall_mem_cons.mpr ⟨Nat.zero_le _, gap⟩)
    have inside := frame.scratch (by omega)
    exact next v site keep result (work.changes keep fun q mem =>
      ⟨S, List.mem_cons_self, inside q mem⟩) (trail.changes keep
        (fun q mem => work.owned ⟨S, List.mem_cons_self, inside q mem⟩) fun q mem => by
          obtain ⟨r, own, part⟩ := scratch
          exact ⟨r, List.mem_append_left _ own, List.mem_singleton.mp mem ▸ part⟩)

end BtcLean.Impl.ISA.RV64.CoreSpend
