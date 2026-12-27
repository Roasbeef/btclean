import BtcLean.Impl.ISA.RV64.CoreStorage

/-!
  # Storage calls for a byte vector on RV64

  The checker keeps its signature copy in a vector. The vector code calls
  operator new and the sized delete.

  Checked claims:
  * operator new adds one block and the sized delete removes it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start : Memory} {cell sp back data : Word} {mine rs news : List (Word × Nat)}
  {k n depth size : Nat} {g : Nat → Word} {u : State} {post : State → Prop}

/-- operator new returns a new block. A large request uses up several units of
the room. -/
theorem createBlockLarge (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + units n)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → H.Keeps [callRange sp] u.mem v.mem →
      HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value (by unfold largeLimit at limit; omega)
  refine call.storage ses.cover (frame.room ses) fit even
    ⟨by rwa [count, value], by rwa [count, value], k,
      by rw [count, value]; exact work.room⟩ fun v site effect => ?_
  have effect : H.Grant [callRange sp] u.mem v.mem n (v.regs 10) := by
    simpa only [HeapService.effect, count, value, call.scratch, callRange] using effect
  exact next v site effect.nonzero effect.keeps (work.grant effect (frame.scratch (by omega)) pos)
    (trail.grant effect fun q mem => List.mem_singleton.mp mem ▸ scratch)

/-- operator new returns a new block. -/
theorem createBlock (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → H.Keeps [callRange sp] u.mem v.mem →
      HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u :=
  createBlockLarge ses frame fit call even (work.small limit) trail scratch count pos
    (limit.trans (by decide)) next

/-- The sized delete removes the block. -/
theorem destroyBlock (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.delete).base back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem ((data, n) :: mine) k) (short : n < 2 ^ 64)
    (trail : HeapTrail H rs start u.mem news) (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (old : ∃ r ∈ rs ++ news, Part (data, n) r)
    (block : u.regs 10 = data) (count : u.regs 11 = word n)
    (next : ∀ v, CallSite sp g back v → H.Keeps [(data, n), callRange sp] u.mem v.mem →
      HeapWork H S base v.mem mine k → HeapTrail H rs start v.mem news → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value short
  have live : H.block u.mem data n := work.live _ List.mem_cons_self
  refine call.storage ses.cover (frame.room ses) fit even
    (by simpa only [HeapService.needs, block, count, value] using live) fun v site effect => ?_
  have effect : H.Release [callRange sp] u.mem v.mem data n := by
    simpa only [HeapService.effect, block, count, value, call.scratch, callRange] using effect
  exact next v site effect.keeps (work.release effect (frame.scratch (by omega)))
    (trail.release effect (fun q mem => List.mem_singleton.mp mem ▸ scratch) old)

end BtcLean.Impl.ISA.RV64.CoreSpend
