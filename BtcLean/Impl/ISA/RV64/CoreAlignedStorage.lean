import BtcLean.Impl.ISA.RV64.CoreVectorStorage

/-!
  # Requests for aligned blocks on RV64

  A new block starts at a multiple of 16. A caller that stores words there
  needs this for the alignment of its accesses.

  Checked claims:
  * `createAligned`: operator new returns a new block with this alignment.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell sp back : Word} {g : Nat → Word} {u : State}
  {rs news mine : List (Word × Nat)} {k n depth size : Nat} {post : State → Prop}

/-- operator new returns a new aligned block. -/
theorem createAligned (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m (HeapService.new).base back u) (even : back.toNat % 2 = 0)
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 10 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp g back v → v.regs 10 ≠ 0 → (v.regs 10).toNat % 16 = 0 →
      H.Keeps [callRange sp] u.mem v.mem → HeapWork H S base v.mem ((v.regs 10, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 10, n) :: news) → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value (by unfold heapLimit at limit; omega)
  refine call.storage ses.cover (frame.room ses) fit even
    ⟨by rwa [count, value], by rwa [count, value], k, work.room⟩ fun v site effect => ?_
  have effect : H.Grant [callRange sp] u.mem v.mem n (v.regs 10) := by
    simpa only [HeapService.effect, count, value, call.scratch, callRange] using effect
  exact next v site effect.nonzero effect.aligned effect.keeps
    (work.grant effect (frame.scratch (by omega)) pos)
    (trail.grant effect fun q mem => List.mem_singleton.mp mem ▸ scratch)

end BtcLean.Impl.ISA.RV64.CoreSpend
