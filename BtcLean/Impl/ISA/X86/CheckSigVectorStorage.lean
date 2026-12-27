import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CheckSigStorage

/-!
  # Storage calls for a byte vector

  The checker keeps its signature copy in a vector. The vector code calls
  operator new, memmove and the sized delete.

  Checked claims:
  * operator new adds one block and the sized delete removes it.
  * memmove copies into the routine's own storage and changes no other
    byte outside its stack.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs sp back data src : Word} {mine rs news : List (Word × Nat)}
  {k n depth size : Nat}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- operator new returns a new block. A large request uses up several units of
the room. -/
theorem createBlockLarge (ses : Session p H lib S base fs) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547512#64 + BitVec.ofNat 64 depth).toNat + 4104 ≤ depth + size)
    (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem mine (k + units n)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ largeLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      H.Keeps [callRange sp] u.mem v.mem →
      HeapWork H S base v.mem ((v.regs 0, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 0, n) :: news) → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := Counts.value (by unfold largeLimit at limit; omega)
  refine call.storage ses.cover (frame.room ses small) fit df user
    ⟨by rwa [count, value], by rwa [count, value], k,
      by rw [count, value]; exact work.room⟩ fun v site effect => ?_
  have effect : H.Grant [callRange sp] u.mem v.mem n (v.regs 0) := by
    simpa only [HeapService.effect, count, value, call.scratch, callRange] using effect
  exact next v site effect.nonzero effect.keeps (work.grant effect (frame.scratch (by omega)) pos)
    (trail.grant effect fun q mem => List.mem_singleton.mp mem ▸ scratch)

/-- operator new returns a new block. -/
theorem createBlock (ses : Session p H lib S base fs) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547512#64 + BitVec.ofNat 64 depth).toNat + 4104 ≤ depth + size)
    (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m (HeapService.new).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem mine (k + 1)) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (count : u.regs 7 = word n) (pos : 0 < n) (limit : n ≤ heapLimit)
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 ≠ 0 →
      H.Keeps [callRange sp] u.mem v.mem →
      HeapWork H S base v.mem ((v.regs 0, n) :: mine) k →
      HeapTrail H rs start v.mem ((v.regs 0, n) :: news) → Served p lib post v) :
    Served p lib post u :=
  createBlockLarge ses frame fit small call df user (work.small limit) trail scratch count pos
    (limit.trans (by decide)) next

/-- The sized delete removes the block. -/
theorem destroyBlock (ses : Session p H lib S base fs) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547512#64 + BitVec.ofNat 64 depth).toNat + 4104 ≤ depth + size)
    (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m (HeapService.delete).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem ((data, n) :: mine) k) (short : n < 2 ^ 64)
    (trail : HeapTrail H rs start u.mem news) (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (old : ∃ r ∈ rs ++ news, Part (data, n) r)
    (block : u.regs 7 = data) (count : u.regs 6 = word n)
    (next : ∀ v, CallSite sp fs g back v → H.Keeps [(data, n), callRange sp] u.mem v.mem →
      HeapWork H S base v.mem mine k → HeapTrail H rs start v.mem news → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := Counts.value short
  have live : H.block u.mem data n := work.live _ List.mem_cons_self
  refine call.storage ses.cover (frame.room ses small) fit df user
    (by simpa only [HeapService.needs, block, count, value] using live) fun v site effect => ?_
  have effect : H.Release [callRange sp] u.mem v.mem data n := by
    simpa only [HeapService.effect, block, count, value, call.scratch, callRange] using effect
  exact next v site effect.keeps (work.release effect (frame.scratch (by omega)))
    (trail.release effect (fun q mem => List.mem_singleton.mp mem ▸ scratch) old)

/-- memmove fills a range of the routine's own storage. -/
theorem copyBlock (ses : Session p H lib S base fs) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547512#64 + BitVec.ofNat 64 depth).toNat + 4104 ≤ depth + size)
    (small : depth + size < 2 ^ 47)
    (call : Calling sp fs g m (HeapService.move).base back u)
    (df : u.directionFlag = false) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem mine k) (short : n < 2 ^ 47)
    (dst : u.regs 7 = data) (from_ : u.regs 6 = src) (count : u.regs 2 = word n)
    (inside : ∃ q ∈ mine, Part (data, n) q) (read : UserSpan p.readable src n)
    (away : Apart S (src, n))
    (next : ∀ v, CallSite sp fs g back v → v.regs 0 = data →
      Changes [(data, n), callRange sp] u.mem v.mem →
      ShaReply.argument v.mem data (word n) = ShaReply.argument u.mem src (word n) →
      HeapWork H S base v.mem mine k → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := Counts.value (by omega)
  obtain ⟨q, own, part⟩ := inside
  have stack : Part (sp + 18446744073709547512#64, 4104) S := frame.slot _ _ fit
  have at_ : u.regs 4 - 4096 = sp + 18446744073709547512#64 := by
    rw [call.top, linkSlot_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  refine call.storage ses.cover (frame.room ses small) fit df user ?_ fun v site effect => ?_
  · simp only [HeapService.needs, count, value, dst, from_, at_]
    exact ⟨read, ses.writable work (r := (data, n)) ⟨q, List.mem_cons_of_mem _ own, part⟩ short,
      (away.mono stack).reads, (((work.away q own).mono part).symm.mono stack).reads⟩
  · obtain ⟨keep, bytes, result⟩ := effect
    rw [count, value, call.scratch, dst] at keep
    rw [count, value, dst, from_] at bytes
    refine next v site (result.trans dst) keep (slice_congr (by omega) bytes)
      (work.changes keep fun r mem => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨q, List.mem_cons_of_mem _ own, part⟩
    · exact ⟨S, List.mem_cons_self, frame.scratch (by omega) _ (by simp [callRange])⟩

end BtcLean.Impl.ISA.X86.CheckSig
