import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.CoreStorage

/-!
  # Copies of byte ranges inside the signature check of RV64 Core

  Core's RV64 code moves bytes with memmove and memcpy. The destination
  belongs to the routine's own storage.

  Checked claims:
  * The bytes arrive, and only the destination and the stack below the
    call change.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m start heap : Memory} {cell sp back a d : Word} {mine rs news : List (Word × Nat)}
  {k n depth size : Nat} {g : Nat → Word} {u : State} {post : State → Prop} {s : HeapService}

/-- Equal bytes give equal slices. -/
theorem moved_argument (short : n < 2 ^ 64) (same : ∀ i < n, heap (d + word i) = m (a + word i)) :
    ShaReply.argument heap d (word n) = ShaReply.argument m a (word n) := by
  unfold ShaReply.argument
  congr 1
  funext j
  rw [same j (lt_of_lt_of_eq j.isLt (X86.Counts.value short))]

/-- memmove and memcpy fill part of the routine's storage. -/
theorem transfer (ses : Session p H lib S base cell) (frame : StackFrame S depth size sp)
    (fit : (18446744073709547520#64 + BitVec.ofNat 64 depth).toNat + 4096 ≤ depth + size)
    (call : Calling sp g m s.base back u) (even : back.toNat % 2 = 0)
    (kind : s = .move ∨ s = .copy ∧ Apart (d, n) (a, n))
    (work : HeapWork H S base u.mem mine k) (trail : HeapTrail H rs start u.mem news)
    (scratch : ∃ r ∈ rs, Part (callRange sp) r)
    (dst : u.regs 10 = d) (src : u.regs 11 = a) (count : u.regs 12 = word n) (short : n < 2 ^ 64)
    (read : Span p.readable a n) (gap : Apart (callRange sp) (a, n))
    (inside : ∃ q ∈ S :: mine, Part (d, n) q) (gap2 : Apart (callRange sp) (d, n))
    (covered : ∃ r ∈ rs ++ news, Part (d, n) r)
    (next : ∀ v, CallSite sp g back v → Changes [(d, n), callRange sp] u.mem v.mem →
      (∀ i < n, v.mem (d + word i) = u.mem (a + word i)) → v.regs 10 = d →
      HeapWork H S base v.mem mine k → HeapTrail H rs start v.mem news → Served p lib post v) :
    Served p lib post u := by
  have value : (word n).toNat = n := X86.Counts.value short
  have low : u.regs 2 - 4096 = sp + 18446744073709547520#64 := by
    rw [call.top]; exact callStack_eq sp
  have ready : Copying p u := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [count, value]
    · rwa [src]
    · rw [dst]; exact ses.writable work inside
    · rw [src, low]; exact gap.reads
    · rw [dst, low]; exact gap2.reads
  have needs : s.needs H u := by
    rcases kind with rfl | ⟨rfl, apart⟩
    · exact ready
    · refine ⟨ready, ?_⟩
      rw [count, value, dst, src]
      exact apart.reads
  refine call.storage ses.cover (frame.room ses) fit even needs fun v site effect => ?_
  have effect : Copied u v := by
    rcases kind with rfl | ⟨rfl, -⟩ <;> exact effect
  obtain ⟨keep, same, result⟩ := effect
  rw [count, value, dst, call.scratch] at keep
  rw [count, value, dst, src] at same
  have own := frame.scratch fit
  have parts : ∀ q ∈ [(d, n), callRange sp], ∃ b ∈ S :: mine, Part q b :=
    List.forall_mem_cons.mpr ⟨inside, fun q mem => ⟨S, List.mem_cons_self, own q mem⟩⟩
  refine next v site keep same (result.trans dst) (work.changes keep parts)
    (trail.changes keep (fun q mem => work.owned (parts q mem))
      (List.forall_mem_cons.mpr ⟨covered, fun q mem => ?_⟩))
  obtain ⟨r, own, part⟩ := scratch
  exact ⟨r, List.mem_append_left _ own, List.mem_singleton.mp mem ▸ part⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
