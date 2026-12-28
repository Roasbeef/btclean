import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.Received.ReceivedCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The end of `ReceivedBlockTransactions` of Core on RV64

  After the loop body the function takes the next block from the queue. If the queue is empty, it
  destroys the queue, checks the stack canary and returns.

  Checked claims:
  * `leads_receivedReturn`: the function restores the saved registers and returns.
  * `leads_receivedEnd`: the function either starts to take the next block from the queue, or it
    returns the blocks of the empty queue.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {K : ChainPlace}
  {s : DequeShape} {q : List Word} {r u : Nat → Word} {m : Memory} {post : State → Prop} {c : Nat}

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` checks the stack canary, restores the registers from its frame and
returns. -/
theorem leads_receivedReturn (host : Host p lib cell m) (code : ChainCode p m)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 400#64, 400)) (u2 : u 2 = r 2 - 400#64)
    (u25 : u 25 = cell) (canary : readLE m (r 2 - 104#64) 8 = readLE m cell 8)
    (ra : readLE m (r 2 - 8#64) 8 = r 1) (s0 : readLE m (r 2 - 16#64) 8 = r 8)
    (s1 : readLE m (r 2 - 24#64) 8 = r 9) (s2 : readLE m (r 2 - 32#64) 8 = r 18)
    (s3 : readLE m (r 2 - 40#64) 8 = r 19) (s4 : readLE m (r 2 - 48#64) 8 = r 20)
    (s5 : readLE m (r 2 - 56#64) 8 = r 21) (s6 : readLE m (r 2 - 64#64) 8 = r 22)
    (s7 : readLE m (r 2 - 72#64) 8 = r 23) (s8 : readLE m (r 2 - 80#64) 8 = r 24)
    (s9 : readLE m (r 2 - 88#64) 8 = r 25) (s10 : readLE m (r 2 - 96#64) 8 = r 26)
    (kept : Keeps [3, 4, 27] u r)
    (next : ∀ v : Nat → Word, v 2 = r 2 → Keeps CoreSha.saved v r →
      Leads p lib ⟨r 1, v, m⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 838#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  rv_run code'
  rv_run code'
  rw [Symbolic.even_target _ link]
  refine next _ (by rv_fact) fun i inside => ?_
  have other : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 14 ∧ i ≠ 15 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd inside (by decide)
  by_cases restored : i ∈ [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at restored
    rcases restored with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rv_fact
  · have three : i = 3 ∨ i = 4 ∨ i = 27 := by
      simp only [CoreSha.saved, List.mem_cons, List.not_mem_nil, or_false] at inside restored
      omega
    rcases three with rfl | rfl | rfl <;> exact (by rv_keeps : Keeps [3, 4, 27] _ r) _ (by decide)

set_option maxRecDepth 65536 in
/-- If a block is left in the queue, `ReceivedBlockTransactions` stores the first one in its frame
and starts to take it from the queue. Otherwise it returns the blocks of the queue and continues
with its return. -/
theorem leads_receivedEnd (calls : ReceivedCalls p lib H K c) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560) (queue : DequeAt p H (u 2 + 184#64) s q m)
    (far : ∀ r ∈ (dequeParts (u 2 + 184#64) s).tail, Apart (u 2 - 4160#64, 4560) r)
    (u18 : u 18 = s.slot (s.offset + q.length)) (u23 : u 23 = u 2 + 184#64)
    (done : q = [] → ∀ (v : Nat → Word) (fin : Memory),
      Since H (dequeParts (u 2 + 184#64) s).tail [(u 2 - 4096#64, 4096)] 0 m fin →
      Frozen p m fin → Keeps [2, 3, 4, 9, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 838#64, v, fin⟩ post)
    (more : ∀ (x : Word) (rest : List Word), q = x :: rest →
      ∀ (v : Nat → Word) (fin : Memory), Changes [(u 2 + 48#64, 8)] m fin →
      readLE fin (u 2 + 48#64) 8 = x → Frozen p m fin → v 9 = x → v 10 = s.slot s.offset →
      v 15 = s.chunk 0 + 504#64 → Keeps [2, 3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 790#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 776#64, u, m⟩ post := by
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.chain .receivedBlock
  have object := queue.own _ (List.mem_cons_self : (u 2 + 184#64, 80) ∈ dequeParts _ s)
  have front : readLE m (u 2 + 200#64) 8 = s.slot s.offset := by
    have := queue.front
    rwa [BitVec.add_assoc] at this
  have last : readLE m (u 2 + 216#64) 8 = s.chunk 0 + 512#64 := by
    have := queue.frontLast
    rwa [BitVec.add_assoc] at this
  rv_run code'
  refine leads_branch (fun empty => ?_) fun waiting => ?_
  · have none : q = [] := queue.finished.mp empty
    have callee : Owned p.readable p.writable 16 (u 2 - 4096#64, 4096) := by region
    have low : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
    have header : Apart (u 2 - 4096#64, 4096) (u 2 + 184#64, 80) := by region
    rv_run code'
    refine leads_handed (calls.clears (d := u 2 + 184#64)
        ⟨by change (2938552#64 : Word).toNat % 2 = 0; decide, callee, used_part taken low⟩
        queue (deque_apart far low header) (by rv_fact))
      keep fun w heap w2 saves _ out same => ?_
    change Leads p lib ⟨2938552#64, w, heap⟩ post
    change Since H (dequeParts (u 2 + 184#64) s).tail [(u 2 - 4096#64, 4096)] 0 m heap at out
    have code' := (code.frozen same).chain .receivedBlock
    rv_run code' 838
    exact done none _ heap out same (by rv_keeps)
  · cases q with
    | nil => exact absurd (queue.finished.mpr rfl) waiting
    | cons x rest =>
      have count := queue.count
      have small := queue.small
      have first : s.slot s.offset = s.chunk 0 + BitVec.ofNat 64 (8 * s.offset) := by
        rw [DequeShape.slot, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
      have value : readLE m (s.slot s.offset) 8 = x := queue.items 0 x rfl
      have headChunk : s.chunk 0 ∈ s.chunks := chunk_mem (by omega)
      have chunkOwn := queue.own _ (chunk_part (d := u 2 + 184#64) headChunk)
      have slotOwn : Owned p.readable p.writable 8 (s.slot s.offset, 8) := by
        have slice := owned_slice chunkOwn (o := 8 * s.offset) (k := 8) (by omega)
        rw [← first] at slice
        refine ⟨⟨?_, slice.read⟩, slice.write⟩
        have aligned := chunkOwn.aligned
        rw [first]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at aligned ⊢
        omega
      rv_run code' 790
      have mine : Span p.writable (u 2 + 48#64) 8 := by region
      refine leads_pause (known := fun fin => Changes [(u 2 + 48#64, 8)] m fin ∧
        readLE fin (u 2 + 48#64) 8 = x) ⟨by region, by rv_fact⟩ ?_
      intro fin ⟨stores, stored⟩
      exact more x rest rfl _ fin stores stored
        (changes_frozen stores (List.forall_mem_singleton.mpr mine)) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_keeps)

end BtcLean.Impl.ISA.RV64.Chain
