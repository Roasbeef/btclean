import BtcLean.Impl.ISA.RV64.FetchAllBlocks
import BtcLean.Impl.ISA.RV64.ReadyFollow

/-!
  # The loop of btcd's fetchPrevOuts on RV64

  Each turn of the loop asks the fetcher for the output that the next input
  spends, and stores the answer in the table.

  Checked claims:
  * One turn fills the next entry of the table.
  * The loop fills the table for any number of inputs.
-/

namespace BtcLean.Impl.ISA.RV64.FetchAll

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.SigHashes (lined_word)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The code, the fetcher and the arguments of fetchPrevOuts. -/
structure Given (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (e fee most : Nat) (tx itab obj method : Word) (answer : OutPoint → Option TxOut)
    (outs : List TxOut) : Prop where
  /-- The code of the function. -/
  code : Linked p I start (fetch, btcdRV64FetchPrevOuts)
  /-- The write barrier is off. -/
  barrier : Span (fun x => p.readable x ∧ I x) btcdRV64Barrier 4 ∧
    readLE start btcdRV64Barrier 4 = 0
  /-- The transaction. -/
  whole : RV64.SigHashes.Tx p I start tx
  /-- There is a fetcher. -/
  some : itab ≠ 0 ∧ itab.toNat % 8 = 0
  /-- The method table names the method. -/
  slot : Span (fun x => p.readable x ∧ I x) (itab + 24) 8 ∧
    readLE start (itab + 24) 8 = method ∧ method &&& ~~~1 = method
  /-- The method serves the lookups. -/
  fetches : Fetches p lib H I start e fee most method obj answer
  /-- It finds the outputs. -/
  found : outs.map Option.some = (TxRead.body start tx).inputs.val.map (answer ·.prevout)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx itab obj q method : Word}
  {depth e fee most cost k : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {answer : OutPoint → Option TxOut} {outs : List TxOut}

/-- There is one output for each input. -/
theorem Given.size (h : Given p lib H I start e fee most tx itab obj method answer outs) :
    outs.length = TxRead.count start (tx + 8) := by
  have := congrArg List.length h.found
  rwa [List.length_map, List.length_map, TxRead.body_inputs] at this

/-- The fetcher finds the output that an input spends. -/
theorem Given.output (h : Given p lib H I start e fee most tx itab obj method answer outs)
    (lt : k < outs.length) :
    answer (pointAt start (TxRead.entry start (tx + 8) k)) = Option.some outs[k] := by
  have small : k < (TxRead.body start tx).inputs.val.length := by
    rw [TxRead.body_inputs, ← h.size]
    exact lt
  have one := List.getElem_of_eq h.found (i := k) (by rwa [List.length_map])
  rw [List.getElem_map, List.getElem_map] at one
  rw [one]
  have input : (TxRead.body start tx).inputs.val[k]'small =
      TxRead.input start (TxRead.entry start (tx + 8) k) := List.getElem_ofFn _
  exact congrArg (answer ·.prevout) input.symm

/-- The state at the test of the loop after `k` inputs. -/
def AtFetch (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link tx itab obj q : Word) (outs : List TxOut) (most cost k : Nat)
    (s : State) : Prop :=
  InFetch p H sp g depth I start first (fetch + 124)
    (loopFields link itab obj (readLE start (tx + 16) 8) q) cost s ∧
    LoopRegs q (readLE start (tx + 8) 8) (readLE start (tx + 16) 8) k s ∧
    GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first s.mem [(q, 8 * outs.length)] ∧
    SpentRows (Apart p H ⟨sp, depth, 176⟩ I first q (8 * outs.length) s.mem) s.mem q outs most k

/-- One turn of the loop. -/
theorem fetchTurn (given : Given p lib H I start e fee most tx itab obj method answer outs)
    (deep : e ≤ depth) (lined : q.toNat % 8 = 0)
    (at_ : AtFetch p H sp g depth I start first link tx itab obj q outs most cost k s)
    (lt : k < outs.length) (room : cost + fee ≤ H.room first) :
    Served p lib (AtFetch p H sp g depth I start first link tx itab obj q outs most (cost + fee)
      (k + 1)) s := by
  obtain ⟨h, regs, own, rows⟩ := at_
  have size := given.size
  have few := given.whole.inputs
  have count : (readLE start (tx + 16) 8).toNat = TxRead.count start (tx + 8) := by
    rw [TxRead.count, BitVec.add_assoc]
    rfl
  have object := (own _ (List.mem_singleton_self _)).1
  have record := given.whole.spans.input k (by omega)
  have point : Span (fun x => p.readable x ∧ I x) (TxRead.entry start (tx + 8) k) 36 :=
    ⟨by have := record.1; omega, fun i hi => record.2 i (by omega)⟩
  have entry := given.whole.spans.ins.field (8 * k) 8 (by omega)
  refine .block (fetchCopy (row := TxRead.entry start (tx + 8) k) (method := method) given.code
    h.restart regs (by omega) (by omega)
    ⟨⟨lined_word given.whole.lined.ins (by omega), entry.mono fun _ h => h.1⟩, fun m frame =>
      frame.read (entry.mono fun _ h => h.2)⟩ point
    (by have := given.whole.lined.input k (by omega); omega)
    ⟨⟨lined_word (k := 24) given.some.2 rfl, given.slot.1.mono fun _ h => h.1⟩, fun m frame =>
      (frame.read (given.slot.1.mono fun _ h => h.2)).trans given.slot.2.1⟩)
    fun t ⟨ht, t6, copied⟩ => ?_
  refine .block (fetchCall given.code ht t6 given.slot.2.2) fun t ⟨ht, t1, t10, again⟩ => ?_
  have bytes (j : Nat) (lt : j < 36) := (again j lt).trans (copied j lt)
  have frame := ht.locals.frame
  have used := h.locals.effect.grown.room
  have used' := ht.locals.effect.grown.room
  refine (given.fetches t outs[k] ⟨ht.pc, fun _ no => absurd no (Nat.not_lt_zero _),
    by rw [t1]; decide, by
      rw [ht.stack, ht.thread]
      exact frame.enter deep (by dsimp only; decide)⟩ t10 (by
    rw [ht.stack]
    exact (congrArg answer (pointAt_same (b := sp + word 8) bytes)).trans (given.output lt))
    (by omega)).run fun u ⟨back, record, effect⟩ => ?_
  have hu := ht.reply t1 back effect (of_decide_eq_true rfl) (by decide) (by decide)
  refine Served.block (fetchKeep given.code hu rfl (by omega) (by omega)
    ⟨⟨by decide, given.barrier.1.mono fun _ h => h.1⟩, fun m frame =>
      (frame.read (given.barrier.1.mono fun _ h => h.2)).trans given.barrier.2⟩)
    fun v ⟨hv, same, v10, v5, v7, v9⟩ => ?_
  -- The answer and the old entries since the start of the turn.
  have next := h.follow hv
  have after := next.locals.frame
  have object' : GoOwned p H ⟨sp, depth, 176⟩ I q (8 * outs.length) t.mem :=
    object.after ht.locals.effect.grown
  have grown := (h.follow ht).locals.effect.grown
  have one : OutputAt (Apart p H ⟨sp, depth, 176⟩ I first q (8 * outs.length) v.mem) v.mem
      (u.regs 10) outs[k] most := by
    rw [same] at after ⊢
    exact record.kept fun x mem => ⟨mem.apart frame after object' grown, rfl⟩
  have rows := rows_after rows h.locals.frame object hv.locals.effect
    (by change ∀ r ∈ fetchArea, r.1 + r.2 ≤ 176; decide)
  have own' : GoLocals.Fresh p H ⟨sp, depth, 176⟩ I first v.mem [(q, 8 * outs.length)] :=
    fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨object.after hv.locals.effect.grown, (own _ (List.mem_singleton_self _)).2⟩
  refine Served.block (fetchStore given.code next v10 v5 v7 v9 lined own' lt)
    fun w ⟨hw, regs, store⟩ => .done ⟨by simpa using hw, regs, fun r mem => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    obtain ⟨table, free⟩ := own' _ (List.mem_singleton_self _)
    refine ⟨table.after (cost := 0) ?_, free⟩
    rw [store]
    exact (table.own (C := writerAssert) (rs := [(q, 8 * outs.length)]) (List.mem_singleton_self _)
      (.store (List.mem_singleton_self _) (by dsimp only; omega) rfl _ _)).grown
  rw [store]
  exact rows_store rows (own' _ (List.mem_singleton_self _)).1 lt one

/-- From any turn the loop fills the rest of the table. -/
theorem fetchTurns {k cost : Nat} {s : State}
    (given : Given p lib H I start e fee most tx itab obj method answer outs) (deep : e ≤ depth)
    (lined : q.toNat % 8 = 0)
    (at_ : AtFetch p H sp g depth I start first link tx itab obj q outs most cost k s)
    (le : k ≤ outs.length) (room : cost + (outs.length - k) * fee ≤ H.room first) :
    Served p lib (AtFetch p H sp g depth I start first link tx itab obj q outs most
      (cost + (outs.length - k) * fee) outs.length) s := by
  by_cases lt : k < outs.length
  · have split : (outs.length - k) * fee = fee + (outs.length - (k + 1)) * fee := by
      rw [show outs.length - k = 1 + (outs.length - (k + 1)) by omega, Nat.add_mul, Nat.one_mul]
    rw [split, ← Nat.add_assoc] at room ⊢
    exact (fetchTurn given deep lined at_ lt (by omega)).bind fun t again =>
      fetchTurns given deep lined again lt room
  obtain rfl : k = outs.length := by omega
  rw [Nat.sub_self, Nat.zero_mul]
  exact .done at_
termination_by outs.length - k
decreasing_by omega

end BtcLean.Impl.ISA.RV64.FetchAll
