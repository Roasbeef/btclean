import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.RV64.Chain.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.HeaderFind
import BtcLean.Impl.ISA.RV64.Chain.MerkleScan

/-!
  # The start of `AcceptBlockHeader` in Core on RV64

  The function hashes the header, looks for the hash in the index and compares it with the
  hash of the first block.

  Checked claims:
  * `accept_start`: the function skips the checks only for the first block. For another header
    it has the result of the search in register 19.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log : Word}
  {cost : Nat} {r : Nat → Word} {m : Memory} {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem accept_start (site : Site p p lib H P genesis I x cell a c cost r m)
    (cover : Cover p lib H shows log c) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase, r, m⟩ fun s =>
      Inside p lib H cell x [stackOf r] 0 [] r m s.mem ∧ Regs cell c r s.regs ∧
      s.regs 26 = 4096#64 ∧ s.regs 20 = c + 2528#64 ∧ s.regs 25 = a ∧
      Found I.nodes I.name x.hash (s.regs 19) ∧
      (s.pc = coreRV64AcceptBlockHeaderBase + 208#64 ∧ x.hash = genesis ∨
        s.pc = coreRV64AcceptBlockHeaderBase + 122#64 ∧ x.hash ≠ genesis) := by
  obtain ⟨host, code, link, stack, stackTaken, r10, header, manager, first, firstValue, state,
    stateGap, place, index, indexGap, known, room⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.index .acceptBlockHeader
  have chain := manager.chain
  have ⟨chainShown, chainFixed⟩ := manager.link
  have headerFixed := header.object
  rv_run code'
  refine leads_pause (known := fun heap => Changes [(r 2 - 544#64, 544)] m heap ∧
    Frame p lib cell r heap ∧ HeaderAt p (r 11) x heap)
    ⟨by region, ?_, header⟩ ?_
  · constructor <;> first | assumption | rv_fact
  rintro heap ⟨stores, saved, header⟩
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have same : Frozen p m heap := changes_frozen stores (by simpa using by region)
  rv_call leads_blockHash host code.checks.header cover.index.sha code.checks.hasher (x := x)
    with q out changes result
  obtain ⟨_, spelled⟩ := result
  have spelled' : Spells (r 2 - 216#64) x.hash.bytes out := by
    rwa [show r 2 - 216#64 = r 2 + 18446744073709551400#64 by bv_omega]
  have saved := saved.copied (changes_frozen changes (by simpa using ⟨by region, by region⟩))
    (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have all : Changes [stackOf r] m out :=
    (changes_parts stores (by simpa using by region)).trans (changes_parts changes (by
      simpa using ⟨by region, by region⟩))
  have step : Since H [] _ 0 m out := .changes all (by simpa using stackTaken)
  have gap (q : Word × Nat) (mem : q ∈ I.parts c) : Apart (stackOf r) q := (indexGap q mem).1
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have index := index.since step same host.null (by simpa using gap)
  have code' := code.index .acceptBlockHeader
  rv_run code'
  have tableGap (q : Word × Nat)
      (mem : q ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) : Apart (stackOf r) q :=
    gap q (I.table_part mem)
  have table := index.table
  have next := Since.owned step stackTaken
  rv_call (leads_headerFind (h := c + 2528#64) (b := I.array) (n := I.buckets) (ks := I.nodes)
    (name := I.name) (k := x.hash) (cell := cell) host code.index cover.index.compare
    (table := table) (gap := fun q mem => (tableGap q mem).mono (by rv_side))
    (key := by simp only [↓readPut]; exact spelled)
    (stackTaken := taken_part next (by rv_side)) (r10 := by rv_fact; exact BitVec.add_comm ..))
    with q1 fin changes1 found
  have last := changes_frozen (p := p) changes1 (by simpa using by region)
  have saved := saved.copied last (changes_copy changes1 (by simpa using by region))
  have all := all.trans (changes_parts changes1 (by simpa using by region))
  have spelled1 : Spells (r 2 - 216#64) x.hash.bytes fin :=
    spells_across spelled' changes1 x.hash.length_val (clear_cons (by region) clear_nil)
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have code' := code.index .acceptBlockHeader
  rv_run code'
  have ⟨firstShown, firstFixed⟩ := first
  have spelled2 : Spells a genesis.bytes fin := by
    exact spells_across firstValue all genesis.length_val (clear_cons (by region) clear_nil)
  rv_call (leads_equalBytes (n := 32) (al := 1) (be := 1) cover.index.compare)
    with q2 e changes2 answer
  have equal := answer.1
  rw [show r 2 + 18446744073709551400#64 = r 2 - 216#64 by bv_omega,
    equal_hashes spelled1 spelled2] at equal
  have last := changes_frozen (p := p) changes2 (by simpa using by region)
  have saved := saved.copied last (changes_copy changes2 (by simpa using by region))
  have all := all.trans (changes_parts changes2 (by simpa using by region))
  have spelled3 : Spells (r 2 - 216#64) x.hash.bytes e :=
    spells_across spelled1 changes2 x.hash.length_val (clear_cons (by region) clear_nil)
  have ⟨host, code, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := saved
  have code' := code.index .acceptBlockHeader
  have now : Inside p lib H cell x [stackOf r] 0 [] r m e :=
    .start saved (by assumption) spelled3 (.changes all (by simpa using stackTaken))
  rv_run code' 122 208
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨now, ?_, ?_, ?_, ?_, ?_, .inl ⟨rfl, equal.mp yes⟩⟩
    · constructor
      case kept => dsimp only; rv_keeps
      all_goals rv_fact
    · rv_fact
    · rv_fact
      exact BitVec.add_comm ..
    · rv_fact
    · rv_fact
      exact found
  · refine .done ⟨now, ?_, ?_, ?_, ?_, ?_, .inr ⟨rfl, fun same => no (equal.mpr same)⟩⟩
    · constructor
      case kept => dsimp only; rv_keeps
      all_goals rv_fact
    · rv_fact
    · rv_fact
      exact BitVec.add_comm ..
    · rv_fact
    · rv_fact
      exact found

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
