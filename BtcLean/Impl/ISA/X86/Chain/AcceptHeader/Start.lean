import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Cover
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Regs
import BtcLean.Impl.ISA.X86.Chain.BlockHash
import BtcLean.Impl.ISA.X86.Chain.HeaderFind

/-!
  # The start of `AcceptBlockHeader` in Core on x86-64

  The function hashes the header, looks for the hash in the index and compares it with the
  hash of the first block.

  Checked claims:
  * `accept_start`: the function skips the checks only for the first block. For another header
    it has the result of the search in RDX.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain hiding Host leads_headerFind hasherImage
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log : Word}
  {r : Nat → Word} {m : Memory} {shows : Nat → Prop} {g : Flags}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem accept_start (site : Site p lib H P genesis I x fs a c r m)
    (cover : Cover p lib H shows log c) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase, r, g, m, fs⟩ fun s =>
      s.fsBase = fs ∧ Inside p H fs x [stackOf r] 0 [] r m s.mem ∧ Regs c r s.regs s.mem ∧
      s.regs 6 = a ∧ Found I.nodes I.name x.hash (s.regs 2) ∧
      (s.pc = coreAMD64AcceptBlockHeaderBase + 240#64 ∧ x.hash = genesis ∨
        s.pc = coreAMD64AcceptBlockHeaderBase + 158#64 ∧ x.hash ≠ genesis) := by
  obtain ⟨host, code, link, df, stack, top, stackTaken, r7, header, manager, first, firstValue,
    state, stateGap, place, index, indexGap, known, more, room⟩ := site
  have ⟨guard, guardFixed, keep, bytes, null⟩ := host
  have chain := manager.chain
  have code' := code.index .acceptBlockHeader
  x_run code'
  refine leads_pause (known := fun heap => Changes [(r 4 - 240#64, 240)] m heap ∧
    Frame p fs r m heap ∧ HeaderAt (user p) (r 6) x heap ∧
    readLE heap (r 4 - 192#64) 8 = r 2 ∧
    readLE heap (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 ∧
    readLE heap (r 4 - 240#64) 8 = 4207940#64) ⟨by region, ?_, header, ?_, ?_, ?_⟩ ?_
  · constructor <;> first | assumption | x_fact
  · x_fact
  · x_fact
    exact BitVec.eq_of_toNat_eq (by simp)
  · x_fact
  clear code' code
  rintro heap ⟨stores, saved, header, s2, s8, back⟩
  have same : Frozen (user p) m heap := changes_frozen stores (by simpa using by region)
  have ⟨code, _, _, _, _, _, _, _, _⟩ := saved
  have ⟨linked, _, _, hasher⟩ := code.checks
  x_call leads_blockHash host cover.index.sha (x := x) with q out changes result
  obtain ⟨_, spelled⟩ := result
  have s2 : readLE out (r 4 - 192#64) 8 = r 2 := by x_fact
  have s8 : readLE out (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 := by x_fact
  have saved := saved.copied host (changes_frozen changes (by simpa using ⟨by region, by region⟩))
    (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have all : Changes [stackOf r] m out :=
    (changes_parts stores (by simpa using by region)).trans (changes_parts changes (by
      simpa using ⟨by region, by region⟩))
  have hop (fin : Memory) (push : Changes [(r 4 - 240#64, 8)] out fin) :
      Frame p fs r m fin ∧ Changes [stackOf r] m fin ∧ Frozen (user p) m fin ∧
        readLE fin (r 4 - 192#64) 8 = r 2 ∧
        readLE fin (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 ∧
        Spells (r 4 - 168#64) x.hash.bytes fin := by
    have last := changes_frozen (p := user p) push (by simpa using by region)
    refine ⟨saved.copied host last (changes_copy push (by simpa using by region)),
      all.trans (changes_parts push (by simpa using by region)), same.trans last, by x_fact,
      by x_fact, spells_across ?_ push x.hash.length_val (clear_cons (by region) clear_nil)⟩
    rwa [show r 4 - 168#64 = r 4 + 18446744073709551448#64 by bv_omega]
  clear saved all same s2 s8 changes stores spelled linked hasher
  have code' := code.index .acceptBlockHeader
  x_run code'
  refine leads_pause (known := fun heap => Changes [(r 4 - 240#64, 8)] out heap ∧
    readLE heap (r 4 - 240#64) 8 = 4207951#64) ⟨by region, by x_fact⟩ ?_
  clear code' code
  rintro heap ⟨push, back⟩
  obtain ⟨saved, all, same, s2, s8, spelled⟩ := hop heap push
  clear hop push
  have ⟨code, _, _, _, _, _, _, _, _⟩ := saved
  have step : Since H [] _ 0 m heap := .changes all (by
    simpa using stackTaken.head 17448 (by decide))
  have index := index.since step same (fun zero => null zero.2) (by
    simpa using fun q mem => (indexGap q mem).1.mono (.head (by decide)))
  have tableGap (q : Word × Nat)
      (mem : q ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) : Apart (stackOf r) q :=
    (indexGap q (I.table_part mem)).1.mono (.head (by decide))
  have table := index.table
  have key : Spells (r 4 + 18446744073709551448#64) x.hash.bytes heap := by
    rwa [show r 4 - 168#64 = r 4 + 18446744073709551448#64 by bv_omega] at spelled
  have late : H.Owned heap (r 4 + 18446744073709551376#64 - 56#64) 56 :=
    taken_part (step.owned stackTaken) (by region)
  x_call (leads_headerFind host code.index (h := c + 2528#64) (b := I.array) (n := I.buckets)
    (ks := I.nodes) (name := I.name) (k := x.hash) (table := table)
    (gap := fun q mem => (tableGap q mem).mono (by x_side))
    (key := by simp only [↓readPut]; exact key)
    (stackTaken := by simp only [↓readPut]; exact late)) with q1 fin changes1 found
  have s2 : readLE fin (r 4 - 192#64) 8 = r 2 := by x_fact
  have s8 : readLE fin (r 4 - 200#64) 1 = ((r 8).setWidth 8).setWidth 64 := by x_fact
  have saved := saved.copied host (changes_frozen changes1 (by simpa using by region))
    (changes_copy changes1 (by simpa using by region))
  have spelled := spells_across spelled changes1 x.hash.length_val (clear_cons (by region) clear_nil)
  have all := all.trans (changes_parts changes1 (by simpa using by region))
  have ⟨chainShown, chainFixed⟩ := manager.link.user
  have ⟨firstShown, firstFixed⟩ := first.user
  have equal := hash_words spelled firstValue
  simp only [subLiteral, addLiterals, BitVec.add_assoc] at equal
  have now : Inside p H fs x [stackOf r] 0 [] r m fin :=
    .start saved same spelled (.changes all (by simpa using stackTaken.head 17448 (by decide)))
  have regs (u : Nat → Word) (u4 : u 4 = r 4 - 232#64) (u5 : u 5 = r 4 - 8#64) (u3 : u 3 = c)
      (u12 : u 12 = r 6) (u13 : u 13 = r 1) (u14 : u 14 = r 4 - 168#64)
      (u15 : u 15 = c + 2528#64) (df : Forward u) : Regs c r u fin :=
    ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩
  clear late key changes1
  have code' := code.index .acceptBlockHeader
  x_run code' 158 240
  refine leads_branch (fun one => ?_) fun no => ?_
  · have ⟨second, first⟩ := (pair_same ..).mp one
    x_run code' 158 240
    refine leads_branch (fun two => ?_) fun no => ?_
    · have ⟨fourth, third⟩ := (pair_same ..).mp two
      refine .done ⟨rfl, now, regs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_,
        .inl ⟨rfl, equal.mpr ⟨first, second, third, fourth⟩⟩⟩
      all_goals first | x_fact | exact found
    · refine .done ⟨rfl, now, regs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_,
        .inr ⟨rfl, fun all => no ((pair_same ..).mpr ?_)⟩⟩
      case refine_11 =>
        have ⟨_, _, third, fourth⟩ := equal.mp all
        exact ⟨fourth, third⟩
      all_goals first | x_fact | exact found
  · refine .done ⟨rfl, now, regs _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_,
      .inr ⟨rfl, fun all => no ((pair_same ..).mpr ?_)⟩⟩
    case refine_11 =>
      have ⟨first, second, _, _⟩ := equal.mp all
      exact ⟨second, first⟩
    all_goals first | x_fact | exact found

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
