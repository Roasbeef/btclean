import BtcLean.Impl.ISA.BlockImages.BtcdBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.BestCode
import BtcLean.Impl.ISA.RV64.Chain.BestGiven
import BtcLean.Impl.ISA.RV64.Chain.BestLibs
import BtcLean.Impl.ISA.RV64.Chain.HoldBarrier
import BtcLean.Impl.ISA.RV64.Chain.HoldFind
import BtcLean.Impl.ISA.RV64.Chain.HoldMark
import BtcLean.Impl.ISA.RV64.Chain.HoldMemory
import BtcLean.Impl.ISA.RV64.Chain.HoldSave
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.HoldUndo
import BtcLean.Impl.ISA.RV64.Chain.JoinParts
import BtcLean.Impl.ISA.RV64.Chain.JoinSlots

/-!
  # The part of btcd's maybeAcceptBlock that saves the block

  The function stores the block in the database. Then it looks for a node with the hash of the
  block. There is one if btcd has got the header before the block.

  Checked claims:
  * `leads_joinSave`: this part of the function. It has two results.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {n ms : List (Word × Nat)} {s : BestStore} {t g w p x back' z : Word}
  {l : List BlockHeader} {W : Word → Word} {c : CoinState} {depth d e k j T : Nat}
  {q : Nat → Word} {m : Memory} {B : BtcLean.Block} {f : List (BitVec 8) → Word}

set_option maxRecDepth 65536 in
/-- The function saves the block and looks for its node. -/
theorem leads_joinSave (libs : BestLibs G V C H.b g w) (given : BestGiven G V S H.b H.i H.v g w)
    (code : BestCode G C m) (parts : Linked G.p JoinPart.image m)
    (type : Constant S btcdRV64StoreClosureTypeBase btcdRV64StoreClosureType)
    (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (run : HoldRun G V C S H (joinFrame H) n s t l W c depth e q m)
    (slots : JoinSlots H.sp back' H.b x z m) (parent : readLE m (H.sp + 64#64) 8 = p)
    (frame : Owned G.p.readable G.p.writable 8 (H.sp, 136))
    (spill : Owned G.p.readable G.p.writable 8 (H.sp + 144#64, 24))
    (nodes : V.nodes H.base (S.data (H.i + 48#64)) ms f k) (own : Within S.I (H.i + 48#64, 8))
    (kept : ∀ r ∈ ms, r ∈ H.kept) (off : ∀ r ∈ ms, Off G r)
    (block : c.blocks x B j) (new : c.stored B.header.hash = none)
    (status : f (hashKey B.header.hash) ≠ 0#64 →
      (f (hashKey B.header.hash) + 112#64, 1) ∈ s.status ∧
        ∃ h l, ChainAt G S (f (hashKey B.header.hash)) (h :: l))
    (taken : LockAt m (H.b + 124#64) 1#64 0xc0000000#64 0#64) (fits : c.count + 2 * B.size ≤ T)
    (cheap : G.fee + 2 * C.cost T + V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x2dc030#64, q, m⟩ fun o =>
      LockAt o.mem (H.b + 124#64) 1#64 0xc0000000#64 0#64 ∧ JoinSlots H.sp back' H.b x z o.mem ∧
      ∃ cs i, i ≤ c.count + 2 * B.size ∧
        ((o.pc = 0x2dc0b2#64 ∧ f (hashKey B.header.hash) = 0#64 ∧
          readLE o.mem (H.sp + 64#64) 8 = p ∧
          HoldRun G V C S H (joinFrame H) n { s with coins := cs } t l W
            { c with stored := Function.update c.stored B.header.hash (some B), count := i } depth
            (e - (G.fee + 2 * C.cost T + V.total s.dirty.card)) o.regs o.mem) ∨
        o.pc = 0x2dc0ea#64 ∧ f (hashKey B.header.hash) ≠ 0#64 ∧
          o.regs 5 = f (hashKey B.header.hash) ∧ ∃ hs,
          HoldRun G V C S H (joinFrame H) n { s with
              coins := cs
              marks := hs
              dirty := insert (f (hashKey B.header.hash)) s.dirty } t l
            (withFlag W (f (hashKey B.header.hash)) 1#64)
            { c with stored := Function.update c.stored B.header.hash (some B), count := i } depth
            (e - (G.fee + 2 * C.cost T + V.total s.dirty.card)) o.regs o.mem) := by
  obtain ⟨rt, big, blocks, lib, coins, undo, save, works, complete, limit⟩ := id libs
  obtain ⟨types, switches, logs, list, element, closure, output, ⟨g₁, o₁, f₁, logger⟩, ⟨g', db⟩,
    site, store, update, first, cache, cache'⟩ := id given
  obtain ⟨best, jumps, locks, index, views, connects, starts, checks, coinCode⟩ := id code
  obtain ⟨back₀, chain₀, block₀, flags₀⟩ := slots
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := id site
  obtain ⟨shown₁, own₁, shown₂, own₂, method, even'⟩ := id update
  have type₁ : Within S.I (0x506ae0#64, 48) := type.own
  have size₁ : readLE S.start 0x506ae0#64 8 = 16#64 := type.read 0 8 16 (by decide)
  have flag := rt.flag
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).object rt lib coins ?_ deep 16 8 ?_ ?_ (by decide) rfl
    rfl ?_ ?_ with [q₁, heap] ⟨own₃, zeros⟩
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  hold_meet 0x2dc064 [5 ↦ x, 10] with q₂ heap
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  rw [even_target _ even']
  hold_call (run.scratch lib coins ?_ ?_ ?_).save lib coins save coinCode update deep' ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ block new ?_ (T := T) (by omega) (by omega) with [cs, k₁, q₃, heap] ⟨few, nil⟩
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).hash (B := B) (j := j) (T := T) lib coins undo coinCode
    deep' ?_ ?_ ?_ ?_ (by dsimp only; omega) (by omega) with [cs', k₂, q₄, heap]
      ⟨few', shown, lasting, away, bytes⟩
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).find (K := B.header.hash) lib coins index ?_ ?_ deep
    own nodes kept off ?_ ?_ ?_ ?_ ?_ ?_ with [q₅, heap] at_
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  have count : k₂ ≤ c.count + 2 * B.size := by omega
  go_run
  by_cases none : f (hashKey B.header.hash) = 0#64
  · rw [ite_eq_left none]
    exact .done ⟨taken, ⟨by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩, cs', k₂, count,
      .inl ⟨rfl, none, by simp only [readMemory], run.less (List.sublist_cons_self _ _)
        (fun r mem => ⟨r, .tail _ mem, .refl⟩) (by omega)⟩⟩
  obtain ⟨mine, h', l', chain⟩ := status none
  rw [ite_eq_right none]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).mark (b := 1#64) lib coins locks index ?_ ?_ deep ?_ ?_
    ?_ mine chain ?_ ?_ with [hs, W', q₆, heap] eq
  replace taken : LockAt heap (H.b + 124#64) 1#64 0xc0000000#64 0#64 := taken.same (by region)
  subst eq
  go_run
  exact .done ⟨taken, ⟨by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory], by simp only [readMemory]⟩, cs', k₂, count,
    .inr ⟨rfl, none, by go_side, hs, (run.scratch lib coins (by hold_side) (by hold_side)
      (by hold_side)).less (List.sublist_cons_self _ _) (fun r mem => ⟨r, .tail _ mem, .refl⟩)
        (by omega)⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
