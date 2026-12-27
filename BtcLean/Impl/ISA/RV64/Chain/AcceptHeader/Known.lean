import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.AskLog
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Invalid
import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Regs

/-!
  # A known header in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `accept_known`: the function returns the entry of a header that the index has. It returns
    true only if the block has not failed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {cell a c log y : Word}
  {R : List (Word × Nat)} {d cost : Nat} {r u : Nat → Word} {m heap : Memory} {shows : Nat → Prop}

set_option maxRecDepth 65536 in
/-- The message for a known header that failed. -/
private theorem known_failed (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Regs cell c r u) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 490#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64)
        (Refused p lib H cell R (d + 20) r 3#64 m)) := by
  obtain ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have stack := site.stack
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have code' := now.frame.code.index .acceptBlockHeader
  ask_log now site cover all code' out2 stay
  have fresh := now.fresh site fresh stay
  have own := site.slot (.inr (.inl rfl))
  rv_run code'
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · exact reject_known (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
      ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact)
  rv_run code'
  refine leads_pause (known := fun out => Changes [spare r] out2 out ∧
    readLE out (r 2 - 520#64) 8 = 17#64 ∧ readLE out (r 2 - 512#64) 8 = 0x937950#64 ∧
    readLE out (r 2 - 504#64) 8 = 14#64 ∧ readLE out (r 2 - 496#64) 8 = 0x936ab0#64)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro heap3 ⟨stores, l1, l2, l3, l4⟩
  obtain ⟨_, now, stay⟩ := now.args site all stores
  have fresh := now.fresh site fresh stay
  rv_heap (now.hashText site cover all (by omega) (.inr rfl) (by simp)
    (a := r 2 - 216#64) (by region) (w11 := by rv_fact))
    with q3 out3 same3 keeps3 ⟨stay3, keep3, t, t1, small, next⟩
  have now := next same3
  have fresh := now.fresh site fresh stay3
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  refine leads_pause (known := fun out => Changes [spare r] out3 out ∧
    readLE out (r 2 - 544#64) 8 = 0x937950#64 ∧ readLE out (r 2 - 536#64) 8 = r 2 - 152#64)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro heap4 ⟨stores, k1, k2⟩
  obtain ⟨_, now, stay⟩ := now.args site all stores
  have fresh := now.fresh site fresh stay
  rv_heap (now.tellNamed site cover all (by omega) (.head _) small t1 ⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact⟩ (.inl (by rv_fact)) k1 k2) with q4 out4 same4 keeps4 ⟨next4, stay4⟩
  have now := next4 same4
  have fresh := now.fresh site fresh stay4
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rv_heap (now.drop (us := []) site cover all t1) with q5 out5 same5 keeps5 ⟨next5, stay5⟩
  have now := next5 same5
  have fresh := now.fresh site fresh stay5
  exact reject_known (now.less (e := d + 16) (by omega)) site cover all verdict fresh (by omega)
    ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩ (by rv_fact)

/-- The function returns true and has given the caller the entry `z`. Since the memory `m` at
the start only the ranges `R` and new blocks have changed. -/
def Accepted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (R : List (Word × Nat)) (d : Nat) (r : Nat → Word) (z : Word) (m : Memory)
    (v : Nat → Word) (heap : Memory) : Prop :=
  Leaving cell r v 1#64 ∧ Frame p lib cell r heap ∧ Frozen p m heap ∧ Since H [] R d m heap ∧
    (r 13 ≠ 0#64 → readLE heap (r 13) 8 = z)

set_option maxRecDepth 65536 in
/-- The status decides. -/
private theorem known_status (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Regs cell c r u) (mem : y ∈ I.nodes)
    (u19 : u 19 = y) (value : readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4)
    (given : r 13 ≠ 0#64 → readLE heap (r 13) 8 = y + 40#64) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 138#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) fun v out =>
        readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
            Accepted p lib H cell R (d + 20) r (y + 40#64) m v out ∨
          readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
            Refused p lib H cell R (d + 20) r 3#64 m v out) := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have own := site.index.status y mem
  have flags : ∀ v : Word, BitVec.signExtend 64 (v.setWidth 32) &&& 96#64 = v &&& 96#64 :=
    fun v => status_flags v (by decide)
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code'
  rw [flags]
  refine leads_branch (fun good => ?_) fun bad => ?_
  · rv_run code' 152
    refine reached (.inl ⟨good, ⟨by rv_fact, by rv_fact, by rv_keeps, by rv_fact⟩, now.frame,
      now.same, now.texts.step.less (by omega), given⟩)
  · refine (known_failed now site cover all verdict fresh few
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩).mono ?_
    rintro s ⟨pc, done⟩
    exact ⟨pc, .inr ⟨bad, done⟩⟩

set_option maxRecDepth 65536 in
/-- The function returns the entry of a known header, unless its block has failed. -/
theorem accept_known (now : Inside p lib H cell x R d [] r m heap)
    (site : Site p p lib H P genesis I x cell a c cost r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 12, 72) ∈ R) (place : r 13 ≠ 0#64 → (r 13, 8) ∈ R)
    (fresh : FreshState p H (r 12) heap)
    (few : d + 20 ≤ cost) (regs : Regs cell c r u) (mem : y ∈ I.nodes)
    (u19 : u 19 = y) (node : Copy m heap y y 200) :
    Leads p lib ⟨coreRV64AcceptBlockHeaderBase + 126#64, u, heap⟩
      (Reached (coreRV64AcceptBlockHeaderBase + 152#64) fun v out =>
        readLE m (y + 128#64) 4 &&& 96#64 = 0#64 ∧
            Accepted p lib H cell R (d + 20) r (y + 40#64) m v out ∨
          readLE m (y + 128#64) 4 &&& 96#64 ≠ 0#64 ∧
            Refused p lib H cell R (d + 20) r 3#64 m v out) := by
  have ⟨u2, u8, u9, u18, u21, u22, u23, u24, kept⟩ := regs
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := now.frame.host
  have own := site.index.status y mem
  have value : readLE heap (y + 128#64) 4 = readLE m (y + 128#64) 4 := by rv_fact
  have code' := now.frame.code.index .acceptBlockHeader
  rv_run code' 138
  refine leads_branch (fun none => ?_) fun some => ?_
  · exact known_status now site cover all verdict fresh few regs mem u19 value
      fun some => absurd none some
  · obtain ⟨own', _, _, _⟩ := site.place some
    have gap := (site.indexGap (y, 200) (I.table_part (by simp [tableParts, mem]))).2.2 some
    rv_run code' 138
    refine leads_pause (known := fun out => Changes [(r 13, 8)] heap out ∧
      readLE out (r 13) 8 = y + 40#64) ⟨by region, by rv_fact⟩ ?_
    rintro out ⟨stores, given⟩
    obtain ⟨_, now, stay⟩ := now.placed site some (place some) stores
    exact known_status now site cover all verdict (now.fresh site fresh stay) few
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩ mem (by rv_fact) (by rv_fact) fun _ => given

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
