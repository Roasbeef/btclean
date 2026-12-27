import BtcLean.Impl.ISA.X86.Chain.BtcdNextDirect
import BtcLean.Impl.ISA.X86.Chain.BtcdNextField
import BtcLean.Impl.ISA.X86.Chain.BtcdNextPlain

/-!
  # btcd's script tokenizer on x86-64

  Checked claims:
  * `leads_tokenNext`: from its first instruction on, the function `ScriptTokenizer.Next`
    reads the token that the consensus rules read, or returns false if there is none.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt Text)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {d fs : Word}
  {cap off : Nat} {script : List UInt8}

set_option hygiene false in
/-- The function has read the opcode. -/
local macro "next_entered" : tactic => `(tactic|
  exact ⟨now.stores (by region), code, by xgo_midway, by simp only [readMemory],
    by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
    by simp only [readMemory]⟩)

set_option hygiene false in
/-- The function goes on with a length field. -/
local macro "next_long " field:term:max : tactic => `(tactic|
  exact $field kind rt lib table ready spill cells (by next_entered) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (.trans (by xtx_fact) record) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (by simp only [readMemory]) text small roomy big
    here)

set_option maxRecDepth 65536 in
/-- The tokenizer at RAX stands at the offset `off` of the script. -/
theorem leads_tokenNext (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (code : Linked G.p BtcdSigOpsAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0, 88)] [] (G.deep + 120) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 88))
    (at_ : TokenizerAt m (r 0) d cap script.length off) (text : Text G.base S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64TokenNextBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TokenNextBase, r, f, m, fs⟩
        [(r 4 + 8#64, 8), (r 0, 88)] (2 * G.fee) (NextOut G m (r 0) d cap off script)) := by
  have start := at_
  obtain ⟨ptr, len, space, off', err⟩ := at_
  have barrier := rt.flag
  xgo_start 112
  xgo_run
  rw [narrow_ofNat, narrow_ofNat, toInt_small32 (by omega), toInt_small32 (by omega)]
  match here : script.drop off with
  | [] =>
    have none := congrArg List.length here
    rw [List.length_drop, List.length_nil] at none
    rw [ite_eq_right (by omega)]
    xgo_run
    xgo_return
    refine .inl ⟨by xtx_fact, fun op tail at' => ?_, iff_of_true ?_ here⟩
    · rw [here] at at'
      cases at'
    · simp only [readMemory]
  | op :: tail =>
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    have near := text.drop (n := off) (by omega)
    rw [here] at near
    have byte := near.byte
    have own' : Within S.I (d + BitVec.ofNat 64 off, 1) := near.own.part (.head (by simp))
    have shown' : Shown (reads G.p) 1 (d + BitVec.ofNat 64 off, 1) :=
      (near.left (xs := [op])).shown
    have own := table.own.part (opcodeRecord_part op)
    have shown : Shown (reads G.p) 8 (opcodeRecord op, 32) := table.record op
    have width := table.width op
    have slot_shown := table.slot_shown
    have slot_own := table.slot_own
    have slot := table.slot
    have first : Shown (reads G.p) 1 (0xfaeb20#64, 1) :=
      ⟨Nat.mod_one _, by simpa using table.shown.read.field 0 1 (by decide)⟩
    rw [ite_eq_left (by omega)]
    xgo_run
    have lt := op.toNat_lt
    have shifted : ((BitVec.ofNat 64 op.toNat).setWidth 8).setWidth 64 <<< 5 =
        BitVec.ofNat 64 (32 * op.toNat) := by
      rw [low_same (by omega) (by omega), shift_left]
      congr 1
      omega
    rw [opcodeRecord] at own shown
    simp only [opcodeRecord, BitVec.add_assoc, BitVec.reduceAdd] at width
    rw [low_same (by omega) (by omega), narrow_ofNat, signed_small (by omega),
      toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
    xgo_run 89
    rw [shifted]
    have record : 0xfaeb20#64 + BitVec.ofNat 64 (32 * op.toNat) = opcodeRecord op :=
      BitVec.add_comm _ _
    rcases kinds op with plain | ⟨some, short⟩ | kind | kind | kind
    · rw [width_plain plain] at width
      xgo_run 104
      exact leads_nextPlain rt ready cells (by next_entered) (by xtx_fact)
        (.trans (by xtx_fact) record) (by xtx_fact) small here plain
    · rw [width_direct short] at width
      have other : BitVec.ofNat 64 (op.toNat + 1) ≠ 1#64 := fun eq =>
        absurd ((ofNat_same (by omega) (by omega)).mp eq) (by omega)
      xgo_run
      rw [ite_eq_right other]
      xgo_run
      rw [toInt_small (by omega), ite_eq_right (by omega)]
      exact leads_nextDirect rt lib table ready spill cells (by next_entered) (by xtx_fact)
        (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (.trans (by xtx_fact) record)
        (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact) (by simp only [readMemory])
        small roomy big here some short
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551615#64)
      xgo_run 485
      next_long leads_nextField1
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551614#64)
      xgo_run 485
      next_long leads_nextField2
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551612#64)
      xgo_run 485
      next_long leads_nextField4

end BtcLean.Impl.ISA.X86.Chain
