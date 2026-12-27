import BtcLean.Impl.ISA.RV64.Chain.BtcdNextDirect
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextField
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextPlain

/-!
  # btcd's script tokenizer on RV64

  Checked claims:
  * `leads_tokenNext`: from its first instruction on, the function `ScriptTokenizer.Next`
    reads the token that the consensus rules read, or returns false if there is none.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {d : Word}
  {cap off : Nat} {script : List UInt8}

set_option hygiene false in
/-- The function has read the opcode. -/
local macro "next_entered" : tactic => `(tactic| (
    have entered : NextState G S r m d cap script.length off
        (Btcd.RiscV.storeLE 4
          (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (r 2 + 18446744073709551512#64) (r 1))
            (r 2 + 18446744073709551512#64) (r 1))
          (r 10 + 32#64)
          (BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m (r 10 + 32#64) 4)) + 1#64)) := by
      refine ⟨by go_state, frame, spill, cells, away, far, by simp only [readMemory], link,
        thread, ?_, ?_, ?_, ?_, ?_⟩
      iterate 5 simp only [readMemory]))

set_option maxRecDepth 65536 in
/-- The tokenizer at X10 stands at the offset `off` of the script. -/
theorem leads_tokenNext (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10, 88)] [] (G.deep + 104) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 88))
    (far : Apart (r 2 + 8#64, 8) (r 10, 88))
    (at_ : TokenizerAt m (r 10) d cap script.length off) (text : Text G S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64TokenNextBase, r, m⟩ (Returned G ⟨btcdRV64TokenNextBase, r, m⟩
      [(r 2 + 8#64, 8), (r 10, 88)] (2 * G.fee) (NextOut G m (r 10) d cap off script)) := by
  have start := at_
  obtain ⟨ptr, len, space, off', err⟩ := at_
  have barrier := rt.flag
  go_start 104
  go_run
  rw [narrow_ofNat, signed_small (by omega), narrow_ofNat, signed_small small,
    toInt_small (by omega), toInt_small (by omega)]
  match here : script.drop off with
  | [] =>
    have none := congrArg List.length here
    rw [List.length_drop, List.length_nil] at none
    rw [ite_eq_right (by omega)]
    go_run
    go_return
    refine .inl ⟨by tx_fact, fun op tail at' => ?_, iff_of_true ?_ here⟩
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
    have shown' : Shown G.p.readable 1 (d + BitVec.ofNat 64 off, 1) :=
      (near.left (xs := [op])).shown
    have own := table.own.part (opcodeRecord_part op)
    have shown : Shown G.p.readable 8 (opcodeRecord op, 32) := table.record op
    have width := table.width op
    have slot_shown := table.slot_shown
    have slot_own := table.slot_own
    have slot := table.slot
    have first : Shown G.p.readable 1 (0xa74aa0#64, 1) :=
      ⟨Nat.mod_one _, by simpa using table.shown.read.field 0 1 (by decide)⟩
    have record : 0xa74aa0#64 + BitVec.ofNat 64 op.toNat <<< 5 = opcodeRecord op := by
      rw [shift_left, Nat.mul_comm]
      rfl
    rw [← record] at own shown width
    rw [ite_eq_left (by omega)]
    go_run
    rw [narrow_ofNat, signed_small (by omega), toNat_small (by omega), toNat_small (by omega),
      ite_eq_right (by omega)]
    rcases kinds op with plain | ⟨some, short⟩ | kind | kind | kind
    · rw [width_plain plain] at width
      go_run 128 198
      next_entered
      exact leads_nextPlain rt lib jumps code entered (by tx_fact) (by tx_fact)
        (by refine .trans (by tx_fact) record) (by tx_fact) (by tx_fact) small here plain
    · rw [width_direct short] at width
      go_run 128 198
      rw [ite_eq_right (by
        rw [show 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
          ← BitVec.ofNat_add]
        intro zero
        have := congrArg BitVec.toNat zero
        rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at this
        omega)]
      next_entered
      exact leads_nextDirect rt lib table jumps code entered (by tx_fact) (by tx_fact)
        (by refine .trans (by tx_fact) record) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact) small roomy big here some short
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551615#64)
      go_run 128 198
      next_entered
      exact leads_nextField1 kind rt lib table jumps code entered (by tx_fact) (by tx_fact)
        (by refine .trans (by tx_fact) record) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact) text small roomy big here
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551614#64)
      go_run 128 198
      next_entered
      exact leads_nextField2 kind rt lib table jumps code entered (by tx_fact) (by tx_fact)
        (by refine .trans (by tx_fact) record) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact) text small roomy big here
    · replace width := width.trans (by rw [kind]; decide : _ = 18446744073709551612#64)
      go_run 128 198
      next_entered
      exact leads_nextField4 kind rt lib table jumps code entered (by tx_fact) (by tx_fact)
        (by refine .trans (by tx_fact) record) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
        (by tx_fact) (by tx_fact) text small roomy big here

end BtcLean.Impl.ISA.RV64.Chain
