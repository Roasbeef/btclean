import BtcLean.Impl.ISA.BlockRules.SigOpTests
import BtcLean.Impl.ISA.RV64.Chain.BtcdTokenNext
import BtcLean.Impl.ISA.RV64.Chain.CountState
import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeByte
import BtcLean.Script.SigOps.Count

/-!
  # btcd's count of the signature operations of a script on RV64

  Checked claims:
  * `leads_countLoop`: the loop adds the count of the rest of the script.
  * `leads_countScript`: the function `countSigOpsV0` returns the count of the consensus rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {accurate : Bool} {cap off c n : Nat} {script : List UInt8} {previous : UInt8}

set_option hygiene false in
/-- The loop goes on behind this opcode. -/
local macro "next_opcode" : tactic => `(tactic|
  exact again (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (.trans (congrArg (· &&& 255#64) (by tx_fact : _ = BitVec.ofNat 64 op.toNat)) (code_byte op))
    (by omega) (by omega))

set_option maxRecDepth 65536 in
/-- The loop has counted `c` operations and stands behind the opcode `previous`. -/
theorem leads_countLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (state : CountState G S u start d accurate cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551496#64) (thread' : r 27 = G.thread)
    (at5 : r 5 = u 2 + 18446744073709551528#64) (at6 : r 6 = BitVec.ofNat 64 c)
    (at7 : r 7 &&& 255#64 = BitVec.ofNat 64 previous.toNat)
    (text : Text G S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x2d133e#64, r, m⟩ (Returned G ⟨btcdRV64CountScriptBase, u, start⟩
      [(u 2 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 10 = BitVec.ofNat 64 (c + sigOpCountFrom accurate previous (script.drop off))) := by
  induction n generalizing r m off c previous with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, frame, args, away, back, link, thread, precise, ⟨ptr, len, space, off', err⟩⟩ :=
    state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 1
    (Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551520#64) (BitVec.ofNat 64 c))
    (u 2 + 18446744073709551519#64) (r 7)) (by region)).room
  go_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, -⟩ | ⟨yes, op, tail, tok, rest, here, read, at', record, room, -⟩
  · have zero : sigOpCountFrom accurate previous (script.drop off) = 0 := by
      match eq : script.drop off with
      | [] => rw [sigOpCountFrom]
      | op :: tail => exact sigOpCountFrom_of_read_none (none op tail eq)
    rw [zero]
    go_run
    go_return
    go_word
  · have shown := table.first op
    have own : Within S.I (opcodeRecord op, 1) :=
      table.own.part (.trans (.head (by decide)) (opcodeRecord_part op))
    have value := table.byte op
    have state : CountState G S u start d accurate cap script.length (off + tok.byteSize) heap :=
      ⟨refill now before room, frame, args, away, by simp only [readMemory], link, thread,
        by simp only [readMemory], at'⟩
    have flag := state.precise
    have fits := token_fits here read
    have behind : script.drop (off + tok.byteSize) = rest := by
      rw [← List.drop_drop, here]
      exact ((Token.read_consumes read).2.2.1).symm
    have progress : rest.length < tail.length + 1 := Token.read_progress read
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    rw [here, sigOpCountFrom_of_read_some read, ← behind, ← Nat.add_assoc]
    have again {c : Nat} {r : Nat → Word} := ih (c := c) (r := r) (previous := op) jumps code state
    go_run
    by_cases single : isCheckSigOpcode op = true
    · rw [ite_eq_right (by rw [single_test, single]; decide), adds_one single]
      go_run 126
      next_opcode
    rw [Bool.not_eq_true] at single
    rw [ite_eq_left ((single_test op).mpr single)]
    go_run
    by_cases multi : isCheckMultiSigOpcode op = true
    · rw [ite_eq_right (by rw [multi_test, multi]; decide)]
      cases accurate with
      | false =>
        rw [adds_most single multi (.inl rfl)]
        go_run 126
        next_opcode
      | true =>
        go_run
        rw [low_byte, at7]
        by_cases keys : 0x51 ≤ previous.toNat ∧ previous.toNat ≤ 0x60
        · rw [ite_eq_right ((keys_test previous).not.mpr (not_not_intro keys)),
            adds_keys single multi keys]
          go_run 126
          rw [keys_value previous keys, ← BitVec.ofNat_add, Nat.add_comm _ c]
          next_opcode
        · rw [ite_eq_left ((keys_test previous).mpr keys), adds_most single multi (.inr keys)]
          go_run 126
          next_opcode
    · rw [Bool.not_eq_true] at multi
      rw [ite_eq_left ((multi_test op).mpr multi), adds_none single multi,
        Nat.add_zero]
      go_run 126
      next_opcode

set_option maxRecDepth 65536 in
/-- The script is a slice in the first three registers. X13 says whether the keys of a
multisignature count by their number. -/
theorem leads_countScript (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 224) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32))
    (len : r 11 = BitVec.ofNat 64 script.length) (space : r 12 = BitVec.ofNat 64 cap)
    (precise : r 13 = if accurate then 1#64 else 0#64) (text : Text G S (r 10) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64CountScriptBase, r, m⟩ (Returned G ⟨btcdRV64CountScriptBase, r, m⟩
      [(r 2 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 10 = BitVec.ofNat 64 (sigOpCount accurate script)) := by
  go_start 120
  go_run 126
  have same : sigOpCount accurate script =
      0 + sigOpCountFrom accurate invalidOpcode (script.drop 0) := by
    rw [Nat.zero_add, List.drop_zero, sigOpCount]
  rw [same]
  refine leads_countLoop (n := script.length + 1) (d := r 10) (cap := cap) rt lib table jumps code
    ⟨by go_state, frame, args, away, by simp only [readMemory], link, thread, ?_, ?_⟩
    (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) ?_ text small (Nat.zero_le _) roomy big
    (by omega)
  · simp only [readMemory]
    cases accurate <;> rfl
  · constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
    rfl
  · exact .trans (congrArg (· &&& 255#64) (by tx_fact : _ = 18446744073709551615#64)) (by decide)

end BtcLean.Impl.ISA.RV64.Chain
