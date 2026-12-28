import BtcLean.Impl.ISA.BlockImages.BtcdScriptRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdScriptParses
import BtcLean.Impl.ISA.RV64.Chain.Go.OpcodeByte
import BtcLean.Impl.ISA.RV64.Chain.TokenLoop
import BtcLean.Script.SigOps.PayToScriptHash

/-!
  # btcd's test whether a script only pushes data on RV64

  Checked claims:
  * `leads_pushLoop`: the loop looks for an opcode above `OP_16` in the rest of the script.
  * `leads_pushOnly`: the function `IsPushOnlyScript` returns the answer of the consensus rules.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script : List UInt8}

/-- The empty script only pushes data. -/
theorem pushOnly_nil : isPushOnly [] = true := by rw [isPushOnly]

/-- The first token decides, and then the rest. -/
theorem pushOnly_cons (op : UInt8) (tail : List UInt8) :
    isPushOnly (op :: tail) =
      match Token.read op tail with
      | none => false
      | some (_, rest) => decide (op.toNat ≤ 0x60) && isPushOnly rest := by
  rw [isPushOnly]
  split <;> simp_all

/-- The rest behind a complete token. -/
theorem pushOnly_token {op : UInt8} {tail rest : List UInt8} {tok : Token}
    (read : Token.read op tail = some (tok, rest)) :
    isPushOnly (op :: tail) = (decide (op.toNat ≤ 0x60) && isPushOnly rest) := by
  rw [pushOnly_cons, read]

set_option maxRecDepth 65536 in
/-- The loop stands at the offset `off`. -/
theorem leads_pushLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (state : TokenLoop G S u start (u 2 + 18446744073709551512#64)
      (u 2 + 18446744073709551528#64) 104 24 (G.deep + 104) d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551512#64) (thread' : r 27 = G.thread)
    (at5 : r 5 = u 2 + 18446744073709551528#64) (text : Text G S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x2d3312#64, r, m⟩ (Returned G ⟨btcdRV64ScriptPushOnlyBase, u, start⟩
      [(u 2 + 8#64, 24)] (2 * G.fee) fun q _ =>
        q 10 = if isPushOnly (script.drop off) then 1#64 else 0#64) := by
  induction n generalizing r m off with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, frame, back, link, thread, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have before := now.room
  go_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, stop⟩ | ⟨yes, op, tail, tok, rest, here, read, at', record, room, -⟩
  · go_run
    go_return
    simp only [BitVec.add_assoc, addLiterals] at stop
    match eq : script.drop off with
    | [] =>
      rw [stop.mpr eq, pushOnly_nil]
      rfl
    | op :: tail =>
      have none' := none op tail eq
      rw [pushOnly_cons, none', ite_eq_right fun lt => ?_]
      · rfl
      have zero : readLE heap (u 2 + 18446744073709551600#64) 8 = 0#64 :=
        BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp lt)
      rw [stop, eq] at zero
      cases zero
  · have shown := table.first op
    have own : Within S.I (opcodeRecord op, 1) :=
      table.own.part (.trans (.head (by decide)) (opcodeRecord_part op))
    have value := table.byte op
    have fits := token_fits here read
    have behind : script.drop (off + tok.byteSize) = rest := by
      rw [← List.drop_drop, here]
      exact ((Token.read_consumes read).2.2.1).symm
    have progress : rest.length < tail.length + 1 := Token.read_progress read
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    have low := op.toNat_lt
    simp only [BitVec.add_assoc, addLiterals] at record
    go_run
    rw [toNat_small (by omega), here, pushOnly_token read]
    by_cases push : op.toNat ≤ 96
    · rw [ite_eq_left push, decide_eq_true push, Bool.true_and, ← behind]
      go_run 106
      exact ih jumps tokens code
        ⟨refill now before room, frame, by simp only [readMemory], link, thread, at'⟩
        (by tx_fact) (by tx_fact) (by tx_fact) (by omega) (by omega)
    · rw [ite_eq_right push, decide_eq_false push, Bool.false_and]
      go_run
      go_return
      rfl

set_option maxRecDepth 65536 in
/-- The script is a slice in the first three registers. -/
theorem leads_pushOnly (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] (G.deep + 208) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (len : r 11 = BitVec.ofNat 64 script.length) (space : r 12 = BitVec.ofNat 64 cap)
    (text : Text G S (r 10) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64ScriptPushOnlyBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptPushOnlyBase, r, m⟩ [(r 2 + 8#64, 24)] (2 * G.fee) fun q _ =>
        q 10 = if isPushOnly script then 1#64 else 0#64) := by
  go_start 104
  go_run 106
  have same : isPushOnly script = isPushOnly (script.drop 0) := by rw [List.drop_zero]
  rw [same]
  refine leads_pushLoop (n := script.length + 1) (d := r 10) (cap := cap) rt lib table jumps
    tokens code ⟨by go_state, frame, by simp only [readMemory], link, thread, ?_⟩
    (by tx_fact) (by tx_fact) (by tx_fact) text small (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
