import BtcLean.Impl.ISA.RV64.Chain.BtcdPushOnly
import BtcLean.Impl.ISA.X86.Chain.BtcdScriptParses
import BtcLean.Impl.ISA.X86.Chain.TokenLoop

/-!
  # btcd's test whether a script only pushes data on x86-64

  Checked claims:
  * `leads_pushLoop`: the loop looks for an opcode above `OP_16` in the rest of the script.
  * `leads_pushOnly`: the function `IsPushOnlyScript` returns the answer of the consensus rules.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text)
open BtcLean.Impl.ISA.RV64.Chain (pushOnly_cons pushOnly_nil pushOnly_token refill token_fits)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script : List UInt8}
  {f f₀ : Flags} {fs : Word}

/-- The loop stands at the offset `off`. -/
theorem leads_pushLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 24)] [] (G.deep + 232) (2 * G.fee))
    (state : TokenLoop G S u start (u 4 + 18446744073709551504#64) (u 4 + 18446744073709551520#64)
      104 112 24 (G.deep + 120) d cap script.length off r m)
    (at2 : r 2 = u 4 + 18446744073709551520#64) (text : Text G.base S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x798f53#64, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptPushOnlyBase, u, f₀, start, fs⟩ [(u 4 + 8#64, 24)] (2 * G.fee)
        fun q _ => (q 0).setWidth 8 = if isPushOnly (script.drop off) then 1#8 else 0#8) := by
  induction n generalizing r f m off with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, tokens, code, mid, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  xgo_resume 104
  xgo_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551504#64)
    0x798f5b#64) (by region)).room
  xgo_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, stop⟩ | ⟨yes, op, tail, tok, rest, here, read, at', record, room, -⟩
  · xgo_run
    xgo_return
    simp only [BitVec.add_assoc, addLiterals] at stop
    match eq : script.drop off with
    | [] =>
      rw [ite_eq_left (stop.mpr eq), pushOnly_nil]
      rfl
    | op :: tail =>
      have none' := none op tail eq
      rw [pushOnly_cons, none', ite_eq_right fun zero => ?_]
      · rfl
      rw [stop, eq] at zero
      cases zero
  · have shown := table.first op
    have own : Within S.I (opcodeRecord op, 1) :=
      table.own.part (.trans (.head (by decide)) (opcodeRecord_part op))
    replace now := refill now before room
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
    xgo_run
    rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt low, here,
      pushOnly_token read]
    by_cases push : op.toNat ≤ 96
    · rw [ite_eq_left push, decide_eq_true push, Bool.true_and, ← behind]
      xgo_run 83
      exact ih ⟨now, tokens, code, by xgo_midway, at'⟩ (by xtx_fact) (by omega) (by omega)
    · rw [ite_eq_right push, decide_eq_false push, Bool.false_and]
      xgo_run
      xgo_return
      rfl

set_option maxRecDepth 65536 in
/-- The script is a slice in the first three registers. -/
theorem leads_pushOnly (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m)
    (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 232) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (len : r 3 = BitVec.ofNat 64 script.length) (space : r 1 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 0) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64ScriptPushOnlyBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptPushOnlyBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (2 * G.fee)
        fun q _ => (q 0).setWidth 8 = if isPushOnly script then 1#8 else 0#8) := by
  xgo_start 104
  xgo_run 83
  have same : isPushOnly script = isPushOnly (script.drop 0) := by rw [List.drop_zero]
  rw [same]
  refine leads_pushLoop (n := script.length + 1) (d := r 0) (cap := cap) rt lib table ready
    ⟨now.stores (by region), tokens, code, by xgo_midway, ?_⟩ (by xtx_fact) text small
    (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  decide

end BtcLean.Impl.ISA.X86.Chain
