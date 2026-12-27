import BtcLean.Impl.ISA.X86.Chain.BtcdPushOnly

/-!
  # btcd's search for the last push of a script on x86-64

  Checked claims:
  * `leads_lastLoop`: the loop goes to the end of a script that only pushes data.
  * `leads_lastPush`: the function `finalOpcodeData` returns the data of the last push.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Text count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (PushSlice TokenData pushOnly_cons pushOnly_token refill
  token_fits)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script last : List UInt8}
  {f f₀ : Flags} {fs : Word}

/-- The function returns the data of the last push in its first three registers. -/
def LastPush (d : Word) (script part last : List UInt8) (q : Nat → Word) : Prop :=
  ∃ data, pushOnlyLastData part last = some data ∧ PushSlice d script data (q 0) (q 3) (q 1)

set_option maxRecDepth 65536 in
/-- The loop stands at the offset `off`. The last push had the data `last`. -/
theorem leads_lastLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [] (G.deep + 376) (2 * G.fee))
    (state : TokenLoop G S u start (u 4 + 18446744073709551360#64) (u 4 + 18446744073709551488#64)
      248 256 32 (G.deep + 120) d cap script.length off r m)
    (at0 : r 0 = u 4 + 18446744073709551488#64)
    (slice : PushSlice d script last (r 3) (r 2) (r 1)) (text : Text G.base S d script)
    (push : isPushOnly (script.drop off))
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x7968fb#64, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptLastPushBase, u, f₀, start, fs⟩ [(u 4 + 8#64, 32)] (2 * G.fee)
        fun q _ => LastPush d script (script.drop off) last q) := by
  induction n generalizing r f m off last with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, tokens, code, mid, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  xgo_resume 248
  xgo_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
    (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551392#64) (r 1))
    (u 4 + 18446744073709551384#64) (r 2)) (u 4 + 18446744073709551576#64) (r 3))
    (u 4 + 18446744073709551360#64) 0x796912#64) (by region)).room
  xgo_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, stop⟩ |
    ⟨yes, op, tail, tok, rest, here, read, at', record, room, data⟩
  · simp only [BitVec.add_assoc, addLiterals] at stop
    match eq : script.drop off with
    | [] =>
      have zero := stop.mpr eq
      xgo_run
      xgo_return
      exact ⟨last, by rw [pushOnlyLastData], by xtx_fact⟩
    | op :: tail =>
      rw [eq, pushOnly_cons, none op tail eq] at push
      cases push
  · have fits := token_fits here read
    have behind : script.drop (off + tok.byteSize) = rest := by
      rw [← List.drop_drop, here]
      exact ((Token.read_consumes read).2.2.1).symm
    have progress : rest.length < tail.length + 1 := Token.read_progress read
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    rw [here, pushOnly_token read, Bool.and_eq_true, decide_eq_true_iff, ← behind] at push
    have turn : LastPush d script (script.drop off) last =
        LastPush d script (script.drop (off + tok.byteSize)) tok.data := by
      unfold LastPush
      rw [here, pushOnlyLastData_of_read_some read push.1, ← behind]
    rw [turn]
    replace now := refill now before room
    replace data : PushSlice d script tok.data (readLE heap (u 4 + 18446744073709551536#64) 8)
        (readLE heap (u 4 + 18446744073709551544#64) 8)
        (readLE heap (u 4 + 18446744073709551552#64) 8) := by
      simpa only [TokenData, BitVec.add_assoc, addLiterals] using data
    xgo_run 379
    exact ih ⟨now, tokens, code, by xgo_midway, at'⟩ (by xtx_fact) data push.2 (by omega) (by omega)

set_option maxRecDepth 65536 in
/-- The version in AX is zero. The script is a slice in the next three registers. -/
theorem leads_lastPush (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m)
    (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (G.deep + 376) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (version : r 0 = 0#64)
    (len : r 1 = BitVec.ofNat 64 script.length) (space : r 7 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 3) script) (push : isPushOnly script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64ScriptLastPushBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptLastPushBase, r, f, m, fs⟩ [(r 4 + 8#64, 32)] (2 * G.fee)
        fun q _ => LastPush (r 3) script script [] q) := by
  xgo_start 248
  by_cases any : script = []
  · subst any
    xgo_run
    xgo_return
    exact ⟨[], by rw [pushOnlyLastData], .nil⟩
  have count : 0 < script.length := List.length_pos_iff.mpr any
  xgo_run
  rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
  xgo_run 379
  have same : LastPush (r 3) script script [] = LastPush (r 3) script (script.drop 0) [] := by
    rw [List.drop_zero]
  rw [same]
  refine leads_lastLoop (n := script.length + 1) (d := r 3) (cap := cap) rt lib table ready
    ⟨now.stores (by region), tokens, code, by xgo_midway, ?_⟩ (by xtx_fact) .nil text push small
    (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  rw [RV64.Chain.upper_half]
  simp only [BitVec.add_assoc, addLiterals, readMemory]
  rfl

end BtcLean.Impl.ISA.X86.Chain
