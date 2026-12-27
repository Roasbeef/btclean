import BtcLean.Impl.ISA.RV64.Chain.BtcdPushOnly

/-!
  # btcd's search for the last push of a script on RV64

  Checked claims:
  * `leads_lastLoop`: the loop goes to the end of a script that only pushes data.
  * `leads_lastPush`: the function `finalOpcodeData` returns the data of the last push.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script last : List UInt8}

/-- The function returns the data of the last push in its first three registers. -/
def LastPush (d : Word) (script part last : List UInt8) (q : Nat → Word) : Prop :=
  ∃ data, pushOnlyLastData part last = some data ∧ PushSlice d script data (q 10) (q 11) (q 12)

set_option maxRecDepth 65536 in
/-- The loop stands at the offset `off`. The last push had the data `last`. -/
theorem leads_lastLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (state : TokenLoop G S u start (u 2 + 18446744073709551368#64)
      (u 2 + 18446744073709551496#64) 248 32 (G.deep + 104) d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551368#64) (thread' : r 27 = G.thread)
    (at10 : r 10 = u 2 + 18446744073709551496#64)
    (slice : PushSlice d script last (r 7) (r 6) (r 5)) (text : Text G S d script)
    (push : isPushOnly (script.drop off))
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x2d151a#64, r, m⟩ (Returned G ⟨btcdRV64ScriptLastPushBase, u, start⟩
      [(u 2 + 8#64, 32)] (2 * G.fee) fun q _ => LastPush d script (script.drop off) last q) := by
  induction n generalizing r m off last with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, frame, back, link, thread, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8
    (Btcd.RiscV.storeLE 8 m (u 2 + 18446744073709551400#64) (r 5))
    (u 2 + 18446744073709551392#64) (r 6)) (u 2 + 18446744073709551584#64) (r 7))
    (by region)).room
  go_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, stop⟩ |
    ⟨yes, op, tail, tok, rest, here, read, at', record, room, data⟩
  · simp only [BitVec.add_assoc, addLiterals] at stop
    match eq : script.drop off with
    | [] =>
      have zero := stop.mpr eq
      go_run
      go_return
      exact ⟨last, by rw [pushOnlyLastData], by tx_fact⟩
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
    have state : TokenLoop G S u start (u 2 + 18446744073709551368#64)
      (u 2 + 18446744073709551496#64) 248 32 (G.deep + 104) d cap script.length
      (off + tok.byteSize) heap :=
      ⟨refill now before room, frame, by simp only [readMemory], link, thread, at'⟩
    replace data : PushSlice d script tok.data (readLE heap (u 2 + 18446744073709551544#64) 8)
        (readLE heap (u 2 + 18446744073709551552#64) 8)
        (readLE heap (u 2 + 18446744073709551560#64) 8) := by
      simpa only [TokenData, BitVec.add_assoc, addLiterals] using data
    go_run 330
    exact ih jumps tokens code state (by tx_fact) (by tx_fact) (by tx_fact)
      data push.2 (by omega) (by omega)

set_option maxRecDepth 65536 in
/-- The version in X10 is zero. The script is a slice in the next three registers. -/
theorem leads_lastPush (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 352) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (version : r 10 = 0#64)
    (len : r 12 = BitVec.ofNat 64 script.length) (space : r 13 = BitVec.ofNat 64 cap)
    (text : Text G S (r 11) script) (push : isPushOnly script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64ScriptLastPushBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptLastPushBase, r, m⟩ [(r 2 + 8#64, 32)] (2 * G.fee) fun q _ =>
        LastPush (r 11) script script [] q) := by
  go_start 248
  by_cases any : script = []
  · subst any
    go_run
    go_return
    exact ⟨[], by rw [pushOnlyLastData], .nil⟩
  have count : 0 < script.length := List.length_pos_iff.mpr any
  go_run
  rw [ite_eq_right (count_ne_zero (by omega) (by omega))]
  go_run 330
  have same : LastPush (r 11) script script [] = LastPush (r 11) script (script.drop 0) [] := by
    rw [List.drop_zero]
  rw [same]
  refine leads_lastLoop (n := script.length + 1) (d := r 11) (cap := cap) rt lib table jumps
    tokens code ⟨by go_state, frame, by simp only [readMemory], link, thread, ?_⟩
    (by tx_fact) (by tx_fact) (by tx_fact) .nil text push small (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  rw [upper_half]
  simp only [BitVec.add_assoc, addLiterals, readMemory]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
