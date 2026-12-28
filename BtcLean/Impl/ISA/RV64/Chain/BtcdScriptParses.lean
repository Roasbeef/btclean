import BtcLean.Impl.ISA.BlockImages.BtcdScriptRV64
import BtcLean.Impl.ISA.BlockRules.BtcdUnspendable
import BtcLean.Impl.ISA.RV64.Chain.BtcdTokenNext
import BtcLean.Impl.ISA.RV64.Chain.CountState

/-!
  # btcd's test whether an output can be spent on RV64

  Checked claims:
  * `leads_parseLoop`: the loop looks for a truncated push in the rest of the script.
  * `leads_scriptParses`: the function `checkScriptParses` returns no error exactly when
    each push of the script is complete.
  * `leads_unspendable`: the function `IsUnspendable` finds the outputs that btcd leaves out.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script : List UInt8}

/-- The function `checkScriptParses` runs for a caller with the registers `u` and the memory
`start`. The tokenizer has a script of `n` bytes at `d` and stands at `off`. -/
structure ParseState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (cap n off : Nat) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G S ⟨u 2, [(u 2 + 8#64, 32)], 2 * G.fee, start⟩
    (u 2 + 18446744073709551392#64) (G.deep + 104)
    [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 32)]
    [(u 2 + 18446744073709551392#64, 224), (u 2 + 8#64, 32)] [] (2 * G.fee) m
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551392#64, 224)
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551392#64) 8 = u 1
  /-- It is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread
  /-- The tokenizer. -/
  at_ : TokenizerAt m (u 2 + 18446744073709551504#64) d cap n off

/-- The upper half of a word. -/
theorem upper_half (m : Memory) (a : Word) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (readLE m a 8 >>> 32)) = readLE m (a + 4#64) 4 := by
  simp only [readLE, BitVec.add_assoc, BitVec.reduceAdd]
  bv_decide

set_option maxRecDepth 65536 in
/-- The loop stands at the offset `off`. -/
theorem leads_parseLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (state : ParseState G S u start d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551392#64) (thread' : r 27 = G.thread)
    (at10 : r 10 = u 2 + 18446744073709551504#64) (text : Text G S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x2d3e16#64, r, m⟩ (Returned G ⟨btcdRV64ScriptParsesBase, u, start⟩
      [(u 2 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 10 = 0#64 ↔ Spend.Parses (script.drop off)) := by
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
    rw [stop]
    match eq : script.drop off with
    | [] => simpa using Spend.parses_nil
    | op :: tail =>
      refine iff_of_false (List.cons_ne_nil _ _) fun ok => ?_
      obtain ⟨_, _, read, -⟩ := (Spend.parses_cons op tail).mp ok
      rw [none op tail eq] at read
      cases read
  · go_run 294
    have fits := token_fits here read
    have behind : script.drop (off + tok.byteSize) = rest := by
      rw [← List.drop_drop, here]
      exact ((Token.read_consumes read).2.2.1).symm
    have progress : rest.length < tail.length + 1 := Token.read_progress read
    have pos := congrArg List.length here
    rw [List.length_drop, List.length_cons] at pos
    have same : Spend.Parses (script.drop off) ↔ Spend.Parses rest := by
      rw [here, Spend.parses_cons, read]
      simp
    rw [same, ← behind]
    exact ih jumps tokens code
      ⟨refill now before room, frame, by simp only [readMemory], link, thread, at'⟩
      (by tx_fact) (by tx_fact) (by tx_fact) (by omega) (by omega)

set_option maxRecDepth 65536 in
/-- The version in X10 is zero. The script is a slice in the next three registers. -/
theorem leads_scriptParses (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 32)] [] (G.deep + 328) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 32)) (version : r 10 = 0#64)
    (len : r 12 = BitVec.ofNat 64 script.length) (space : r 13 = BitVec.ofNat 64 cap)
    (text : Text G S (r 11) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64ScriptParsesBase, r, m⟩ (Returned G ⟨btcdRV64ScriptParsesBase, r, m⟩
      [(r 2 + 8#64, 32)] (2 * G.fee) fun q _ => q 10 = 0#64 ↔ Spend.Parses script) := by
  go_start 224
  go_run 294
  have same : Spend.Parses script ↔ Spend.Parses (script.drop 0) := by rw [List.drop_zero]
  rw [same]
  refine leads_parseLoop (n := script.length + 1) (d := r 11) (cap := cap) rt lib table jumps
    tokens code ⟨by go_state, frame, by simp only [readMemory], link, thread, ?_⟩
    (by tx_fact) (by tx_fact) (by tx_fact) text small (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  rw [upper_half]
  simp only [BitVec.add_assoc, addLiterals, readMemory]
  rfl

/-- What `IsUnspendable` says about a script. -/
theorem leads_unspendable (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (tokens : Linked G.p BtcdSigOpsRV64.image m)
    (code : Linked G.p BtcdScriptRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] (G.deep + 368) (2 * G.fee))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (len : r 11 = BitVec.ofNat 64 script.length) (space : r 12 = BitVec.ofNat 64 cap)
    (text : Text G S (r 10) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdRV64ScriptUnspendableBase, r, m⟩
      (Returned G ⟨btcdRV64ScriptUnspendableBase, r, m⟩ [(r 2 + 8#64, 24)] (2 * G.fee) fun q _ =>
        q 10 = if leftOut script then 1#64 else 0#64) := by
  go_start 40
  have answer (q : Nat → Word) (h : q 10 = 0#64 ↔ Spend.Parses script)
      (first : script.head? ≠ some 0x6a) (few : script.length ≤ 10000) :
      (if 0 < (q 10).toNat then 1#64 else 0#64) = if leftOut script then 1#64 else 0#64 := by
    have : leftOut script ↔ 0 < (q 10).toNat := by
      unfold leftOut
      rw [Nat.pos_iff_ne_zero, Ne]
      rw [← BitVec.toNat_inj, BitVec.toNat_zero] at h
      rw [h]
      simp [first, few]
    simp only [this]
  match script with
  | [] =>
    go_run
    go_call leads_scriptParses rt lib table jumps tokens with q heap done
    go_run
    go_return
    exact answer q done (by simp) (Nat.zero_le _)
  | op :: tail =>
    have byte := text.byte
    have own' : Within S.I (r 10, 1) := text.own.part (.head (by simp))
    have shown' : Shown G.p.readable 1 (r 10, 1) := (text.left (xs := [op])).shown
    go_run
    rw [ite_eq_right (count_ne_zero (by omega) (by simp))]
    go_run
    by_cases stop : op = 0x6a
    · subst stop
      rw [ite_eq_left (by decide)]
      go_run
      go_return
      exact (ite_eq_left (.inl rfl)).symm
    rw [ite_eq_right fun eq => stop (UInt8.toNat_inj.mp (by
      have := congrArg BitVec.toNat eq
      rwa [toNat_small (by have := op.toNat_lt; omega)] at this))]
    go_run
    rw [toInt_small (by omega)]
    by_cases few : (op :: tail).length ≤ 10000
    · rw [ite_eq_left (by omega)]
      go_run
      go_call leads_scriptParses rt lib table jumps tokens with q heap done
      go_run
      go_return
      exact answer q done (by simpa using stop) few
    · rw [ite_eq_right (by omega)]
      go_run
      go_return
      exact (ite_eq_left (.inr (.inl (Nat.lt_of_not_le few)))).symm

end BtcLean.Impl.ISA.RV64.Chain
