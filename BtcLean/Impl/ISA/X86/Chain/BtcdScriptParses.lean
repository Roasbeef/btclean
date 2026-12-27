import BtcLean.Impl.ISA.BlockImages.BtcdScriptAMD64
import BtcLean.Impl.ISA.BlockRules.BtcdUnspendable
import BtcLean.Impl.ISA.RV64.Chain.BtcdScriptParses
import BtcLean.Impl.ISA.X86.Chain.BtcdTokenNext
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # btcd's test whether an output can be spent on x86-64

  Checked claims:
  * `leads_parseLoop`: the loop looks for a truncated push in the rest of the script.
  * `leads_scriptParses`: the function `checkScriptParses` returns no error exactly when
    each push of the script is complete.
  * `leads_unspendable`: the function `IsUnspendable` finds the outputs that btcd leaves out.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Text TokenizerAt count_ne_zero)
open BtcLean.Impl.ISA.RV64.Chain (refill token_fits)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off n : Nat} {script : List UInt8}
  {f f₀ : Flags} {fs : Word}

/-- The function `checkScriptParses` runs for a caller with the registers `u` and the memory
`start`. The tokenizer has a script of `n` bytes at `d` and stands at `off`. -/
structure ParseState (G : Program) (S : Given) (u : Nat → Word) (start : Memory) (d : Word)
    (cap n off : Nat) (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage of the function. -/
  now : Now G.base S ⟨u 4, [(u 4 + 8#64, 32)], 2 * G.fee, start⟩
    (u 4 + 18446744073709551384#64) (G.deep + 120)
    [(u 4 + 18446744073709551384#64, 232), (u 4 + 8#64, 32)]
    [(u 4 + 18446744073709551384#64, 232), (u 4 + 8#64, 32), (u 4, 8)] [] (2 * G.fee) m
  /-- The functions of the tokenizer are loaded. -/
  tokens : Linked G.p BtcdSigOpsAMD64.image m
  /-- This function is loaded. -/
  code : Linked G.p BtcdScriptAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 224 u start r m
  /-- The tokenizer. -/
  at_ : TokenizerAt m (u 4 + 18446744073709551496#64) d cap n off

set_option maxRecDepth 65536 in
/-- The loop stands at the offset `off`. -/
theorem leads_parseLoop (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [] (G.deep + 352) (2 * G.fee))
    (state : ParseState G S u start d cap script.length off r m)
    (at0 : r 0 = u 4 + 18446744073709551496#64) (text : Text G.base S d script)
    (small : script.length < 2 ^ 31) (inside : off ≤ script.length)
    (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) (bound : script.length - off < n) :
    Leads G.p G.lib ⟨0x796e83#64, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptParsesBase, u, f₀, start, fs⟩
      [(u 4 + 8#64, 32)] (2 * G.fee) fun q _ =>
        q 0 = 0#64 ↔ Spend.Parses (script.drop off)) := by
  induction n generalizing r f m off with
  | zero => omega
  | succ n ih => ?_
  obtain ⟨now, tokens, code, mid, ⟨ptr, len, space, off', err⟩⟩ := state
  simp only [BitVec.add_assoc, addLiterals] at len space off' err
  xgo_resume 224
  xgo_run
  have before := (now.stores (m' := Btcd.RiscV.storeLE 8 m (u 4 + 18446744073709551384#64)
    0x796e88#64) (by region)).room
  xgo_call leads_tokenNext rt lib table with q heap done
  · exact ⟨by simp only [readMemory], by simp only [readMemory], by simp only [readMemory],
      by simp only [readMemory], by simp only [readMemory]⟩
  rcases done with ⟨no, none, stop⟩ | ⟨yes, op, tail, tok, rest, here, read, at', record, room, -⟩
  · xgo_run
    xgo_return
    simp only [BitVec.add_assoc, addLiterals] at stop
    rw [stop]
    match eq : script.drop off with
    | [] => simpa using Spend.parses_nil
    | op :: tail =>
      refine iff_of_false (List.cons_ne_nil _ _) fun ok => ?_
      obtain ⟨_, _, read, -⟩ := (Spend.parses_cons op tail).mp ok
      rw [none op tail eq] at read
      cases read
  · replace now := refill now before room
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
    xgo_run 323
    exact ih ⟨now, tokens, code, by xgo_midway, at'⟩ (by xtx_fact) (by omega) (by omega)

set_option maxRecDepth 65536 in
/-- The version in AX is zero. The script is a slice in the next three registers. -/
theorem leads_scriptParses (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m)
    (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 32)] [] (G.deep + 352) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 32)) (version : r 0 = 0#64)
    (len : r 1 = BitVec.ofNat 64 script.length) (space : r 7 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 3) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64ScriptParsesBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptParsesBase, r, f, m, fs⟩
      [(r 4 + 8#64, 32)] (2 * G.fee) fun q _ => q 0 = 0#64 ↔ Spend.Parses script) := by
  xgo_start 224
  xgo_run 323
  have same : Spend.Parses script ↔ Spend.Parses (script.drop 0) := by rw [List.drop_zero]
  rw [same]
  refine leads_parseLoop (n := script.length + 1) (d := r 3) (cap := cap) rt lib table ready
    ⟨now.stores (by region), tokens, code, by xgo_midway, ?_⟩
    (by xtx_fact) text small (Nat.zero_le _) roomy big (by omega)
  constructor <;> simp only [BitVec.add_assoc, addLiterals, readMemory]
  rw [RV64.Chain.upper_half]
  simp only [BitVec.add_assoc, addLiterals, readMemory]
  rfl

/-- What `IsUnspendable` says about a script. -/
theorem leads_unspendable (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (tokens : Linked G.p BtcdSigOpsAMD64.image m)
    (code : Linked G.p BtcdScriptAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (G.deep + 400) (2 * G.fee))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (len : r 3 = BitVec.ofNat 64 script.length) (space : r 1 = BitVec.ofNat 64 cap)
    (text : Text G.base S (r 0) script)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63) :
    Leads G.p G.lib ⟨btcdAMD64ScriptUnspendableBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64ScriptUnspendableBase, r, f, m, fs⟩
      [(r 4 + 8#64, 24)] (2 * G.fee) fun q _ =>
        (q 0).setWidth 8 = if leftOut script then 1#8 else 0#8) := by
  xgo_start 40
  have answer (q : Nat → Word) (h : q 0 = 0#64 ↔ Spend.Parses script)
      (first : script.head? ≠ some 0x6a) (few : script.length ≤ 10000) :
      (blend 8 (q 0) (if q 0 = 0#64 then 0#8 else 1#8)).setWidth 8 =
        if leftOut script then 1#8 else 0#8 := by
    have : leftOut script ↔ ¬q 0 = 0#64 := by
      unfold leftOut
      rw [h]
      simp [first, few]
    rw [blend_read_8]
    simp only [this, ite_not]
  match script with
  | [] =>
    xgo_run
    xgo_call leads_scriptParses rt lib table tokens with q heap done
    xgo_run
    xgo_return
    exact answer q done (by simp) (Nat.zero_le _)
  | op :: tail =>
    have byte := text.byte
    have own' : Within S.I (r 0, 1) := text.own.part (.head (by simp))
    have shown' : Shown (reads G.p) 1 (r 0, 1) := (text.left (xs := [op])).shown
    xgo_run
    rw [ite_eq_right (count_ne_zero (by omega) (by simp))]
    xgo_run
    by_cases stop : op = 0x6a
    · subst stop
      rw [ite_eq_left (by decide)]
      xgo_run
      xgo_return
      exact (ite_eq_left (.inl rfl)).symm
    rw [ite_eq_right fun eq => stop (UInt8.toNat_inj.mp (by
      have := congrArg BitVec.toNat eq
      rwa [BitVec.toNat_setWidth, toNat_small (by have := op.toNat_lt; omega),
        Nat.mod_eq_of_lt op.toNat_lt] at this))]
    xgo_run
    rw [toInt_small (by omega)]
    by_cases few : (op :: tail).length ≤ 10000
    · rw [ite_eq_left (by omega)]
      xgo_run
      xgo_call leads_scriptParses rt lib table tokens with q heap done
      xgo_run
      xgo_return
      exact answer q done (by simpa using stop) few
    · rw [ite_eq_right (by omega)]
      xgo_run
      xgo_return
      exact (ite_eq_left (.inr (.inl (Nat.lt_of_not_le few)))).symm

end BtcLean.Impl.ISA.X86.Chain
