import BtcLean.Impl.ISA.MultisigFinalCode
import BtcLean.Impl.ISA.X86.MultisigRemove
import BtcLean.Impl.ISA.X86.MultisigScriptCode
import BtcLean.Impl.ISA.X86.MultisigTrimmed

/-!
  # The final script code of btcd's opcodeCheckMultiSig on x86-64

  Checked claims:
  * The opcode reaches the walk with the script code of the Script rule. A
    legacy script loses all signatures. The script of a version-zero witness
    program does not change.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Call Item finalCode)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {C : Word → Prop}
  {sp keys sigs : Word} {depth index cost fee hashFee checkFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {script code : List UInt8} {start first : Memory} {s : State}
  {recs : List Word}

/-- After the removal of the last signature the loop ends. -/
theorem Removing.trimmed
    (at_ : Removing p H I sp depth c flags start first keys sigs recs cost c.sigs.length code s)
    (linked : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p) :
    CheckedArrives p s fun u => ∃ src cap,
      Trimmed p H I sp depth c flags start first ⟨keys, sigs, recs, src, cap, code⟩ cost u := by
  obtain ⟨run, ⟨t0, t1⟩, ⟨src, cap, t2, t10, t9, coded⟩, paused, tables, young⟩ := at_
  have ex := linked.1
  have h := paused.begin
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 112 8 (word c.sigs.length), t1]
  refine ⟨h.get user 112 8 (by decide), ?_⟩
  rw [ite_eq_left (by simp)]
  exact ⟨by dsimp only; decide, _, .refl, src, cap,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨t0, rfl⟩, ⟨t2, t10, t9⟩,
      ⟨paused, tables, coded, young⟩⟩⟩

/-- The opcode reaches the walk with the final script code. -/
theorem Popped.trim
    (at_ : Popped p H I sp depth c flags start first keys sigs cost recs s)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C)
    (all : recs.length = c.sigs.length)
    (room : cost + removalCost H (script.drop cur.sep) (c.sigs.reverse.map Item.bytes) ≤
      H.room first) :
    Served p lib (fun u => ∃ src cap, Trimmed p H I sp depth c flags start first
      ⟨keys, sigs, recs, src, cap, finalCode c (script.drop cur.sep)⟩
      (cost + removalCost H (script.drop cur.sep) (c.sigs.reverse.map Item.bytes)) u) s := by
  refine Served.block (at_.load env needs) fun t ⟨⟨on, t0⟩, t2, t10, t9, walked⟩ => ?_
  have walked1 := walked.weaken (more := cost + removalCost H (script.drop cur.sep)
    (c.sigs.reverse.map Item.bytes)) (Nat.le_add_right _ _)
  unfold Onward at on
  unfold finalCode Call.version
  cases kind : c.witness with
  | true =>
    rw [kind] at on
    exact .done ⟨_, _, on.1, ⟨t0, on.2⟩, ⟨t2, t10, t9⟩, walked1⟩
  | false =>
    rw [kind] at on
    have removing : Removing p H I sp depth c flags start first keys sigs recs cost 0
        (script.drop cur.sep) t :=
      ⟨on.1, ⟨t0, on.2⟩, ⟨_, _, t2, t10, t9, walked.coded⟩, walked.paused, walked.tables,
        walked.young⟩
    refine (removing.finish (rest := c.sigs.reverse) env needs all rfl (Nat.zero_le _)
      room).bind fun u removed => ?_
    rw [List.map_reverse] at removed ⊢
    exact Served.block (removed.trimmed needs.code needs.user) fun _ done => .done done

end BtcLean.Impl.ISA.X86.Multisig
