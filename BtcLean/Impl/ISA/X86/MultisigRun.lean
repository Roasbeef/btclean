import BtcLean.Impl.ISA.X86.MultisigFinish
import BtcLean.Impl.ISA.X86.MultisigLoop
import BtcLean.Impl.ISA.X86.MultisigOpen
import BtcLean.Impl.ISA.X86.MultisigTrim

/-!
  # btcd's x86-64 opcodeCheckMultiSig from its entry to its return

  The number of keys and signatures, their bytes, the script code, the
  transaction, the input and all addresses are arbitrary. The script is a
  legacy script or a version-zero witness program, so this covers bare scripts,
  P2SH and P2WSH. Contracts take the place of the Go runtime, the double hash
  and the two secp256k1 functions.

  Checked claims:
  * Every run returns. If the Script rule for OP_CHECKMULTISIG answers true or
    false, the opcode returns nil and the answer replaces the operands on the
    main stack. If the rule fails, the opcode returns an error.
  * Apart from the runtime only the length of the stack, the number of
    operations and the slot of the answer change.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext ScriptError findAndDelete pushEncoding)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item Call answerFrom Signs finalCode answerFrom_start
  parses_removed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (multisigAnswer multisigWalk)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp : Word}
  {depth index fee hashFee checkFee wireFee cost more : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start first : Memory}
  {answer : Except ScriptError Bool} {s t : State}

/-- What one call takes from the heap at most. -/
def multisigCost (H : GoHeap) (fee hashFee checkFee wireFee : Nat) (c : Call)
    (code : List UInt8) (start : Memory) : Nat :=
  H.charge (24 * c.keys.length) + H.charge (8 * c.sigs.length) + c.sigs.length * H.charge 32 +
    H.charge 24 + removalCost H code (c.sigs.reverse.map Item.bytes) +
    c.keys.length * passCost H fee hashFee checkFee wireFee c (finalCode c code).length start +
      H.charge 1

/-- The opcode has pushed its answer, or it has returned a script error. -/
def Answered (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start first : Memory) (answer : Except ScriptError Bool) (cost : Nat) (t : State) :
    Prop :=
  match answer with
  | .ok bit => Pushed p H I sp depth c start first bit cost t
  | .error _ => Failed p H I sp depth c start first cost t

/-- Every run from the first instruction returns with the answer of the Script
rule for OP_CHECKMULTISIG. The script code is the script after the last executed
OP_CODESEPARATOR, and it must parse, as btcd's engine checks before it runs a
script. The memory holds the spending transaction. -/
theorem Paused.run (h : Paused p H I sp depth c start first (c.below + c.items.length) c.ops 0
      [(592, 8, c.back)] s.mem)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (canonical : c.back.toNat < 2 ^ 47)
    (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm)
    (total : decode c.total.bytes = c.keys.length ∧ c.total.bytes.length ≤ 4)
    (need : decode c.need.bytes = c.sigs.length ∧ c.need.bytes.length ≤ 4)
    (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 8 + (600 + d) ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧
        ¬WitnessScriptCode.KeyHash (script.drop cur.sep))
    (parses : Spend.Parses (script.drop cur.sep))
    (cached : writerAssert.Cached p H first)
    (room : multisigCost H fee hashFee checkFee wireFee c (script.drop cur.sep) start ≤
      H.room first) :
    Served p lib (Answered p H I sp depth c start first
      (multisigAnswer flags ctx c.version (script.drop cur.sep) c.dummy.bytes
        (c.sigs.map Item.bytes) (c.keys.map Item.bytes))
      (multisigCost H fee hashFee checkFee wireFee c (script.drop cur.sep) start)) s := by
  have counts := env.counts.2
  have size := c.items_length
  unfold multisigCost at room ⊢
  rw [show c.below + c.items.length = c.below + (c.sigs.length + 2) + c.keys.length + 1 by omega]
    at h
  have top := env.operand c.item_total
  rw [show c.below + (c.sigs.length + c.keys.length + 2) =
    c.below + (c.sigs.length + 2) + c.keys.length by omega] at top
  refine (h.opened env.toBase needs env.counts.1 env.ops top total run at_ (by omega)).bind
    fun t ⟨keys, taking, apart⟩ => ?_
  refine Served.block (taking.finish env needs) fun t taken => ?_
  refine (taken.next (flags := flags) (left := c.below + (c.sigs.length + 1)) env.toBase needs
    env.counts (env.operand c.item_need) need apart (by omega)).bind fun t ⟨sigs, filing⟩ => ?_
  rw [show c.below + (c.sigs.length + 1) = c.below + 1 + c.sigs.length by omega] at filing
  refine (filing.finish env needs (by omega)).bind fun t ⟨recs, all, filed⟩ => ?_
  refine (filed.next all env needs canonical (by omega)).bind fun t popped => ?_
  by_cases bad : (flags.nullDummy && !c.dummy.bytes.isEmpty) = true
  · rw [ite_eq_left bad] at popped
    obtain ⟨err, fails⟩ : ∃ err, multisigAnswer flags ctx c.version (script.drop cur.sep)
        c.dummy.bytes (c.sigs.map Item.bytes) (c.keys.map Item.bytes) = .error err := by
      unfold multisigAnswer
      cases multisigWalk flags ctx c.version (script.drop cur.sep) (c.sigs.map Item.bytes)
        (c.keys.map Item.bytes) with
      | error err => exact ⟨err, rfl⟩
      | ok bit => exact ⟨_, ite_eq_left bad⟩
    rw [fails]
    exact .done (popped.weaken (by omega))
  rw [ite_eq_right bad] at popped
  have answer : multisigAnswer flags ctx c.version (script.drop cur.sep) c.dummy.bytes
      (c.sigs.map Item.bytes) (c.keys.map Item.bytes) =
        answerFrom c flags ctx script (finalCode c (script.drop cur.sep)) 0 0 := by
    rw [answerFrom_start counts]
    unfold multisigAnswer
    cases multisigWalk flags ctx c.version (script.drop cur.sep) (c.sigs.map Item.bytes)
      (c.keys.map Item.bytes) with
    | error err => rfl
    | ok bit => exact ite_eq_right bad
  rw [answer]
  refine (popped.trim env needs all (by omega)).bind fun t ⟨src, cap, trimmed⟩ => ?_
  have clean : Spend.Parses (finalCode c (script.drop cur.sep)) := by
    unfold finalCode BtcLean.Script.multisigScriptCode
    split
    · exact parses_removed parses fun x mem => by
        obtain ⟨sig, one, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
        exact (env.items sig (List.mem_cons_of_mem _ (List.mem_append_left _ one))).2.2.1
    exact parses
  refine Served.block (trimmed.next needs.code needs.user) fun t head => ?_
  refine (head.walk (ctx := ctx) env needs canonical all signs (fun kind => by
      have same : finalCode c (script.drop cur.sep) = script.drop cur.sep := by
        unfold finalCode Call.version
        rw [kind]
        rfl
      exact same ▸ segwit kind) clean cached (Nat.sub_zero _)
    (by dsimp only; omega)).bind fun t out => ?_
  rcases out with ⟨left, done, same⟩ | ⟨failed, err, same⟩
  · rw [same]
    exact (done.push env needs canonical (by dsimp only; omega)).mono fun u pushed =>
      pushed.weaken (by dsimp only; omega)
  rw [same]
  exact .done (failed.weaken (by dsimp only; omega))

end BtcLean.Impl.ISA.X86.Multisig
