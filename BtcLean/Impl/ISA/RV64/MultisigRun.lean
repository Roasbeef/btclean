import BtcLean.Impl.ISA.RV64.MultisigBegin
import BtcLean.Impl.ISA.RV64.MultisigBetween
import BtcLean.Impl.ISA.RV64.MultisigExtra
import BtcLean.Impl.ISA.RV64.MultisigFinish
import BtcLean.Impl.ISA.RV64.MultisigLoop
import BtcLean.Impl.ISA.RV64.MultisigRemove
import BtcLean.Impl.ISA.RV64.MultisigStart
import BtcLean.Impl.ISA.RV64.MultisigTakeKeys
import BtcLean.Impl.ISA.RV64.MultisigTakeSigs
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls
import BtcLean.Impl.ISA.Spend.DeletionParses

/-!
  # btcd's RV64 opcodeCheckMultiSig from its entry to its return

  This joins the opcode with all its callees. The keys, the signatures, the
  extra item, the script and the position after the last executed
  OP_CODESEPARATOR are arbitrary, and so are the transaction, the input and
  all addresses. The script is a legacy script, so this covers bare multisig
  scripts, P2SH and every other legacy script with OP_CHECKMULTISIG.

  The two counts are valid: at most 20 keys, and at most as many signatures as
  keys. The instructions of the Go runtime, of the secp256k1 package and of
  the double hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode pushes what the Script rule for OP_CHECKMULTISIG says.
  * The opcode returns an error if and only if the Script rule fails.
  * Only the stack area, two words of the engine, the new top item and free
    heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script.ScriptNum (decode)
open BtcLean.Script (SpendContext ScriptError findAndDelete pushEncoding multisigScriptCode)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend (multisigAnswer multisigWalk)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {I : Word → Prop}
  {sp : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e fee : Nat}
  {flags : Script.Flags} {ctx : SpendContext} {script code : List UInt8} {start : Memory}
  {s : State}

/-- The script code after the removal of all signatures. -/
def finalCode (c : Call) (code : List UInt8) : List UInt8 :=
  multisigScriptCode .base code (c.sigs.map Item.bytes)

/-- What one call takes from the heap at most. -/
def multisigCost (H : GoHeap) (S V : Service) (c : Call) (code : List UInt8) (start : Memory) :
    Nat :=
  H.charge (24 * c.keys.length) + H.charge (8 * c.sigs.length) + c.sigs.length * H.charge 32 +
    H.charge 24 + removalCost H code (c.sigs.reverse.map Item.bytes) +
    c.keys.length * passCost H S V c (finalCode c code).length start + H.charge 1

/-- The opcode has pushed its answer, or it has returned a script error. -/
def Answered (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (answer : Except ScriptError Bool) (cost : Nat) (t : State) :
    Prop :=
  match answer with
  | .ok bit => Pushed p H I sp depth c start bit cost t
  | .error _ => Failed p H I sp depth c start cost t

/-- The walk of the opcode is the walk of the Script rule. The walk does not
read the script in its context. -/
theorem answerFrom_start (counts : c.sigs.length ≤ c.keys.length) :
    answerFrom c flags ctx script (finalCode c code) 0 0 =
      multisigWalk flags ctx .base code (c.sigs.map Item.bytes) (c.keys.map Item.bytes) := by
  unfold answerFrom multisigWalk finalCode
  rw [List.drop_zero, List.drop_zero, Spend.resume_enough (by simpa using counts), List.map_reverse,
    List.map_reverse]
  exact Spend.matchSignatures_script _ code _ _ _

/-- The script code parses after each removal. -/
theorem parses_removed (parses : Spend.Parses code) {rest : List (List UInt8)}
    (short : ∀ sig ∈ rest, sig.length ≤ 520) :
    Spend.Parses (rest.foldl (fun code sig => findAndDelete code (pushEncoding sig)) code) := by
  induction rest generalizing code with
  | nil => exact parses
  | cons sig rest ih =>
    exact ih (parses.deleted (short sig (.head _))) fun x mem => short x (.tail _ mem)

/-- A higher bound on the heap use. -/
theorem Pushed.raise {bit : Bool} {cost more : Nat} (h : Pushed p H I sp depth c start bit cost s)
    (le : cost ≤ more) : Pushed p H I sp depth c start bit more s := by
  obtain ⟨heap, ptr, paused, mem, item⟩ := h.pushed
  exact { h with pushed := ⟨heap, ptr, paused.raise le, mem, item⟩ }

/-- Every run from the entry of the opcode returns with the answer of the
Script rule for OP_CHECKMULTISIG. The script code is the script after the last
executed OP_CODESEPARATOR, and it must parse, as btcd's engine checks before it
runs a script. The memory holds the spending transaction. -/
theorem checkMultiSig_run
    (paused : Paused p H I sp depth c start (c.below + c.items.length) c.ops 0 [(600, c.outer)]
      s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
    (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm)
    (total : decode c.total.bytes = c.keys.length ∧ c.total.bytes.length ≤ 4)
    (need : decode c.need.bytes = c.sigs.length ∧ c.need.bytes.length ≤ 4)
    (signs : Signs ctx c index start) (parses : Spend.Parses (script.drop cur.sep))
    (room : multisigCost H S V c (script.drop cur.sep) start ≤ H.room start)
    (calls : OpCheckSig.Calls p lib H S V E e fee) (covers : Digest.Covers p H S e fee) :
    Served p lib (Answered p H I sp depth c start
      (multisigAnswer flags ctx .base (script.drop cur.sep) c.dummy.bytes (c.sigs.map Item.bytes)
        (c.keys.map Item.bytes)) (multisigCost H S V c (script.drop cur.sep) start)) s := by
  have counts := frame.counts.2
  unfold multisigCost at room ⊢
  refine (paused.begin env frame total pc back stack thread self (by omega) calls.tables).bind
    fun t ⟨keys, taking, apart⟩ => ?_
  change Served p lib _ _
  refine .block (taking.finish env frame) fun t taken => ?_
  refine (taken.next (flags := flags) env frame need apart (by omega) calls.tables).bind
    fun t ⟨sigs, filing⟩ => ?_
  change Served p lib _ _
  refine (filing.finish env frame calls.digest (by omega)).bind fun t ⟨recs, all, filed⟩ => ?_
  change Served p lib _ _
  refine (filed.next all env frame calls.boxes (by omega)).bind fun t popped => ?_
  change Served p lib _ _
  by_cases bad : (flags.nullDummy && !c.dummy.bytes.isEmpty) = true
  · rw [ite_eq_left bad] at popped
    obtain ⟨err, fails⟩ : ∃ err, multisigAnswer flags ctx .base (script.drop cur.sep)
        c.dummy.bytes (c.sigs.map Item.bytes) (c.keys.map Item.bytes) = .error err := by
      unfold multisigAnswer
      cases multisigWalk flags ctx .base (script.drop cur.sep) (c.sigs.map Item.bytes)
        (c.keys.map Item.bytes) with
      | error err => exact ⟨err, rfl⟩
      | ok bit => exact ⟨_, ite_eq_left bad⟩
    rw [fails]
    exact .done (popped.raise (by omega))
  rw [ite_eq_right bad] at popped
  have answer : multisigAnswer flags ctx .base (script.drop cur.sep) c.dummy.bytes
      (c.sigs.map Item.bytes) (c.keys.map Item.bytes) =
        answerFrom c flags ctx script (finalCode c (script.drop cur.sep)) 0 0 := by
    rw [answerFrom_start counts]
    unfold multisigAnswer
    cases multisigWalk flags ctx .base (script.drop cur.sep) (c.sigs.map Item.bytes)
      (c.keys.map Item.bytes) with
    | error err => rfl
    | ok bit => exact ite_eq_right bad
  rw [answer]
  refine .block (popped.load env frame) fun t removing => ?_
  have final : (c.sigs.reverse.map Item.bytes).foldl
      (fun code sig => findAndDelete code (pushEncoding sig)) (script.drop cur.sep) =
        finalCode c (script.drop cur.sep) := by
    rw [List.map_reverse]
    rfl
  have clean := parses_removed parses (rest := c.sigs.reverse.map Item.bytes) fun x mem => by
    obtain ⟨sig, one, rfl⟩ := List.mem_map.mp mem
    exact (env.items sig (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_reverse.mp one)))).2.2.1
  rw [final] at clean
  refine (removing.finish (rest := c.sigs.reverse) env frame all rfl (Nat.zero_le _) (by omega)
    calls.moves calls.slices).bind fun t removed => ?_
  change Served p lib _ _
  rw [final] at removed
  refine .block (removed.next env frame) fun t ⟨src, cap, head⟩ => ?_
  refine (head.walk (ctx := ctx) env frame all signs clean
    (Nat.sub_zero _) (by omega) calls.moves calls.slices calls.hash
    (Clone.copies calls.tables) (calls.hashes covers) calls.boxes calls.parses calls.verifies).bind
    fun t out => ?_
  change Served p lib _ _
  rcases out with ⟨left, done, same⟩ | ⟨failed, err, same⟩
  · rw [same]
    exact (done.push env frame (by omega) calls.digest).mono fun u pushed =>
      pushed.raise (by omega)
  rw [same]
  exact .done (failed.raise (by omega))

end BtcLean.Impl.ISA.RV64.Multisig
