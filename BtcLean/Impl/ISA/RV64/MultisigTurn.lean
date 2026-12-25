import BtcLean.Impl.ISA.MultisigCall
import BtcLean.Impl.ISA.Spend.MultisigPass

/-!
  # The key and the signature of one pass of btcd's opcodeCheckMultiSig

  After `j` keys and `i` matched signatures the walk compares key `j` with
  signature `i`, both counted from the top of the stack.

  Checked claims:
  * The rest of the Script rule's walk starts with this pair.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext ScriptError)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)

/-- The pair of one pass and the record of the signature. -/
structure Turn (c : Call) (recs : List Word) (i j : Nat) (rec : Word) (key sig : Item) :
    Prop where
  /-- The record. -/
  record : recs[i]? = some rec
  /-- The signature. -/
  sig : c.sigs.reverse[i]? = some sig
  /-- The key. -/
  key : c.keys.reverse[j]? = some key
  /-- There are at least as many keys as signatures left. -/
  enough : c.sigs.length - i ≤ c.keys.length - j

/-- What the walk of the Script rule gives after `j` keys and `i` matched
signatures. -/
def answerFrom (c : Call) (flags : Script.Flags) (ctx : SpendContext) (script code : List UInt8)
    (i j : Nat) : Except ScriptError Bool :=
  Spend.resume (Spend.walkContext flags ctx script) code ((c.sigs.reverse.drop i).map Item.bytes)
    ((c.keys.reverse.drop j).map Item.bytes)

variable {c : Call} {recs : List Word} {i j : Nat} {rec : Word} {key sig : Item}
  {flags : Script.Flags} {ctx : SpendContext} {script code : List UInt8}

/-- The number of matched signatures is in range. -/
theorem Turn.first (t : Turn c recs i j rec key sig) : i < c.sigs.length := by
  simpa using (List.getElem?_eq_some_iff.mp t.sig).1

/-- The number of used keys is in range. -/
theorem Turn.second (t : Turn c recs i j rec key sig) : j < c.keys.length := by
  simpa using (List.getElem?_eq_some_iff.mp t.key).1

/-- The signature is an operand. -/
theorem Turn.sig_mem (t : Turn c recs i j rec key sig) : sig ∈ c.sigs :=
  List.mem_reverse.mp (List.mem_of_getElem? t.sig)

/-- The key is an operand. -/
theorem Turn.key_mem (t : Turn c recs i j rec key sig) : key ∈ c.keys :=
  List.mem_reverse.mp (List.mem_of_getElem? t.key)

/-- The rest of a list starts with its next item. -/
private theorem next {l : List Item} {n : Nat} {x : Item} (at_ : l.reverse[n]? = some x) :
    (l.reverse.drop n).map Item.bytes = x.bytes :: (l.reverse.drop (n + 1)).map Item.bytes := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons lt, List.map_cons]

/-- The lengths of the rests. -/
private theorem lengths (t : Turn c recs i j rec key sig) :
    ((c.sigs.reverse.drop (i + 1)).map Item.bytes).length ≤
      ((c.keys.reverse.drop (j + 1)).map Item.bytes).length := by
  have := t.first
  have := t.second
  have := t.enough
  simp only [List.length_map, List.length_drop, List.length_reverse]
  omega

/-- The key did not sign. -/
theorem Turn.unmatched (t : Turn c recs i j rec key sig)
    (fine : sig.bytes = [] ∨ Spend.derFault flags sig.bytes = none)
    (failed : ctx.checkEcdsa sig.bytes key.bytes code .base = false) :
    answerFrom c flags ctx script code i j = answerFrom c flags ctx script code i (j + 1) := by
  unfold answerFrom
  rw [next t.sig, next t.key]
  exact Spend.resume_unmatched (lengths t) fine failed

/-- The key signed. -/
theorem Turn.matched (t : Turn c recs i j rec key sig)
    (fine : sig.bytes = [] ∨ Spend.derFault flags sig.bytes = none)
    (signed : ctx.checkEcdsa sig.bytes key.bytes code .base = true) :
    answerFrom c flags ctx script code i j =
      answerFrom c flags ctx script code (i + 1) (j + 1) := by
  unfold answerFrom
  rw [next t.sig, next t.key]
  exact Spend.resume_matched (lengths t) fine signed

/-- The signature breaks a DER rule. -/
theorem Turn.refused {fault : Spend.DerFailure} (t : Turn c recs i j rec key sig)
    (ne : sig.bytes ≠ []) (bad : Spend.derFault flags sig.bytes = some fault) :
    answerFrom c flags ctx script code i j = .error .sigDer := by
  unfold answerFrom
  rw [next t.sig, next t.key]
  exact Spend.resume_refused (lengths t) ne bad

end BtcLean.Impl.ISA.RV64.Multisig
