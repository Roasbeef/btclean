import BtcLean.Impl.ISA.MultisigTurn
import BtcLean.Impl.ISA.Spend.DeletionParses
import BtcLean.Impl.ISA.Spend.MultisigScript

/-!
  # The script code and the counts of btcd's opcodeCheckMultiSig

  The opcode reads the two counts from the stack. In a legacy script it removes
  every signature from the script code before it starts the walk.

  Checked claims:
  * With this script code the walk of the opcode is the one of the Script rule.
  * The script code still parses.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Script (SpendContext findAndDelete pushEncoding multisigScriptCode)
open BtcLean.Script.ScriptNum (decode)
open BtcLean.Impl.ISA.Spend (multisigWalk)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {c : Call} {flags : Script.Flags} {ctx : SpendContext} {script code : List UInt8}

/-- A count from the stack as a word. -/
theorem count_word {bytes : List UInt8} {n : Nat} (value : decode bytes = n) :
    BitVec.ofInt 64 (decode bytes) = word n := by
  rw [value]
  exact BitVec.ofInt_natCast _ _

/-- The script code of the walk. In a legacy script all signatures are removed
from it. -/
def finalCode (c : Call) (code : List UInt8) : List UInt8 :=
  multisigScriptCode c.version code (c.sigs.map Item.bytes)

/-- The walk of the opcode is the walk of the Script rule. The walk does not
read the script in its context. -/
theorem answerFrom_start (counts : c.sigs.length ≤ c.keys.length) :
    answerFrom c flags ctx script (finalCode c code) 0 0 =
      multisigWalk flags ctx c.version code (c.sigs.map Item.bytes) (c.keys.map Item.bytes) := by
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

end BtcLean.Impl.ISA.Multisig
