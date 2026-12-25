import BtcLean.Impl.ISA.RV64.WitnessStartAsked
import BtcLean.Impl.ISA.RV64.WitnessStartLayout

/-!
  # verifyWitnessProgram has a script that parses on RV64

  All kinds of program come to this point. The script is the key hash script, the
  last item of a version-zero witness, or a tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the frame after the choice of the script. -/
def Ask.chosen (A : Ask) (q : ListSite) (script : List UInt8) (text : Word) (size : Nat) :
    List (Nat × Word) :=
  A.words ++ [(q.ptr, text), (q.len, word script.length), (q.cap, word size)] ++ q.more

/-- The parser has accepted the script. Its bytes are at `text`, and `size` is
the capacity of its slice. -/
structure Chosen (A : Ask) (q : ListSite) (J : Word → Prop) (cost : Nat) (script : List UInt8)
    (text : Word) (size : Nat) (t : State) : Prop where
  /-- The place and the memory. -/
  site : A.At J A.own cost (A.chosen q script text size) q.parsed t
  /-- The answer of the parser. -/
  nil : q.asks = true → t.regs 10 = 0
  /-- The bytes are inputs. -/
  code : Span (Seen A.G.p fun x => A.G.I x ∨ J x) text script.length ∧
    ∀ i (h : i < script.length), t.mem (text + word i) = script[i].toBitVec
  /-- The slice is valid. -/
  size : script.length ≤ size ∧ size < 2 ^ 63
  /-- The script is not too long. -/
  short : script.length < 2 ^ 31

end BtcLean.Impl.ISA.RV64.WitnessStart
