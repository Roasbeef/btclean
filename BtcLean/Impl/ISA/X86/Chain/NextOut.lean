import BtcLean.Impl.ISA.BlockRules.TokenRead
import BtcLean.Impl.ISA.RV64.Chain.Go.TokenizerAt
import BtcLean.Impl.ISA.RV64.Chain.NextOut
import BtcLean.Impl.ISA.X86.Chain.Go.OpcodeRecords

/-!
  # What the function Next of btcd's script tokenizer returns on x86-64

  It returns true and stands behind the token, or it returns false. If the script
  does not end there, then it has stored an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (TokenizerAt)
open BtcLean.Impl.ISA.RV64.Chain (TokenData)
open BtcLean.Script
open Go

/-- The function Next has looked at the script from `off` on. It returns true if there is a
token. The tokenizer at `t` then points to the record of its opcode and to the data, and is
behind the token.
In this case the heap has lost no room. Otherwise the error is nil exactly at the end of the
script. -/
def NextOut (G : Program) (start : Memory) (t d : Word) (cap off : Nat) (script : List UInt8)
    (q : Nat → Word) (heap : Memory) : Prop :=
  (q 0 = 0#64 ∧ (∀ op tail, script.drop off = op :: tail → Token.read op tail = none) ∧
      (readLE heap (t + 72#64) 8 = 0#64 ↔ script.drop off = [])) ∨
    (q 0 = 1#64 ∧ ∃ op tail tok rest, script.drop off = op :: tail ∧
      Token.read op tail = some (tok, rest) ∧
      TokenizerAt heap t d cap script.length (off + tok.byteSize) ∧
      readLE heap (t + 40#64) 8 = opcodeRecord op ∧ G.heap.room start ≤ G.heap.room heap ∧
      TokenData heap t d script tok.data)

end BtcLean.Impl.ISA.X86.Chain
