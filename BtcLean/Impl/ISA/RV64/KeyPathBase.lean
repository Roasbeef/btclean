import BtcLean.Impl.ISA.RV64.KeyPathOpened
import BtcLean.Impl.ISA.RV64.TapBase
import BtcLean.Impl.ISA.Spend.TaprootKeyRule

/-!
  # The common premises of a Taproot key spend on btcd for RV64

  A caller runs NewEngine and then Execute. This record lists what the proof
  assumes about the arguments, the linked code, the Go runtime, the hash
  functions and the BIP340 package. The caller passes the cached hashes of the
  transaction. It may pass a signature cache that the check allows and a fetcher
  for spent outputs.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Taproot (BuildTools spend)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The arguments of verifyTaprootKeySpend, from the arguments of NewEngine and
the headers of the witness at `wit`. The table of spent outputs is at `q` and
has `n` entries. -/
def askedWith (m : Memory) (r : Nat → Word) (wit q n : Word) : Nat → Word
  | 8 => q
  | 9 => n
  | 10 => r 10 + 2
  | 11 => word 32
  | 12 => r 12 + -2
  | 13 => readLE m wit 8
  | 14 => readLE m (wit + 8) 8
  | 15 => readLE m (wit + 16) 8
  | 16 => r 13
  | 17 => r 14
  | 19 => r 17
  | 20 => r 16
  | _ => 0

/-- The arguments without a table. -/
abbrev asked (m : Memory) (r : Nat → Word) (wit : Word) : Nat → Word := askedWith m r wit 0 0

/-- The premises of a call of NewEngine and Execute for a Taproot key spend, up
to those about the spent outputs.
The set `live` is what the runtime protects during NewEngine, and `I` the part
of it that Execute needs. -/
structure KeyBase (p : Permissions) (live I : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth below e fee most : Nat) (m : Memory) (r : Nat → Word)
    (old ra wit : Word) {i count : Nat}
    (at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (flags : Script.Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (key sig : List UInt8) : Prop extends
    TapBase p live I respond H depth witness.length m r old ra wit at_ flags key where
  /-- The witness has a signature and at most one annex. -/
  shape : KeyWitness witness sig
  /-- verifyTaprootKeySpend. -/
  spends : Linked p I m (spend, btcdRV64VerifyTaprootKeySpend)
  /-- The code and the services of the signature check. -/
  build : BuildTools p (Responds respond) H below I m e fee most
  /-- The stack area covers the deepest calls. -/
  deep : 8 ≤ e ∧ e + 1072 ≤ depth

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
