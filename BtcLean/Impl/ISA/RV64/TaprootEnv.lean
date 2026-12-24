import BtcLean.Impl.ISA.RV64.TaprootTools
import BtcLean.Impl.ISA.TaprootMessage

/-!
  # What one run of the btcd BIP341 signature hash needs on RV64

  After its options the function depends on the program parts, the arguments
  and the options object.

  Checked claims:
  * Each header field of the transaction can be read at its aligned offset.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)

/-- The program parts and the inputs of one run. -/
structure Env (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) (I : Word → Prop)
    (start : Memory) (e fee : Nat) (v : Args) (kind : UInt8) (i : Nat) (outs : List TxOut)
    (q : Word) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) (most : Nat) :
    Prop extends Tools p lib H depth I start e fee most where
  /-- The arguments. -/
  inputs : Inputs p I start v kind i outs q annex ext most

variable {p : Permissions} {lib : Library} {H : GoHeap} {q a : Word} {depth e fee i most : Nat}
  {I : Word → Prop} {start : Memory} {v : Args} {kind : UInt8} {outs : List TxOut}
  {annex : Option (List UInt8)} {ext : Option ScriptPathExtension}

namespace Env

/-- The code of the function. -/
theorem code (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    Linked p I start (here, btcdRV64TaprootSignatureHash) := env.texts _ (.head _)

/-- A word of the transaction header. -/
theorem header (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (off k : Nat)
    (fits : off + k ≤ 64) (even : k = 4 ∨ k = 8) (at_ : off % k = 0) :
    DataAccess p.readable (v.tx + word off) k ∧ Span I (v.tx + word off) k :=
  field env.inputs.tx.header env.inputs.lined.header off k fits even at_

end Env

end BtcLean.Impl.ISA.RV64.Taproot
