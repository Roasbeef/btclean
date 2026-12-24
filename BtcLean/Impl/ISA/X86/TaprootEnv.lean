import BtcLean.Impl.ISA.X86.TaprootTools
import BtcLean.Impl.ISA.TaprootMessage

/-!
  # What one run of the btcd BIP341 signature hash needs on x86-64

  After its options the function depends on the program parts, the arguments
  and the options object.

  Checked claims:
  * Each header field of the transaction can be read at its offset.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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

/-- A field of an input. -/
theorem field {n : Nat} (user : Canonical p) (span : Span (fun x => p.readable x ∧ I x) a n)
    (off k : Nat) (fits : off + k ≤ n) :
    UserSpan p.readable (a + word off) k ∧ Span I (a + word off) k :=
  ⟨user.read ((span.field off k fits).mono fun _ h => h.1),
    (span.field off k fits).mono fun _ h => h.2⟩

namespace Env

/-- The code of the function. -/
theorem code (env : Env p lib H depth I start e fee v kind i outs q annex ext most) :
    Linked p I start (here, btcdAMD64TaprootSignatureHash) := env.texts _ (.head _)

/-- A word of the transaction header. -/
theorem header (env : Env p lib H depth I start e fee v kind i outs q annex ext most) (off k : Nat)
    (fits : off + k ≤ 64) :
    UserSpan p.readable (v.tx + word off) k ∧ Span I (v.tx + word off) k :=
  field env.user env.inputs.tx.header off k fits

end Env

end BtcLean.Impl.ISA.X86.Taproot
