import BtcLean.Impl.ISA.RV64.EcdsaSlice
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.Spend.ConsensusFlags
import BtcLean.Impl.ISA.X86.OpCheckSigPlace
import BtcLean.Impl.ISA.X86.ParserArgs

/-!
  # What the caller of the x86-64 engine gives to a signature check

  All facts are about the memory `m` before NewEngine runs. Its registers hold
  the locking script, the transaction, the index of the input and the flags.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Ecdsa (Slice)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized count)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

/-- A readable byte that the engine never changes. -/
def Fixed (p : Permissions) (live : Word → Prop) (old x : Word) : Prop :=
  p.readable x ∧ Lasting live old x

/-- The arguments of NewEngine in the registers `r`, and the two operands. -/
structure Question (p : Permissions) (live : Word → Prop) (old : Word) (r : Nat → Word)
    (m : Memory) (q : Args) (flags : Script.Flags) (script sig key : List UInt8) (index : Nat) :
    Prop where
  /-- The flags argument holds the consensus flags. -/
  mask : (r 8).truncate 32 = Spend.btcdFlagWord flags
  /-- There is no signature cache. -/
  nocache : r 9 = 0
  /-- The index of the input. -/
  indexAt : r 6 = word index
  /-- The input exists. -/
  valid : index < count m (r 7 + 8)
  /-- The transaction. -/
  spans : Spans (Fixed p live old) m (r 7)
  /-- Its sizes are valid. -/
  sized : Sized m (r 7)
  /-- The locking script. -/
  scriptAt : Slice (Fixed p live old) m (r 0) (r 3) (r 1) script
  /-- Every opcode of the script can be read. -/
  parses : Spend.Parses script
  /-- The length of a script is in the range of the byte routines. -/
  small : script.length < 2 ^ 31
  /-- The key. -/
  keyAt : Slice (Fixed p live old) m q.key (word key.length) q.keyCap key
  /-- The signature. -/
  sigAt : Slice (Fixed p live old) m q.sig (word sig.length) q.sigCap sig
  /-- Both operands are script elements. -/
  short : key.length ≤ 520 ∧ sig.length ≤ 520

end BtcLean.Impl.ISA.X86.OpCheckSig
