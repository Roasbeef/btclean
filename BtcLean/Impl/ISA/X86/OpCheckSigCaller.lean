import BtcLean.Impl.ISA.X86.ExecuteKeyCaller
import BtcLean.Impl.ISA.X86.OpCheckSigCloses

/-!
  # The caller of btcd's x86-64 engine for a key script

  The caller runs NewEngine and then Execute. All facts are about the memory
  before NewEngine runs, except for the runtime's answers.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.TxRead (Spans Sized body)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine

/-- What the caller, the linked program and the runtime provide. The opcode has
`depth` bytes of stack, and `e` of them are for each library call. -/
structure KeyEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (H : GoHeap) (depth e fee shaFee checkFee askFee : Nat) (m : Memory) (r : Nat → Word)
    (f : Flags) (old fs ra : Word) {i count : Nat} {sigBytes pk : List UInt8}
    (at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count sigBytes.length)
    (flags : Script.Flags) (ctx : SpendContext) (prior : List Script.Token)
    (sig key : Script.Token) : Prop
    extends KeyCaller p live respond m r f old fs ra (pk := pk) at_ flags where
  /-- There is no signature cache. -/
  nocache : r 9 = 0
  /-- The transaction. -/
  spans : Spans (Fixed p live old) m (r 7)
  /-- Its sizes are valid. -/
  sized : Sized m (r 7)
  /-- It is the transaction of the spend. -/
  body : body m (r 7) = ctx.tx.body
  /-- The stack of the opcode. -/
  place : Place p H live old (r 14) depth m
  /-- The opcode with all its callees and constants. -/
  opcode : OpCheckSig.Image p (Lasting live old) m
  /-- The runtime, the hash function and the secp256k1 package. -/
  calls : Calls p (Responds respond) H e fee shaFee checkFee askFee (Lasting live old) m
  /-- The library keeps the segment base. -/
  steady : Steady (Responds respond)
  /-- The stack is deep enough. -/
  deep : 2200 + e ≤ depth
  /-- For every returned engine, the frames of Execute lie outside the objects,
  and the runtime answers the calls of Execute. -/
  later : ∀ vm pair main alt s, NewEngine.Returned p live respond old fs vm pair main alt r f m
      at_.script (word sigBytes.length) at_.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧ DupFrame p live old vm main 1003 ∧
      DisjointRead (dupBase (child old)) 148 pair 48 ∧
      KeyCalls p live respond H fee shaFee checkFee askFee depth m old fs vm pair main ra
        at_.script at_.cap r sigBytes pk (pushWidth prior) prior.length flags ctx sig key s

end BtcLean.Impl.ISA.X86.OpCheckSig
