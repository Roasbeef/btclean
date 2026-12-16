import BtcLean.Impl.ISA.X86.VerifyUnlockModeDigestTransfer

/-!
  # The complete regular x86-64 digest

  The intermediate reader observes the first result after the
  linked Reset and passes these same bytes to the second round.

  Checked claims:
  * Both digests use the reached caller and all three scratch choices.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

variable {choices : Nat → Fin 5 → Memory} {size : hash.length = 20} {finish : State}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {one two lock tag : Memory} {replies : Fin 3 → Memory} {ready endRows message : State}

/-- The two measured calls use one live result buffer. Its final
contents agree with the selected transaction's signing rule. -/
structure ModeDigestWritten (method : UInt8) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature : List UInt8)
    (s out : State) (replies : Fin 3 → Memory) : Prop where
  /-- The output of each measured step starts the next measured step. -/
  path : let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature)
           tx.body i method.toUInt32
         ∃ a b c, DigestTransfer s a pre (coreAMD64SignatureHashBase + 1072) (replies 0) ∧
           DigestReset a b ∧ DigestWrite b c pre (replies 1) ∧
           DigestTransfer c out (Sha256.sha256 pre) (coreAMD64SignatureHashBase + 1107)
             (replies 2)
  /-- Only the three designated regions can change. -/
  frame : DigestWrites s.mem out.mem
  /-- The selected checker fields and all loaded code survive. -/
  source : ModeOutputSource method tx.body i coin out.mem
  /-- The last reply precedes the actual guard and RET. -/
  pc : out.pc = coreAMD64SignatureHashBase + 1107
  /-- The checker buffer is still live in RBX. -/
  regs : DigestRegs out
  /-- Its 32 bytes hold the independent regular digest. -/
  digest : ShaReply.argument out.mem digestBuffer 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes

/-- From the complete regular preimage, every choice of scratch
for the two Finalize calls and Write reaches the guard with the
original checker's result buffer holding the independent digest. -/
theorem ModeTrailerWritten.doubleHash
    (h : ModeTrailerWritten method tx.body i coin hash signature size y s lock tag)
    (regular : ¬(isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem)
    (replies : Fin 3 → Memory) :
    ∃ out, ModeDigestWritten method tx i coin hash signature s out replies := by
  obtain ⟨a, traceA, siteA, regsA, one, digest⟩ := h.firstPass (replies 0)
  have srcA := h.source.digested one
  obtain ⟨b, traceB, siteB, regsB, resultB, two, saved, init⟩ :=
    srcA.images.reset srcA.text siteA regsA (one.iv iv) digest
  have srcB := srcA.digested two
  obtain ⟨c, traceC, siteC, regsC, resultC, three, stream⟩ :=
    srcB.writers.writeDigest srcB.text siteB regsB resultB saved init (replies 1)
  have srcC := srcB.digested three
  obtain ⟨out, traceD, siteD, regsD, four, final⟩ :=
    srcC.secondPass siteC regsC resultC stream (replies 2)
  refine ⟨out, ⟨a, b, c, traceA, traceB, traceC, traceD⟩,
    ((one.trans two).trans three).trans four, srcC.digested four, siteD, regsD, ?_⟩
  rw [Script.Sighash.legacy_eq_digest _ _ h.source.valid
    (fun hs => Nat.lt_of_not_ge (fun outside => regular ⟨hs, outside⟩))]
  exact final.argument

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
