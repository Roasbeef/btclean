import BtcLean.Impl.ISA.X86.VerifyUnlockDigestSource

/-!
  # The complete ordinary double SHA-256

    The first reply installs the digest in the selected checker result.
  Reset leaves that buffer intact and returns the original receiver.
  The second Write consumes the buffer before the last Finalize
  replaces it.

  Checked claims:
  * All three independent scratch choices reach the linked return guard at +1107.
  * The result bytes there agree with the independent method-one signature digest.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State} {work : Nat → Fin 4 → Memory} {extra : Memory}

variable {size : hash.length = 20}

variable {link : Word} {r fin done : State} {rows : Nat → Fin 4 → Memory}
  {tag script lock method : Memory}

variable {replies : Fin 3 → Memory}

/-- The two Finalize calls, intervening Reset and 32-byte Write, and
the state they reach at the ordinary SignatureHash return guard. -/
structure DigestWritten (tx : Tx) (i : Nat) (coin : Coin) (hash signature : List UInt8)
    (s out : State) (replies : Fin 3 → Memory) : Prop where
  /-- The output of each measured step starts the next measured step. -/
  path : let pre := Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) tx.body i 1
         ∃ a b c, DigestTransfer s a pre (coreAMD64SignatureHashBase + 1072) (replies 0) ∧
           DigestReset a b ∧ DigestWrite b c pre (replies 1) ∧
           DigestTransfer c out (Sha256.sha256 pre) (coreAMD64SignatureHashBase + 1107)
             (replies 2)
  /-- Only the three designated regions can change. -/
  frame : DigestWrites s.mem out.mem
  /-- The selected checker fields and all loaded code survive. -/
  source : OutputSource tx.body i coin out.mem
  /-- The last reply precedes the actual guard and RET. -/
  pc : out.pc = coreAMD64SignatureHashBase + 1107
  /-- The checker buffer is still live in RBX. -/
  regs : DigestRegs out
  /-- Its 32 bytes hold the independent method-one digest. -/
  digest : ShaReply.argument out.mem digestBuffer 32 =
    (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i 1).bytes

/-- From the complete method-one preimage, every choice of scratch
for the two Finalize calls and Write reaches the guard with the
original checker's result buffer holding the independent digest. -/
theorem TrailerWritten.doubleHash
    (h : TrailerWritten tx.body i coin hash signature size y s lock method)
    (iv : Mapped coreAMD64Sha256IVBase coreAMD64Sha256IV s.mem)
    (replies : Fin 3 → Memory) :
    ∃ out, DigestWritten tx i coin hash signature s out replies := by
  obtain ⟨a, traceA, siteA, regsA, one, digest⟩ := h.firstPass (replies 0)
  have srcA := h.source.digested one
  obtain ⟨b, traceB, siteB, regsB, resultB, two, saved, init⟩ :=
    srcA.reset siteA regsA (one.iv iv) digest
  have srcB := srcA.digested two
  obtain ⟨c, traceC, siteC, regsC, resultC, three, stream⟩ :=
    srcB.writeDigest siteB regsB resultB saved init (replies 1)
  have srcC := srcB.digested three
  obtain ⟨out, traceD, siteD, regsD, four, final⟩ :=
    srcC.secondPass siteC regsC resultC stream (replies 2)
  refine ⟨out, ⟨a, b, c, traceA, traceB, traceC, traceD⟩,
    ((one.trans two).trans three).trans four, srcC.digested four, siteD, regsD, ?_⟩
  rw [Script.Sighash.legacy_eq_digest _ _ h.source.valid (fun bad => Bool.noConfusion bad)]
  exact final.argument

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
