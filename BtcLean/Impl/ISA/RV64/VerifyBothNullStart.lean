import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerStart

/-!
  # The RV64 checker reads an empty public-key interval

  An empty key has equal begin and end pointers. The checker compares
  the two fields of this vector before it reads any payload byte.

  Checked claims:
  * The linked checker takes the false branch with its register
    spills, guard and frame established.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)

/-- With an empty public-key vector the linked checker reaches the
false branch without reading the payload. -/
theorem checkerStartEmpty
    (mapped : Text.Mapped coreRV64CheckECDSASignatureBase coreRV64CheckECDSASignature m)
    (ex : TextAccess permissions coreRV64CheckECDSASignatureBase
      coreRV64CheckECDSASignature.size)
    (top : r 2 = checkFrame) (vector : SignatureHeader m (r 12) address 0)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee) :
    CheckedArrives permissions ⟨coreRV64CheckECDSASignatureBase, r, m⟩ (fun t =>
      t.pc = coreRV64CheckECDSASignatureBase + 106 ∧
      CheckerLive r t.regs ∧ t.mem = checkerSpills m r) := by
  obtain ⟨first, last, lo, hi⟩ := vector
  rv_window mapped ex
  refine ⟨lo, hi, ?_⟩
  erw [first, last]
  rv_stores mapped ex as init with [top]
  refine ⟨access (by decide), ?_⟩
  change readLE m (coreRV64CheckECDSASignatureBase + 7024686#64) 8 = 0x6028 at cell
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, cell]
  rv_stores init ex as saved with []
  refine ⟨access (by decide), ?_⟩
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard]
  rv_stores saved ex as current with []
  rw [ite_eq_left (by simp [word])]
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
