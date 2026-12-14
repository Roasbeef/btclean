import BtcLean.Impl.ISA.RV64.EngineWitnessCopiedCaller

/-!
  # Memory after the two RV64 CHECKSIG result copies

  Checked claims:
  * Both copies retain all outside reads and transfer all 36 original words.
  * Short loads of the tag and method agree with the returned object.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The two 36-word copies write first the temporary at +736, then
the verifier storage at +432. -/
def verifierMoves (m : Memory) : Memory :=
  copyVerifier (copyVerifier m (checkSigSP + 8) (checkSigSP + 736) 36)
    (checkSigSP + 736) (checkSigSP + 432) 36

/-- Both storage areas are disjoint from any unaffected read.
The two ranges leave the saved stack receiver between them untouched. -/
theorem verifierMoves_read (m : Memory) {x : Word} {n : Nat}
    (first : DisjointRead (checkSigSP + 736) 288 x n)
    (last : DisjointRead (checkSigSP + 432) 288 x n) :
    readLE (verifierMoves m) x n = readLE m x n :=
  (copyVerifier_span _ _ _ 36 36 le_rfl (by decide) _ _ last).trans
    (copyVerifier_span _ _ _ 36 36 le_rfl (by decide) _ _ first)

/-- The checked updates affect only the part of the opcode frame
reserved for the two copies. -/
theorem verifierMoves_framed (m : Memory) :
    Framed m (verifierMoves m) (checkSigSP + 432) 592 :=
  fun _ _ gap => verifierMoves_read _ (gap.storeField 304 288 (by decide))
    (gap.storeField 0 288 (by decide))

/-- Every final verifier word is exactly the corresponding word of
the constructor's returned object. -/
theorem verifierMoves_slot (m : Memory) (j : Nat) (fit : j < 36) :
    readLE (verifierMoves m) (checkSigSP + 432 + word (8 * j)) 8 =
      readLE m (checkSigSP + 8 + word (8 * j)) 8 := by
  have first : DisjointRead (checkSigSP + 736) 288 (checkSigSP + 8) 288 :=
    separate (by decide) (by decide) (by decide)
  have last : DisjointRead (checkSigSP + 432) 288 (checkSigSP + 736) 288 :=
    separate (by decide) (by decide) (by decide)
  exact (copyVerifier_slot _ 36 (by decide) last j fit).trans
    (copyVerifier_slot m 36 (by decide) first j fit)

private theorem lowBits (m : Memory) (x : Word) :
    readLE m x 1 = ((readLE m x 8).truncate 8).zeroExtend 64 ∧
    (readLE m x 4).truncate 32 = (readLE m x 8).truncate 32 := by
  simp only [readLE]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp (disch := omega)

/-- The single-byte verifier tag and the four-byte hash method
survive without any premise about adjacent padding. -/
theorem verifierMoves_parts (m : Memory) :
    readLE (verifierMoves m) (checkSigSP + 432) 1 = readLE m (checkSigSP + 8) 1 ∧
    (readLE (verifierMoves m) (checkSigSP + 544) 4).truncate 32 =
      (readLE m (checkSigSP + 120) 4).truncate 32 := by
  constructor
  · rw [(lowBits _ _).1, (lowBits m _).1]
    exact congrArg (fun w : Word => (w.truncate 8).zeroExtend 64)
      (verifierMoves_slot m 0 (by decide))
  rw [(lowBits _ _).2, (lowBits m _).2]
  exact congrArg (fun w : Word => w.truncate 32) (verifierMoves_slot m 14 (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
