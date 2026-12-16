import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairRequest

/-!
  # The RV64 compact parser response

  The same pinned routine initializes an empty object and parses
  the two measured scalars. An admissible response follows from
  the source bytes and determines every output byte.

  Checked claims:
  * There is a response for every reached full input.
  * Every in-range response writes the two represented scalars and returns one.
  * The parser preserves the original public key object.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

/-- The final compact parse reads 64 bytes and writes the represented
pair or the zero object according to the two scalar bounds. -/
def PairReply (sig : Nat → Nat → Vector UInt8 64) (s t : State) : Prop :=
  ∃ code output, CompactResult sig (ShaReply.argument s.mem (s.regs 12) 64) code output ∧
    ParserReply s t code output

/-- Under a faithful representation, the initial zero call also
satisfies the general compact service contract. -/
theorem CompactReply.pair (h : CompactReply b c) (rep : Faithful encode sig) :
    PairReply sig b c := by
  obtain ⟨_, _, ok, post⟩ := h
  refine ⟨_, _, ?_, post⟩
  rw [ok.1, ok.2.1, ok.2.2]
  exact Core.SecpParse.compact_zero rep.1

/-- The filled parser request admits a concrete ABI response for every
signature object encoding. -/
theorem AtPair.reply (h : AtPair left right a e f)
    (pair : Pair32 body left right) (sig : Nat → Nat → Vector UInt8 64) :
    ∃ g, PairReply sig f g := by
  obtain ⟨ok, len⟩ := compactResult sig pair.split.1
  obtain ⟨g, post⟩ := ParserReply.realize f (compactCode (left ++ right)) _ len
  exact ⟨g, _, _, by rw [h.input pair]; exact ok, post⟩

/-- Every response for in-range payloads returns one and installs the
representation of those exact payloads in the caller's signature object. -/
theorem AtPair.answer (h : AtPair left right a e f) (pair : Pair32 body left right)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder)
    (reply : PairReply sig f g) :
    ParserReply f g 1 (sig (natOfBytes left) (natOfBytes right)).toList := by
  obtain ⟨code, bytes, ok, post⟩ := reply
  rw [h.input pair] at ok
  obtain ⟨rfl, rfl⟩ := (pair.compact lo hi).mp ok
  exact post

/-- Any two memories with equal one-byte reads on a range give the
same ordered argument slice on that range. -/
theorem sameArgument {src n : Word}
    (equal : ∀ i, i < n.toNat → readLE heap (src + word i) 1 = readLE m (src + word i) 1) :
    ShaReply.argument heap src n = ShaReply.argument m src n := by
  unfold ShaReply.argument
  apply congrArg List.ofFn
  funext i
  have eq := equal i i.isLt
  rw [readByte, readByte] at eq
  exact congrArg UInt8.ofBitVec (by
    simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq)

/-- The signature parser never overwrites the public key bytes. -/
theorem DerWrites.point (h : DerWrites m heap) :
    ShaReply.argument heap pubObject 64 = ShaReply.argument m pubObject 64 := by
  apply sameArgument
  intro i hi
  have one : i + 1 ≤ 64 := Nat.succ_le_of_lt hi
  exact h _ _ ((away (by decide)).field i 1 one) ((away (by decide)).field i 1 one)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
