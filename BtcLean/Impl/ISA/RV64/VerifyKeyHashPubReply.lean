import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRequest
import BtcLean.Impl.ISA.Core.ShaBuffer

/-!
  # RV64 parser replies for the checked crypto requests

  The parser may clobber volatile registers and its bounded
  private stack. It must restore the platform registers and the
  caller's saved values. The point representation is a parameter
  shared by all uses of the parsed key.

  Checked claims:
  * Both parser relations have replies on every permitted request.
  * Every public key reply supplies the SEC1 code and all 64 output bytes.
  * The compact initialization succeeds and clears the output.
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

/-- Platform and nonvolatile registers keep their values, including
the caller's stack pointer. The link register is volatile. -/
def ParserKept (r q : Nat → Word) : Prop :=
  ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → q j = r j

/-- An admissible response returns a code and a complete local object.
Only private scratch and the destination may differ from entry. -/
structure ParserReply (s t : State) (code : Nat) (output : List UInt8) : Prop where
  /-- Control returns to the exact link from the call. -/
  link : t.pc = s.regs 1
  /-- The integer result occupies the full first argument register. -/
  result : t.regs 10 = word code
  /-- All nonvolatile registers and the platform state survive. -/
  kept : ParserKept s.regs t.regs
  /-- All bytes of the output object are installed at the second argument. -/
  object : output.length = 64 ∧
    ∀ j, ∀ hj : j < output.length, t.mem (s.regs 11 + word j) = output[j].toBitVec
  /-- Every disjoint read keeps its value. -/
  frame : ∀ p n, DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) p n →
    DisjointRead (s.regs 11) 64 p n → readLE t.mem p n = readLE s.mem p n

/-- The SEC1 reply is determined by the bytes and length in registers
12 and 13, and the chosen point representation. -/
def PublicReply (encode : Point → Vector UInt8 64) (s t : State) : Prop :=
  ∃ code output, KeyResult encode (ShaReply.argument s.mem (s.regs 12) (s.regs 13)) code output ∧
    ParserReply s t code output

/-- This use of the compact parser admits only the 64-byte zero input. -/
def CompactReply (s t : State) : Prop :=
  ∃ code output, ZeroResult (ShaReply.argument s.mem (s.regs 12) 64) code output ∧
    ParserReply s t code output

/-- Installing any 64-byte result at the destination and returning the
code in the first argument register realizes the ABI effects. The parser
contract separately determines which code and bytes are admissible. -/
theorem ParserReply.realize (s : State) (code : Nat) (out : List UInt8)
    (size : out.length = 64) : ∃ t, ParserReply s t code out := by
  let t : State := ⟨s.regs 1, put s.regs 10 (word code), Core.Sha.install s.mem (s.regs 11) out⟩
  refine ⟨t, rfl, rfl, ?_, ⟨size, Core.Sha.installed _ _ (by omega)⟩, ?_⟩
  · intro j hj
    have ne : j ≠ 10 := by rintro rfl; simp at hj
    exact ite_eq_right ne
  intro a n _ gap
  exact Core.Sha.installFramed _ _ _ a n (by rw [size]; exact gap)

/-- Every reached key request has a reply under every point encoding. -/
theorem PublicRequest.reply (h : PublicRequest key s) (bound : key.length ≤ 65)
    (encode : Point → Vector UInt8 64) : ∃ t, PublicReply encode s t := by
  obtain ⟨t, reply⟩ := ParserReply.realize s (keyCode key) (keyOutput encode key)
    (keyOutput_length _ _)
  exact ⟨t, _, _, by rw [h.input bound]; exact keyResult _ _, reply⟩

/-- Each admissible response returns the code and representation
associated to the same input key. -/
theorem PublicRequest.answer (h : PublicRequest key s) (bound : key.length ≤ 65)
    (reply : PublicReply encode s t) :
    ParserReply s t (keyCode key) (keyOutput encode key) := by
  obtain ⟨code, out, ok, post⟩ := reply
  rw [h.input bound] at ok
  rw [ok.1, ok.2] at post
  exact post

/-- The parser has a successful initialization reply when its third
argument names the complete zero buffer. -/
theorem compactReply (h : ParserRequest s coreRV64SecpParseCompactBase
    (coreRV64ParseDerLaxBase + 82) coreRV64SecpParseCompact zero) :
    ∃ t, CompactReply s t := by
  obtain ⟨t, post⟩ := ParserReply.realize s 1 zero rfl
  refine ⟨t, 1, zero, ?_, post⟩
  rw [ShaReply.reads (by rfl) (by decide) h.source.2]
  exact Core.SecpParse.zeroResult

/-- Every admitted initialization returns one and clears the 64-byte object. -/
theorem CompactReply.answer (h : CompactReply s t) : ParserReply s t 1 zero := by
  obtain ⟨_, _, ok, post⟩ := h
  rw [ok.2.1, ok.2.2] at post
  exact post

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
