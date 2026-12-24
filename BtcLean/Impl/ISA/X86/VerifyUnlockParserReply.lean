import BtcLean.Impl.ISA.Core.ShaBuffer
import BtcLean.Impl.ISA.X86.VerifyUnlockParserRequest

/-!
  # The x86-64 secp256k1 parser return contract

  Replies consume the actual argument bytes and account for all output
  bytes. Caller-saved registers, flags and bytes in the bounded scratch
  region may vary. The key representation is a parameter throughout.

  Checked claims:
  * Every checked key call and zero initializer has a reply.
  * The code returned by any admitted key reply matches its SEC1 input.
  * Every admitted initializer uses the exact two zero scalars.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

/-- The ABI effects common to both parser responses, with volatile
registers and private scratch left unconstrained. -/
structure ParserReply (s t : State) (code : Nat) (output : List UInt8) : Prop where
  /-- Control resumes at the actual saved link and consumes its word. -/
  link : t.pc = readLE s.mem (s.regs 4) 8 ∧ t.regs 4 = s.regs 4 + 8
  /-- The low return word is the specified C integer. -/
  result : (t.regs 0).truncate 32 = BitVec.ofNat 32 code
  /-- The SysV nonvolatile registers are preserved. -/
  kept : t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 12 = s.regs 12 ∧
    t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15
  /-- The thread base is preserved and the direction flag is clear. -/
  thread : t.fsBase = s.fsBase ∧ t.directionFlag = false
  /-- The entire result object is present at the incoming output pointer. -/
  object : output.length = 64 ∧
    ∀ j, ∀ hj : j < output.length, t.mem (s.regs 6 + word j) = output[j].toBitVec
  /-- No read outside the parser's scratch and destination can change. -/
  frame : ∀ p n, DisjointRead 0x27000 ((s.regs 4).toNat - 0x27000) p n →
    DisjointRead (s.regs 6) 64 p n → readLE t.mem p n = readLE s.mem p n

/-- A public key reply uses exactly the key and byte count passed in RDX and RCX. -/
def PublicReply (encode : Point → Vector UInt8 64) (s t : State) : Prop :=
  ∃ code output, KeyResult encode (ShaReply.argument s.mem (s.regs 2) (s.regs 1)) code output ∧
    ParserReply s t code output

/-- A compact initialization reply can only consume the 64 actual zero bytes. -/
def CompactReply (s t : State) : Prop :=
  ∃ code output, Core.SecpParse.ZeroResult (ShaReply.argument s.mem (s.regs 2) 64) code output ∧
    ParserReply s t code output

/-- Any 64-byte result has an ABI witness with the specified integer code,
a restored direction flag and changes confined to the output. -/
theorem ParserReply.realize (s : State) (clear : s.directionFlag = false)
    (code : Nat) (out : List UInt8) (size : out.length = 64) :
    ∃ t, ParserReply s t code out := by
  let r := put (put s.regs 4 (s.regs 4 + 8)) 0 (word code)
  let t : State := ⟨readLE s.mem (s.regs 4) 8, r, s.flags,
    Core.Sha.install s.mem (s.regs 6) out, s.fsBase⟩
  refine ⟨t, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, clear⟩,
    ⟨size, Core.Sha.installed _ _ (by omega)⟩, ?_⟩
  · change (word code).truncate 32 = _
    simp [word, BitVec.truncate]
  intro addr n _ gap
  exact Core.Sha.installFramed _ _ _ addr n (by rw [size]; exact gap)

/-- Each reached key request has an admissible reply for every point representation. -/
theorem PublicRequest.reply (h : PublicRequest key s) (encode : Point → Vector UInt8 64) :
    ∃ t, PublicReply encode s t := by
  let input := ShaReply.argument s.mem (s.regs 2) (s.regs 1)
  obtain ⟨t, reply⟩ := ParserReply.realize s h.1.aligned.1
    (keyCode input)
    (keyOutput encode input) (keyOutput_length _ _)
  exact ⟨t, _, _, keyResult encode input, reply⟩

/-- Every admitted key reply returns exactly the SEC1 result for the actual key. -/
theorem PublicRequest.code (h : PublicRequest key s) (bound : key.length ≤ 65)
    (reply : PublicReply encode s t) :
    (t.regs 0).truncate 32 = BitVec.ofNat 32 (keyCode key) := by
  obtain ⟨code, _, ok, post⟩ := reply
  rw [post.result, ok.1, ShaReply.reads h.2.2.2.2 (by omega) h.1.source.2]

/-- Every checked compact request has a successful reply with a zero object. -/
theorem CompactRequest.reply (h : CompactRequest s) : ∃ t, CompactReply s t := by
  obtain ⟨t, reply⟩ := ParserReply.realize s h.1.aligned.1 1 zero rfl
  refine ⟨t, 1, zero, ?_, reply⟩
  rw [ShaReply.reads (by rfl) (by decide) h.1.source.2]
  exact zeroResult

/-- Even with arbitrary scratch and volatile registers, an admitted
compact reply returns one and fills the whole output with zeros. -/
theorem CompactReply.zeroes (h : CompactReply s t) : ParserReply s t 1 zero := by
  obtain ⟨code, out, ok, reply⟩ := h
  obtain ⟨_, _, _, answer, cleared⟩ := ok.scalars
  rw [answer, cleared] at reply
  exact reply

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
