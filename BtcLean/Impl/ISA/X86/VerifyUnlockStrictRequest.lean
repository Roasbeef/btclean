import BtcLean.Impl.ISA.X86.VerifyUnlockStrictFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockDerReply

/-!
  # Two strict DER call sites and one compact contract

  The populated and reset calls have different return addresses.
  The existing compact result and response frame apply to both.

  Checked claims:
  * An executing caller establishes the request from the measured
    image and arguments. Every such request has a matching reply.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- The data request and reset have distinct, measured return sites. -/
def strictLink (reset : Bool) : Word :=
  coreAMD64ParseDerLaxBase + if reset then 408 else 782

/-- A complete invocation of the compact parser from a measured
point within the DER function, with the chosen continuation. -/
structure StrictRequest (reset : Bool) (input : List UInt8) (b e t s : State) : Prop where
  /-- The linked caller executed all the way into the compact parser. -/
  path : CheckedTrace permissions t s
  /-- The ABI, input bytes, stack footprint and entry image are in place. -/
  request : ParserRequest s coreAMD64SecpParseCompactBase (strictLink reset)
    coreAMD64SecpParseCompact input
  /-- The compact call retains the original DER frame and public key. -/
  live : StrictFrame b e s
  /-- The nested stack has exactly the pushed return word. -/
  top : s.regs 4 = derSP - 8
  /-- Both local objects and the full input width match this invocation. -/
  args : s.regs 6 = verifySP + 64 ∧ s.regs 2 = derSP ∧ input.length = 64

/-- The checked call, live frame and exact position of the measured
arguments supply all compact parser access and image obligations. -/
theorem StrictRequest.build [supplied : Core.CallerMemory (BitVec 64)]
    (entry : AtDerEntry signature y b e) (source : Source hash y.mem deep) (size : hash.length = 20)
    (path : CheckedTrace permissions t s) (live : StrictFrame b e s)
    (target : s.pc = coreAMD64SecpParseCompactBase) (sp : s.regs 4 = derSP - 8)
    (link : readLE s.mem (derSP - 8) 8 = strictLink reset)
    (ctx : s.regs 7 = coreAMD64SecpContextBase) (dst : s.regs 6 = verifySP + 64)
    (src : s.regs 2 = derSP) (len : input.length = 64) (data : FieldAt s.mem derSP input) :
    StrictRequest reset input b e t s := by
  have images := (source.afterVerifier (nestedFrame entry.frame live.frame)).parsers size
  refine ⟨path, ⟨target, images.compact, ⟨ctx, images.context⟩,
    ⟨live.thread.2, by rw [sp]; decide⟩, ?_, ?_, ?_, ?_, ?_⟩, live, sp, dst, src, len⟩
  · rw [sp]
    refine ⟨link, readable (by decide), ?_⟩
    cases reset <;> decide
  · rw [sp]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  · rw [dst]
    exact writable (by decide) (by decide)
  · rw [src]
    exact ⟨by rw [len]; exact readable (by decide), data⟩
  rw [dst, src, sp, len]
  exact ⟨separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide)⟩

/-- The compact request reads exactly these 64 bytes at incoming RDX. -/
theorem StrictRequest.bytes (h : StrictRequest reset input b e t s) :
    ShaReply.argument s.mem (s.regs 2) 64 = input :=
  ShaReply.reads (by rw [h.args.2.2]; rfl) (by rw [h.args.2.2]; decide) h.request.source.2

/-- Every such request admits a response under the existing compact
contract, whether the significant values fit the order or overflow. -/
theorem StrictRequest.reply (h : StrictRequest reset input b e t s)
    (sig : Nat → Nat → Vector UInt8 64) : ∃ u, PairReply sig s u := by
  obtain ⟨ok, size⟩ := compactResult sig h.args.2.2
  obtain ⟨u, post⟩ := ParserReply.realize s h.request.aligned.1 (compactCode input)
    (compactOutput sig input) size
  refine ⟨u, _, _, ?_, post⟩
  rw [h.bytes]
  exact ok

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
