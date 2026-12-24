import BtcLean.Impl.ISA.Core.SecpParse
import BtcLean.Impl.ISA.X86.EvalPubKeyCall
import BtcLean.Impl.ISA.X86.EvalPubKeyTag
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReturned

/-!
  # The x86-64 caller's two secp256k1 parse requests

  The linked key verifier and lax DER parser call different entry
  points. Both use the same context, a 64-byte local destination and
  a measured input buffer. These predicates are obligations at the
  actual call. They contain no parser response.

  Checked claims:
  * The post-loader context pointer and both call sites name the
    pinned objects at zero image bias.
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

/-- The public key verifier reserves 168 bytes below the caller's link. -/
def verifySP : Word := checkerSP - 176

/-- The lax DER parser reserves another 120 bytes below its link. -/
def derSP : Word := verifySP - 128

/-- Resources available at one of the two linked parser entries. -/
structure ParserRequest (s : State) (site link : Word) (image : Array (BitVec 8))
    (input : List UInt8) : Prop where
  /-- The caller entered the named routine. -/
  pc : s.pc = site
  /-- The actual entry bytes are loaded and executable. -/
  text : Mapped site image s.mem ∧ UserSpan permissions.executable site image.size
  /-- The first argument points to the entire relocated, readable context. -/
  context : s.regs 7 = coreAMD64SecpContextBase ∧
    Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded s.mem ∧
    UserSpan permissions.readable coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size
  /-- The ABI requires a clear direction flag and a correctly aligned stack. -/
  aligned : s.directionFlag = false ∧ (s.regs 4).toNat % 16 = 8
  /-- The link is readable and returns to a user address. -/
  saved : readLE s.mem (s.regs 4) 8 = link ∧ UserSpan permissions.readable (s.regs 4) 8 ∧
    link.toNat < 2 ^ 47
  /-- The bounded scratch area below the link is writable. -/
  scratch : 0x27000 ≤ (s.regs 4).toNat ∧
    UserSpan permissions.writable 0x27000 ((s.regs 4).toNat - 0x27000)
  /-- The complete destination is writable. -/
  dest : UserSpan permissions.writable (s.regs 6) 64
  /-- The third argument names exactly the supplied readable input. -/
  source : UserSpan permissions.readable (s.regs 2) input.length ∧
    ∀ j, ∀ hj : j < input.length, s.mem (s.regs 2 + word j) = input[j].toBitVec
  /-- The destination misses both input and return address. -/
  apart : DisjointRead (s.regs 6) 64 (s.regs 2) input.length ∧
    DisjointRead (s.regs 6) 64 (s.regs 4) 8

/-- The verifier passes its own first local object and the checker's copied key. -/
def PublicRequest (key : List UInt8) (s : State) : Prop :=
  ParserRequest s coreAMD64SecpPubKeyParseBase (coreAMD64PubKeyVerifyBase + 138)
    coreAMD64SecpPubKeyParse key ∧
  s.regs 4 = verifySP - 8 ∧ s.regs 6 = verifySP ∧ s.regs 2 = checkerSP + 80 ∧
  s.regs 1 = word key.length

/-- The lax DER parser passes its zeroed input and the verifier's second object. -/
def CompactRequest (s : State) : Prop :=
  ParserRequest s coreAMD64SecpParseCompactBase (coreAMD64ParseDerLaxBase + 83)
    coreAMD64SecpParseCompact zero ∧
  s.regs 4 = derSP - 8 ∧ s.regs 6 = verifySP + 64 ∧ s.regs 2 = derSP

/-- The relative address in each load selects the same context slot.
The two calls enter the linked public-key and compact parsers. -/
theorem parserTargets :
    coreAMD64SecpContextTarget = coreAMD64SecpContextBase ∧
    coreAMD64SecpContextLoaded.size = 208 ∧
    coreAMD64PubKeyVerifyBase + 130 + 7977998 = coreAMD64SecpContextSlotBase ∧
    coreAMD64ParseDerLaxBase + 37 + 7981243 = coreAMD64SecpContextSlotBase ∧
    coreAMD64PubKeyVerifyBase + 138 + 635782 = coreAMD64SecpPubKeyParseBase ∧
    coreAMD64ParseDerLaxBase + 83 + 641373 = coreAMD64SecpParseCompactBase := by decide +kernel

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
