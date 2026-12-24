import BtcLean.Impl.ISA.X86.VerifyUnlockParserRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingle

/-!
  # The x86-64 public key verifier and parser images

  The checker retains the direct verifier and the full lax DER parser.
  The two primitive entries share a pointer to the context after the
  two zero-bias callback relocations.

  Checked claims:
  * The four executable images, relocated context and its slot all
    come from the same ordered loader after the unlocking script.
  * Writes below the original checker frame leave this source intact.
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

/-- The four linked functions, resolved slot and complete context at
the call boundary, with every instruction and context byte accessible. -/
structure ParserImages (m : Memory) : Prop where
  /-- The linked public key verifier is executable. -/
  verify : Mapped coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify m ∧
    UserSpan permissions.executable coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify.size
  /-- The linked lax DER parser is executable. -/
  der : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m ∧
    UserSpan permissions.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size
  /-- The public key primitive has a distinct executable image. -/
  pub : Mapped coreAMD64SecpPubKeyParseBase coreAMD64SecpPubKeyParse m ∧
    UserSpan permissions.executable coreAMD64SecpPubKeyParseBase coreAMD64SecpPubKeyParse.size
  /-- The compact initializer has a distinct executable image. -/
  compact : Mapped coreAMD64SecpParseCompactBase coreAMD64SecpParseCompact m ∧
    UserSpan permissions.executable coreAMD64SecpParseCompactBase coreAMD64SecpParseCompact.size
  /-- The resolved slot names the exact context object. -/
  slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase ∧
    UserSpan permissions.readable coreAMD64SecpContextSlotBase 8
  /-- The post-loader bytes supply the static context. -/
  context : Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded m ∧
    UserSpan permissions.readable coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size

variable [supplied : Core.CallerMemory (BitVec 64)] {deep : Bool}

/-- All 208 bytes of the relocated context survive the prior caller writes. -/
theorem Source.secpContext (h : Source hash m deep) (size : hash.length = 20) :
    Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded m := by
  obtain ⟨sig, _, _, _, _, _, _, lock, keep⟩ := h
  have init : Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded
      (memory (Script.payToPubKeyHashScript hash)) :=
    Segment.mappedWith (i := imageIndex coreAMD64SecpContextBase)
      (ordered ((Spend.keyHashLength size).le.trans (by decide))) rfl
  have original := (Core.SplitScript.frame
    (memory (Script.payToPubKeyHashScript hash)) sig).mapped
    (Core.SplitScript.apart (by decide)) init
  have safe : ExternalAt deep coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size := by
    refine ⟨⟨held (by decide), ?_, ?_, fun _ => ?_⟩, ?_⟩
    all_goals cases deep <;> exact separate (by decide) (by decide) (by decide)
  intro j hj
  have access : ExternalAt deep (coreAMD64SecpContextBase + BitVec.ofNat 64 j) 1 :=
    ⟨safe.1.field j 1 hj, safe.2.field j 1 hj⟩
  have eq := (keep _ _ access).trans (lock.frame.1 _ _ access.1)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  refine Eq.trans ?_ (original j hj)
  simpa [Split.memory, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The original loader supplies both parser calls and the checker-visible text. -/
theorem Source.parsers (h : Source hash m deep) (size : hash.length = 20) : ParserImages m := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000))
  refine ⟨⟨?_, executable (by decide) (by decide +kernel)⟩,
    ⟨?_, executable (by decide) (by decide +kernel)⟩,
    ⟨?_, executable (by decide) (by decide +kernel)⟩,
    ⟨?_, executable (by decide) (by decide +kernel)⟩,
    ⟨(h.checkerField size (by decide) ?_ rfl).trans parserTargets.1, readable (by decide)⟩,
    h.secpContext size, readable (by decide)⟩
  · exact h.loaded (Segment.mappedWith (i := imageIndex coreAMD64PubKeyVerifyBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  · exact h.loaded (Segment.mappedWith (i := imageIndex coreAMD64ParseDerLaxBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  · exact h.loaded (Segment.mappedWith (i := imageIndex coreAMD64SecpPubKeyParseBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  · exact h.loaded (Segment.mappedWith (i := imageIndex coreAMD64SecpParseCompactBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  exact ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩,
    by cases deep <;> exact separate (by decide) (by decide) (by decide)⟩

/-- Writes in the 1024 bytes below the checker retain its original source. -/
theorem Source.afterVerifier (h : Source hash m deep)
    (frame : Scan.Framed m heap 0x27000 1024) : Source hash heap deep :=
  h.after fun _ _ gap => frame _ _ (gap.2.storeField 2632 1024 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
