import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictStaged
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPairReply

/-!
  # One RV64 dispatch rule for both compact calls

  The two compact calls have distinct links. Their argument,
  image, separation and saved-state obligations coincide.

  Checked claims:
  * Every measured compact pair supplies a complete request and admits a response.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {script signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.SecpParse (CompactResult compactResult compactCode compactBody compactField_length
  retained_bound reset_digits)
variable {reset : Bool} {z y : State}

/-- The ordinary compact call resumes at the code test. The call
that follows the eight clearing stores resumes at success. -/
def resumeAt (reset : Bool) : Word :=
  coreRV64ParseDerLaxBase + if reset then 392 else 564

/-- A reached compact parser invocation records the actual checked
call, its measured pair and the exact resume address. -/
structure Request (reset : Bool) (left right : List UInt8) (a e f : State) : Prop where
  /-- This checked trace reaches the linked service. -/
  path : CheckedTrace permissions e f
  /-- The service receives both fields in their supplied order. -/
  request : ParserRequest f coreRV64SecpParseCompactBase (resumeAt reset)
    coreRV64SecpParseCompact (left ++ right)
  /-- The destination is the original caller's signature object. -/
  dest : f.regs 11 = sigObject
  /-- The context slot and temporary array survive a possible retry. -/
  held : PairHeld a.regs f.regs
  /-- The saved words and guard remain intact. -/
  saved : DerSaved a.regs f.mem
  /-- No writes escape the scratch and destination. -/
  frame : DerWrites a.mem f.mem

/-- The reached service receives the exact concatenated compact bytes. -/
theorem Request.input (call : Request reset left right a e f)
    (pair : Pair32 body left right) :
    ShaReply.argument f.mem (f.regs 12) 64 = left ++ right := by
  have len := pair.split.1
  exact ShaReply.reads (by rw [len]; rfl) (by omega) call.request.source.2

/-- Each well-sized compact request admits a concrete parser reply. -/
theorem Request.reply (call : Request reset left right a e f)
    (pair : Pair32 body left right) (sig : Nat → Nat → Vector UInt8 64) :
    ∃ g, PairReply sig f g := by
  obtain ⟨ok, len⟩ := compactResult sig pair.split.1
  obtain ⟨g, post⟩ := ParserReply.realize f (compactCode (left ++ right)) _ len
  exact ⟨g, _, _, by rw [call.input pair]; exact ok, post⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At either call the linked image and the actual arguments establish
all access, alignment, separation and byte obligations of the service. -/
theorem request (installed : ScriptImage script f.mem) (size : script.length ≤ 10000)
    (path : CheckedTrace permissions e f) (pc : f.pc = coreRV64SecpParseCompactBase)
    (link : f.regs 1 = resumeAt reset) (ctx : f.regs 10 = coreRV64SecpContextBase)
    (dst : f.regs 11 = sigObject) (src : f.regs 12 = derInput)
    (held : PairHeld a.regs f.regs) (saved : DerSaved a.regs f.mem)
    (frame : DerWrites a.mem f.mem) (len : (left ++ right).length = 64)
    (bytes : Core.ScriptRange f.mem derInput (derInput + 64) (left ++ right)) :
    Request reset left right a e f := by
  have ex := (installed.pubKey size).2.2.2
  refine ⟨path, ⟨pc,
    ⟨(installed.crypto size).2.1, executable .secpParseCompact (by decide +kernel)⟩,
    ⟨link, ?_⟩, ⟨ctx, (installed.context size).2.2⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩,
    dst, held, saved, frame⟩
  · cases reset
    · exact ⟨by decide, ex.2.field 564 2 (by decide)⟩
    exact ⟨by decide, ex.2.field 392 2 (by decide)⟩
  · rw [held.1.1]
    exact ⟨by decide, by decide, writable (by decide) (by decide)⟩
  · rw [dst]
    exact writable (by decide) (by decide)
  · rw [src, len]
    exact readable (by decide)
  · rw [src]
    exact bytes.contents
  · rw [held.1.1, dst, src, len]
    exact ⟨away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
