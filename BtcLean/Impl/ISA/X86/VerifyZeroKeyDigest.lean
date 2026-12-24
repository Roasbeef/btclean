import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashed
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDigest

/-!
  # The original empty-key caller after HASH160

  The hash handler uses two scratch regions and two objects while
  constructing the result. Control returns to +9658 with three
  active slots. The empty copy is still the top item.

  Checked claims:
  * The result is HASH160 of the second push.
  * The original interpreter controls, inputs and full flag spill survive.
  * The saved stack stays separate from the hash output.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {sig hash signature : List UInt8} {address : Word}
  {m scratch : Memory} {back call done ripemd fin result : State}

/-- Both constructors and all four modeled hash responses leave the
interpreter ready to pop the empty key copy. -/
structure ZeroKeyDigested (flags : Script.Flags) (hash signature : List UInt8)
    (s call result : State) : Prop where
  /-- The output vector holds the digest of the empty byte string. -/
  value : ZeroKeyHashed hash signature (Core.SequencePool.headers 4) call result
  /-- Both heap services and all methods are still present. -/
  images : Images result.mem
  /-- The first two occupied slots precede the third payload. -/
  earlier : Core.SequencePool.Earlier live (zeroKeyItems signature)
  /-- R12 still identifies the same locking script. -/
  script : result.regs 12 = s.regs 6
  /-- The original locking invocation supplies the interpreter controls. -/
  control : Control s.regs (readLE call.mem (sp + 108#64) 4) result.mem
  /-- The original invocation still supplies all four CHECKSIG inputs. -/
  inputs : Eval.InputSlots result.mem sp data (s.regs 1) s.regs
  /-- The 32-bit spill contains the full flag projection. -/
  flagsWord : (readLE result.mem (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The P2SH selector, header and original copies remain intact. -/
  saved : ZeroKeySaved flags signature result.mem

/-- The common digest frame transports the exact reached interpreter
and both stack states through each choice of private service scratch. -/
theorem ZeroKeyAtHash.digested (h : ZeroKeyAtHash flags m sig hash signature s t u v)
    (size : hash.length = 20) (writer : ZeroKeyWriter hash signature v back call)
    (sha : RipemdAt [] call done ripemd)
    (ripe : RipemdFinished [] scratch ripemd fin result) :
    ZeroKeyDigested flags hash signature s call result := by
  have hashed := hashedZeroKey ripe sha (writer.live size sha.effects) size
  have frame := writer.frame.extend (ripemd := ripemd) (result := result)
    sha.effects ripe.effects
  obtain ⟨_, _, regs, exit, fields, cursor, stop, main, depth, charged, _, _, _, empty, _⟩ :=
    h.2.1.entry
  obtain ⟨_, _, _, first, _⟩ := h.1.start
  have inputs := digestInputs frame h.2.1.inputs
  refine ⟨hashed, (writer.images.after sha.effects.keeps).after ripe.effects.keeps, first.earlier,
    hashed.saved.1.trans (writer.script.trans regs.2.2),
    Control.after ?_ frame.retained hashed.code, inputs, inputs.2.2.2.trans h.1.lock.flagsWord,
    h.2.1.saved.digest frame h.space⟩
  refine ⟨h.1.lock.call.2.2.2.2.2.1, h.1.lock.call.2.2.2.2.2.2.1, exit, fields,
    cursor, ?_, main, depth, charged, (writer.frame.slot _ _ (by decide) (by decide)).symm, empty⟩
  simpa [size, word] using stop

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
