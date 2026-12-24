import BtcLean.Impl.ISA.X86.VerifyUnlockFindMeasure

/-!
  # The scan's two scripts and its nested call area

    The deletion helper reserves 184 bytes below the return address.
  Its calls to the token reader can use another 96 bytes, counting
  the nested link. Both original script objects stay above that area.

  Checked claims:
  * The signature push has a nonzero size and one of the two layouts.
  * Both original scripts and the loaded code survive the measured entry.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

/-- This area starts at the bottom of the token reader's nested frame. -/
def findScratch : Word := findSP - 96

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The helper scans the 25-byte program against the original canonical
push in its active storage, with the physical count in the local object. -/
structure FindObjects (hash signature : List UInt8) (buffer : Word) (m : Memory) : Prop where
  /-- The linked program images and loader state remain available. -/
  source : Source hash m
  /-- The locking script is inline. -/
  length : readLE m (scriptCode + 28) 4 = word 25
  /-- The first argument contains the original locking script bytes. -/
  script : Core.ScriptRange m scriptCode (scriptCode + 25) (Script.payToPubKeyHashScript hash)
  /-- The full pattern fits within the maximum of 520 bytes and its header. -/
  size : 0 < (Script.pushEncoding signature).length ∧ (Script.pushEncoding signature).length ≤ 523
  /-- The second script's physical count selects its active representation. -/
  count : readLE m (pushObject + 28) 4 =
    word (physicalCount (Script.pushEncoding signature).length)
  /-- An external pattern begins at the returned allocation. -/
  data : if (Script.pushEncoding signature).length ≤ 28 then buffer = pushObject
    else buffer = signatureBuffer ∧ readLE m pushObject 8 = signatureBuffer
  /-- Every encoded byte refers to this same signature. -/
  pattern : Core.ScriptRange m buffer (buffer + word (Script.pushEncoding signature).length)
    (Script.pushEncoding signature)

/-- The matched caller supplies the exact two scripts and a nonempty
search pattern, including the final hash-type byte. -/
theorem BuiltPush.objects
    (b : BuiltPush hash signature key ptr address array buffer v u s t done last)
    (limit : signature.length ≤ 520) : FindObjects hash signature buffer last.mem := by
  obtain ⟨count, data⟩ := b.count limit
  refine ⟨b.pushed.source, b.pushed.inlineCode, b.pushed.locking.2,
    ⟨?_, Spend.signatureTotal limit⟩, count, data, b.pushed.returned.bytes⟩
  rw [Spend.signaturePush_length limit]
  split_ifs <;> omega

/-- Writes inside the helper and nested reader area leave the two
input scripts and the static images unchanged. -/
theorem FindObjects.afterFrame {heap : Memory}
    (h : FindObjects hash signature buffer m) (size : hash.length = 20)
    (frame : Scan.Framed m heap findScratch 288) : FindObjects hash signature buffer heap := by
  refine ⟨h.source.after fun a k ext => frame a k (ext.2.storeField 3592 288 (by decide)),
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans h.length,
    h.script.after ?_, h.size, (frame _ _ (separate (by decide) (by decide) (by decide))).trans
      h.count, ?_, h.pattern.after ?_⟩
  · intro i hi
    rw [Spend.keyHashLength size] at hi
    exact frame.byte (separate (by decide) (by decide) (by decide)) hi
  · rw [frame pushObject 8 (separate (by decide) (by decide) (by decide))]
    exact h.data
  intro i hi
  have loc := h.data
  apply frame.byte _ hi
  split at loc
  · rw [loc]
    exact separate (by decide) (by have := h.size.2
                                   rw [show pushObject.toNat = 0x27530 from rfl]; omega)
      (Or.inl (by decide))
  rw [loc.1]
  exact separate (by decide) (by have := h.size.2
                                 rw [show signatureBuffer.toNat = 0x4600000 from rfl]; omega)
    (Or.inl (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
