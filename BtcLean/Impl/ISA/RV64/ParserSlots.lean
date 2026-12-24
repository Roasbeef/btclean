import BtcLean.Impl.ISA.RV64.ParserEntered

/-!
  # The frame of the RV64 signature parser

  The parser keeps its arguments and the hash type in its frame during its
  calls.

  Checked claims:
  * The inputs pass to a callee, and every step keeps them.
  * The frame survives a call that leaves it alone above the argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure keyParses signatureParses)

set_option maxRecDepth 32768

/-- The frame of the parser during its calls. -/
structure Slots (a : StackArea) (vm : Word) (q : Args) (keyLen sigLen : Nat) (method : UInt8)
    (up : Word) (m : Memory) : Prop where
  /-- The saved link. -/
  link : readLE m (a.sp + 0) 8 = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's own link. -/
  outer : readLE m (a.sp + 80) 8 = up
  /-- The hash type. -/
  method : (readLE m (a.sp + 44) 4).truncate 32 = method.toBitVec.zeroExtend 32
  /-- The public key. -/
  keyAt : readLE m (a.sp + 88) 8 = q.key ∧ readLE m (a.sp + 96) 8 = word keyLen ∧
    readLE m (a.sp + 104) 8 = word q.keyCap
  /-- The signature without its hash type. -/
  derAt : readLE m (a.sp + 112) 8 = q.sig ∧ readLE m (a.sp + 48) 8 = word (sigLen - 1) ∧
    readLE m (a.sp + 128) 8 = word q.sigCap
  /-- The engine. -/
  engine : readLE m (a.sp + 136) 8 = vm

variable {p : Permissions} {lib : Library} {H : GoHeap} {V : Service} {a : StackArea}
  {thread vm up : Word} {flags : Script.Flags} {q : Args} {sig key : List UInt8} {method : UInt8}
  {m heap : Memory} {spent more k d n keyLen sigLen : Nat} {s t : State}

/-- The signature is not empty. -/
theorem Sizes.pos (sizes : Sizes q sig key method) : 0 < sig.length :=
  List.length_pos_of_ne_nil fun nil => by
    have last := sizes.last
    rw [nil] at last
    contradiction

/-- The inputs pass to a callee. -/
theorem Inputs.callee (inputs : Inputs p H V a thread vm flags q sig key m) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    Inputs p H V (a.callee k d n) thread vm flags q sig key m where
  toWorld := inputs.toWorld.callee held deep fits
  image x mem := ⟨(inputs.image x mem).1.callee held deep fits, (inputs.image x mem).2⟩
  keyAt := inputs.keyAt.callee held deep fits
  sigAt := inputs.sigAt.callee held deep fits

/-- Every step keeps the inputs. -/
theorem Inputs.after (inputs : Inputs p H V a thread vm flags q sig key m)
    (place : Place p H a thread vm) (step : a.Step H spent m heap) :
    Inputs p H V a thread vm flags q sig key heap where
  toWorld := inputs.toWorld.after place step
  image x mem := ⟨(inputs.image x mem).1.after step,
    (step.byte (inputs.image x mem).1).trans (inputs.image x mem).2⟩
  keyAt := inputs.keyAt.after step
  sigAt := inputs.sigAt.after step

/-- A callee leaves the frame above its argument slots alone, and the saved
link below them. -/
def Keeps (a : StackArea) (m heap : Memory) : Prop :=
  ∀ i < 144, i < 8 ∨ 32 ≤ i → heap (a.sp + word i) = m (a.sp + word i)

/-- Reads of the kept part of the frame. -/
theorem Keeps.read (keeps : Keeps a m heap) {off width : Nat}
    (part : off + width ≤ 8 ∨ 32 ≤ off) (fits : off + width ≤ 144) :
    readLE heap (a.sp + word off) width = readLE m (a.sp + word off) width := by
  have eq := read_copied (dst := a.sp + word off) (src := a.sp + word off) (size := width)
    (off := 0) (n := width) (m := m) (heap := heap) (fun i hi => by
      rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
      exact keeps _ (by omega) (by omega)) (by omega)
  simpa [word] using eq

/-- The frame survives a call. -/
theorem Slots.after (slots : Slots a vm q keyLen sigLen method up m) (keeps : Keeps a m heap) :
    Slots a vm q keyLen sigLen method up heap where
  link := (keeps.read (off := 0) (by decide) (by decide)).trans slots.link
  outer := (keeps.read (off := 80) (by decide) (by decide)).trans slots.outer
  method := by
    rw [show readLE heap (a.sp + 44) 4 = _ from
      keeps.read (off := 44) (width := 4) (by decide) (by decide)]
    exact slots.method
  keyAt := ⟨(keeps.read (off := 88) (by decide) (by decide)).trans slots.keyAt.1,
    (keeps.read (off := 96) (by decide) (by decide)).trans slots.keyAt.2.1,
    (keeps.read (off := 104) (by decide) (by decide)).trans slots.keyAt.2.2⟩
  derAt := ⟨(keeps.read (off := 112) (by decide) (by decide)).trans slots.derAt.1,
    (keeps.read (off := 48) (by decide) (by decide)).trans slots.derAt.2.1,
    (keeps.read (off := 128) (by decide) (by decide)).trans slots.derAt.2.2⟩
  engine := (keeps.read (off := 136) (by decide) (by decide)).trans slots.engine

end BtcLean.Impl.ISA.RV64.SigParse
