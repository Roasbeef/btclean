import BtcLean.Impl.ISA.RV64.BaseVerifyEntry

/-!
  # The frame of the RV64 base verifier between its calls

  The Verify method saves its link and its receiver and then makes three
  calls. This module states what holds between any two of them.

  Checked claims:
  * A step that spares the saved words keeps them.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (callRemoval callLegacyDigest removalSetup)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key result : List UInt8} {method : UInt8} {m heap base : Memory}
  {spent more size width : Nat} {s t : State} {r : Nat → Word}

/-- What holds between the calls: the saved words are in the frame, and only
the stack area changed. -/
structure Held (H : GoHeap) (S V : Service) (c : Call) (spent : Nat) (m heap : Memory) :
    Prop where
  /-- The return link. -/
  link : readLE heap c.sp 8 = c.back
  /-- The receiver. -/
  ptr : readLE heap (c.sp + 168) 8 = c.ptr
  /-- The slot of the caller's own link is unchanged. -/
  caller : ∀ i < 8, heap (c.sp + word (160 + i)) = m (c.sp + word (160 + i))
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : (c.area S V).Step H spent m heap

/-- A later step that spares the saved words keeps them. -/
theorem Held.after (held : Held H S V c spent m heap) (step : (c.area S V).Step H more heap base)
    (same : ∀ i < 176, i < 8 ∨ 160 ≤ i → base (c.sp + word i) = heap (c.sp + word i)) :
    Held H S V c (spent + more) m base where
  link := by
    have eq := Spend.read_same (a := c.sp) (size := 8) (off := 0) (count := 8)
      (fun i hi => same i (by omega) (.inl hi)) (Nat.le_refl 8)
    simpa [word] using eq.trans (by simpa [word] using held.link)
  ptr := by
    have eq := Spend.read_same (a := c.sp + word 168) (size := 8) (off := 0) (count := 8)
      (m := heap) (heap := base) (fun i hi => by
        rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
        exact same (168 + i) (by omega) (by omega)) (Nat.le_refl 8)
    exact (by simpa [word] using eq : readLE base (c.sp + 168) 8 = _).trans held.ptr
  caller i hi := (same (160 + i) (by omega) (by omega)).trans (held.caller i hi)
  step := held.step.trans step

/-- The method is part of the linked code of the call. -/
theorem main_text :
    (btcdRV64BaseSigVerifierVerifyBase, btcdRV64BaseSigVerifierVerify) ∈ texts := .head _

end BtcLean.Impl.ISA.RV64.BaseVerify
