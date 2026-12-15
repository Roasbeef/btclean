import BtcLean.Impl.ISA.RV64.EngineWitnessSigningFields

/-!
  # Signing frame across both local transfers and the input stores

  The working and temporary headers occupy 136 bytes including the
  intervening pointer. Keep that pointer as a separate read.

  Checked claims:
  * Neither transfer changes the intervening script pointer.
  * Fresh array writes keep all caller slots and original live data.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {n k : Nat} {dst : Word} {r : Nat → Word}

/-- Original readable data outside the headers and the saved pointer
between them retain their previous values. -/
def SigningFrame (m heap : Memory) : Prop :=
  Core.Heap.Preserved permissions.readable (signingSP + 72) 136 m heap ∧
    readLE heap (signingSP + 136) 8 = readLE m (signingSP + 136) 8

/-- The upper and lower transfers preserve the pointer in the gap. -/
theorem SigningFrame.work : SigningFrame m (signingWork m r) := by
  have top := signingBody_frame (m := m) (sp := signingSP) (r := r)
  have low := signingWork_frame (m := m) (r := r)
  constructor
  · intro x k _ gap
    exact (low _ _ (gap.storeField 0 64 (by decide))).trans
      (top _ _ (gap.storeField 72 64 (by decide)))
  exact (low _ _ (separate (by decide) (by decide) (by decide))).trans
    (top _ _ (separate (by decide) (by decide) (by decide)))

/-- The bounds persist through consecutive edits. -/
theorem SigningFrame.trans (left : SigningFrame m heap) (right : SigningFrame heap scratch) :
    SigningFrame m scratch := ⟨left.1.trans right.1, right.2.trans left.2⟩

/-- Writes within a fresh allocation retain all original readable bytes. -/
theorem SigningFrame.array (span : CloneSpan dst n) (change : Framed m heap dst n) :
    SigningFrame m heap :=
  ⟨fun _ _ held _ => change _ _ (span.avoid held),
    change _ _ (span.avoid (readable (by decide)))⟩

/-- No installation or array write can change the original live data. -/
theorem SigningFrame.kept (frame : SigningFrame m heap) :
    Core.Heap.Preserved live old 296 m heap :=
  fun x k held gap => frame.1 _ _ (held.mono (fun _ h => h.1.trans_le (by decide)))
    (outside (by decide) (by decide) held gap)

/-- The saved link, hash method, index and complete script header survive. -/
theorem SigningFrame.slots (frame : SigningFrame m heap) (slots : CloneSlots ptr n i method m) :
    CloneSlots ptr n i method heap := by
  have same {x : Word} {k : Nat} (hi : x.toNat + k ≤ 0x4070000)
      (safe : (signingSP + 72).toNat + 136 ≤ x.toNat ∨ x.toNat + k ≤ (signingSP + 72).toNat) :
      readLE heap x k = readLE m x k :=
    frame.1 x k (readable hi) (separate (by decide) (hi.trans (by decide)) safe)
  unfold CloneSlots
  rw [frame.2]
  simp (disch := decide) only [same]
  exact slots

/-- The actual write barrier remains disabled through both transfers and edits. -/
theorem SigningFrame.disabled {y z : State} (frame : SigningFrame z.mem heap)
    (entry : CloneAt body i method ptr code t c)
    (copied : CloneCopied body i method ptr code c y z) :
    readLE heap btcdRV64Barrier 4 = 0 :=
  (frame.1 _ _ (readable (by decide)) (separate (by decide) (by decide) (by decide))).trans
    (copied.kept.disabled entry)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
