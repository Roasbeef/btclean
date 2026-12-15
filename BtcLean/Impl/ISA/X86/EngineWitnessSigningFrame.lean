import BtcLean.Impl.ISA.X86.EngineWitnessSigningBody

/-!
  # Retaining the saved script between the signing headers

  Checked claims:
  * Both temporary areas preserve the script pointer between them.
    The prior caller, transaction and signing code remain intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The two 64-byte headers leave one saved pointer between them.
Writes to higher allocations cannot affect any original readable data. -/
def SigningFrame (m heap : Memory) : Prop :=
  ∀ x n, Span permissions.readable x n →
    DisjointRead (signingSP + 72) 64 x n → DisjointRead (signingSP + 144) 64 x n →
    readLE heap x n = readLE m x n

/-- Two sequences of writes to the allowed areas respect the same bounds. -/
theorem SigningFrame.trans {out : Memory} (first : SigningFrame m heap)
    (second : SigningFrame heap out) : SigningFrame m out :=
  fun x n r left right => (second x n r left right).trans (first x n r left right)

/-- Each high-buffer write preserves all original readable objects. -/
theorem SigningFrame.high {x : Word} (area : CloneSpan x n)
    (change : Framed m heap x n) : SigningFrame m heap :=
  fun _ _ r _ _ => change _ _ (area.avoid r)

/-- The saved executable and transaction source remain available. -/
theorem SigningFrame.kept (held : SigningFrame m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x k read gap
  exact held x k (read.mono (fun _ h => h.1.trans_le (by decide : 0x4000000 ≤ 0x4070000)))
    (outside (by decide) (by decide) read gap) (outside (by decide) (by decide) read gap)

/-- An existing read outside both headers gives the earlier value. -/
theorem SigningFrame.read (held : SigningFrame m heap) {x : Word}
    (hi : x.toNat + n ≤ 0x4070000) (left : DisjointRead (signingSP + 72) 64 x n)
    (right : DisjointRead (signingSP + 144) 64 x n) : readLE heap x n = readLE m x n :=
  held x n ((readable hi).mono (fun _ h => h.2)) left right

/-- Both method words, the script header and all three caller
arguments are outside the two working areas. -/
theorem SigningFrame.slots (held : SigningFrame m heap) (prior : CloneSlots ptr n i method m) :
    CloneSlots ptr n i method heap := by
  have same {x : Word} {k : Nat} (hi : x.toNat + k ≤ 0x4070000)
      (left : (signingSP + 72).toNat + 64 ≤ x.toNat ∨ x.toNat + k ≤ (signingSP + 72).toNat)
      (right : (signingSP + 144).toNat + 64 ≤ x.toNat ∨ x.toNat + k ≤ (signingSP + 144).toNat) :
      readLE heap x k = readLE m x k :=
    held.read hi (separate (by decide) (by omega) left) (separate (by decide) (by omega) right)
  unfold CloneSlots
  simp (disch := decide) only [same]
  exact prior

private theorem spill {off v : Word} (fits : (off - 144).toNat + n ≤ 64)
    (prior : Framed m heap (signingSP + 144) 64) :
    Framed m (storeLE n heap (signingSP + off) v) (signingSP + 144) 64 := by
  have eq : signingSP + 144 + (off - 144) = signingSP + off := by
    rw [BitVec.add_assoc, BitVec.add_comm (144 : Word), BitVec.sub_add_cancel]
  exact eq ▸ (Framed.write (v := v) fits prior)

/-- The register spills are confined to the upper header. -/
theorem signingLocal_frame (z : State) :
    Framed z.mem (signingLocal z.mem signingSP z.regs) (signingSP + 144) 64 := by
  unfold signingLocal
  iterate 8 apply spill (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
