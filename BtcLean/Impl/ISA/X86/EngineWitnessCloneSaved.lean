import BtcLean.Impl.ISA.X86.EngineWitnessCloneTypes

/-!
  # The live caller above the copy helper

  Checked claims:
  * The saved BP, link and source address survive every framed response.
  * Original transaction reads remain available across the same changes.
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

/-- BP, the link into the signing method, and the source pointer
occupy the three slots just above the private area. -/
def CloneHigh (m : Memory) : Prop :=
  readLE m (cloneSP + 232) 8 = signingSP + 240 ∧
  readLE m (cloneSP + 240) 8 = btcdAMD64CalcSignatureHashBase + 148 ∧
  readLE m (cloneSP + 248) 8 = window 0 + 8

/-- No framed activity below BP changes the caller's three saved words. -/
theorem CloneRequest.high (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (frame : CloneFrame b.mem heap) : CloneHigh heap := by
  have get (d : Word) (bound : (cloneSP + d).toNat + 8 ≤ 0x4070000)
      (lo : 0x7000 + (shaScratch cloneSP + 232) ≤ (cloneSP + d).toNat) :
      readLE heap (cloneSP + d) 8 = readLE b.mem (cloneSP + d) 8 :=
    frame _ _ ((readable bound).mono (fun _ h => h.2))
      (separate (by decide) (by omega) (.inl lo))
  have ret := entry.link
  rw [show signingSP = cloneSP + 240 by decide] at ret
  unfold CloneHigh
  erw [get 232 (by decide) (by decide), get 240 (by decide) (by decide),
    get 248 (by decide) (by decide), start.mem]
  have putLink (h : Memory) (v : Word) :
      storeLE 8 h cloneSP v = storeLE 8 h (cloneSP + 0) v := rfl
  rw [putLink]
  unfold cloneInitial cloneClearMem clearPair cloneStartMem
  simp (disch := decide) only [DisjointRead.read_field, readLE_store64, ret, and_self]

/-- Reads above the stack in the original memory, including all
source transaction rows, survive the first request and framed work. -/
theorem CloneRequest.original (start : CloneRequest body a b) (frame : CloneFrame b.mem heap)
    {x : Word} {w : Nat} (lo : 0x9000 ≤ x.toNat) (hi : x.toNat + w ≤ 0x4070000) :
    readLE heap x w = readLE a.mem x w := by
  have safe : DisjointRead cloneSP 256 x w :=
    separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  have link : DisjointRead cloneSP 8 x w := by simpa using safe.storeField 0 8 (by decide)
  rw [frame _ _ ((readable hi).mono (fun _ h => h.2))
      (separate (by decide) (by omega) (.inl (le_trans (by decide) lo))),
    start.mem, link.read_store]
  erw [(safe.storeField 64 8 (by decide)).read_store, cloneInitial_frame _ _ safe]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
