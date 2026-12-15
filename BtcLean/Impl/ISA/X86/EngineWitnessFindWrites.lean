import BtcLean.Impl.ISA.X86.EngineWitnessFindAppend

/-!
  # The six x86-64 deletion loop writes

  Checked claims:
  * Saving the cursor, flag, output header and link preserves
    both inputs. The allocator-backed copy leaves all six words
    available to the caller on return.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- These are the two source saves, three destination saves and
actual pushed link before the interval copy. -/
def findLocalsSaved (m : Memory) (idx len : Nat) (changed : Bool) : Memory :=
  findAppend (findBefore m findSP idx (if changed then 1 else 0)) findSP deletedPtr len

/-- The loop touches only its local stack below the outer BP. -/
theorem findLocals_frame :
    Framed m (findLocalsSaved m idx len changed) (findSP - 8) 128 := by
  unfold findLocalsSaved findAppend findBefore
  rw [show findSP + 55 = findSP - 8 + 63 by decide,
    show findSP + 80 = findSP - 8 + 88 by decide,
    show findSP + 64 = findSP - 8 + 72 by decide,
    show findSP + 104 = findSP - 8 + 112 by decide,
    show findSP + 56 = findSP - 8 + 64 by decide]
  intro a k gap
  have lo : DisjointRead findSP 8 a k := gap.storeField 8 8 (by decide)
  rw [lo.read_store]
  erw [(gap.storeField 64 8 (by decide)).read_store,
    (gap.storeField 112 8 (by decide)).read_store, (gap.storeField 72 8 (by decide)).read_store,
    (gap.storeField 88 8 (by decide)).read_store, (gap.storeField 63 1 (by decide)).read_store]

/-- The first two saves cannot modify the original script pointer. -/
theorem FindView.before (view : FindView h bytes m) {flag : Word} :
    readLE (findBefore m findSP idx flag) (findSP + 136) 8 = 0x9000 := by
  unfold findBefore
  iterate 2 rw [DisjointRead.read_store (by apply RV64.EngineWitness.separate <;> decide)]
  exact view.slots.2.2.2.2.1

/-- The original cursor and flag, together with the full updated slice
header, survive every byte written by the runtime. -/
theorem findLocals_read (frame : Framed (findLocalsSaved m idx len changed) heap deletedPtr 25) :
    readLE heap (findSP + 80) 8 = word idx ∧
    readLE heap (findSP + 55) 1 = (if changed then 1 else 0) ∧ FindHeader len heap := by
  unfold Framed at frame
  unfold FindHeader
  unfold findLocalsSaved findAppend findBefore at frame
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [frame, DisjointRead.read_store, readLE_store64, true_and, and_true]
  rw [BtcLean.Impl.Btcd.RiscV.readByte]
  cases changed <;> rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
