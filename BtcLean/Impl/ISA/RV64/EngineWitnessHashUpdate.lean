import BtcLean.Impl.ISA.RV64.EngineWitnessHashPlace

/-!
  # Effects of the RV64 handler's digest publication

  Checked claims:
  * Only the digest object, the third header and the depth can change.
  * Both original slot headers and all protected data survive.
  * The third header contains the address of the copied digest and
    its length and capacity are twenty.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c : State}


/-- Publication preserves all reads outside the three writes' regions. -/
theorem HashUpdate.keep (change : HashUpdate m heap)
    (digest : DisjointRead (window 4) 20 base n)
    (depth : DisjointRead (window 0 + 296) 8 base n)
    (item : DisjointRead (StackPush.slot (window 2) 2) 24 base n) :
    readLE heap base n = readLE m base n := by
  obtain ⟨mid, copy, rfl⟩ := change
  exact (StackPush.read depth item mid _ _ _).trans (copy.1 _ _ digest)

/-- The three written regions all lie outside the initial live set. -/
theorem HashUpdate.kept (change : HashUpdate m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  have alloc (i : Nat) (hi : i ≤ 6) (n : Nat) (fit : n ≤ 0x10000) :
      Allocated permissions live old (window i) n :=
    Before.allocate (fun _ h => h.1.trans_le (by rw [address hi]; omega)) hi fit
  intro a n held _
  exact change.keep ((alloc 4 (by decide) 20 (by decide)).apart held)
    (((alloc 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))
    (((alloc 2 (by decide) 72 (by decide)).apart held).storeField 48 24 (by decide))

/-- Both unlocking headers are below the publication slot. -/
theorem HashUpdate.slots (change : HashUpdate m heap) : PriorSlots (window 2) 2 m heap := by
  have distinct : DisjointRead (window 4) 20 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have engine : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have earlier := StackPush.previous (window 2) (show 2 < 1003 by decide) (by decide)
  intro j hj off fit
  apply change.keep
  · simpa [StackPush.slot, word] using
      (distinct.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  · simpa [StackPush.slot, word] using
      (engine.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  · simpa [StackPush.slot, word] using
      (earlier.field (24 * j) 24 (by omega)).field off.toNat 8 fit

/-- The engine now has three items and the top slot points at the
allocated twenty-byte array. -/
theorem HashUpdate.fields (change : HashUpdate b.mem heap)
    (before : AfterHash m sig signature key a b) :
    SliceAt heap (window 0 + 288) (window 2) 3 1003 ∧
    SliceAt heap (StackPush.slot (window 2) 2) (window 4) 20 20 := by
  obtain ⟨mid, copy, rfl⟩ := change
  exact StackPush.fields (d := 2) (slots := 1003) (before.head copy.1)
    (separate (by decide) (by decide) (by decide)) _ _ _

/-- Every byte of the published object matches Lean HASH160 on the
selected second unlocking item. -/
theorem HashUpdate.digest (change : HashUpdate b.mem heap)
    (before : AfterHash m sig signature key a b)
    (j : Nat) (hj : j < (Hash160.hash160 key.data).length) :
    heap (window 4 + word j) = (Hash160.hash160 key.data)[j].toBitVec := by
  obtain ⟨mid, copy, rfl⟩ := change
  have depth : Framed mid (storeLE 8 mid (window 0 + 296) 3) (window 0 + 296) 8 :=
    fun _ _ gap => gap.read_store _ _
  have slot := StackPush.framed mid (window 0) (window 2) 2 (window 4) 20 20
  have bound := hj.trans_le (Hash160.hash160_length _).le
  have saved := before.digest j hj
  rw [before.top] at saved
  exact (slot.byte (separate (by decide) (by decide) (by decide)) bound).trans
    ((depth.byte (separate (by decide) (by decide) (by decide)) bound).trans
      ((copy.2 j bound).trans saved))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
