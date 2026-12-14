import BtcLean.Impl.ISA.X86.EngineWitnessHashContext

/-!
  # The first three x86-64 key-hash stack entries

  Checked claims:
  * The two original script slices and computed digest occupy
    the same slots after a checked step preserving the prefix.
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

variable {heap next : Memory}

/-- Both original pushes and the computed digest occupy the first
three slots. The stack may have more entries above the digest. -/
structure HashItems (heap : Memory) (sig : List UInt8) (signature key : Script.Token) : Prop where
  /-- The first scriptSig item retains every byte. -/
  first : PushItem permissions heap (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The second scriptSig item retains the key bytes. -/
  second : PushItem permissions heap (window 2) 0xc000 sig.length
    signature.byteSize sig.length 1 key
  /-- The digest slot designates the twenty-byte allocation. -/
  header : SliceAt heap (StackPush.slot (window 2) 2) (window 4) 20 20
  /-- Its bytes are HASH160 of the actual key. -/
  digest : DigestAt heap (window 4) key

/-- Publication establishes the three live entries. -/
theorem PublishedStack.items (view : PublishedStack m heap sig signature key) :
    HashItems heap sig signature key :=
  ⟨view.first, view.second, view.top, view.digest⟩

/-- Preserving the first three headers, script and result allocation
keeps the represented entries, including all their backing bytes. -/
theorem HashItems.transfer (items : HashItems heap sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (before : Core.Heap.Preserved live old 296 m heap)
    (after : Core.Heap.Preserved live old 296 m next)
    (prior : ∀ off n : Nat, off + n ≤ 72 →
      readLE next (window 2 + word off) n = readLE heap (window 2 + word off) n)
    (result : ∀ j : Nat, j < 20 → next (window 4 + word j) = heap (window 4 + word j)) :
    HashItems next sig signature key := by
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have item {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (entry : PushItem permissions heap (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions next (window 2) 0xc000 sig.length pos sig.length j token := by
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      before after (fun off n fits => prior off n (by omega))
    rw [raw] at extend
    exact extend entry
  exact ⟨item (by decide) items.first, item (by decide) items.second,
    ⟨(prior 48 8 (by decide)).trans items.header.1,
      (prior 56 8 (by decide)).trans items.header.2.1,
      (prior 64 8 (by decide)).trans items.header.2.2⟩,
    fun j hj => (result j (hj.trans_le (Hash160.hash160_length _).le)).trans (items.digest j hj)⟩

/-- A push that preserves the first three headers keeps all three
items, since its writes cannot change the digest allocation. -/
theorem HashItems.keep (items : HashItems heap sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (before : Core.Heap.Preserved live old 296 m heap)
    (after : Core.Heap.Preserved live old 296 m next)
    (prior : ∀ off n : Nat, off + n ≤ 72 →
      readLE next (window 2 + word off) n = readLE heap (window 2 + word off) n)
    (frame : PushFrame (child old) (window 0) (window 2) heap next) :
    HashItems next sig signature key := by
  have result (j : Nat) (hj : j < 20) : next (window 4 + word j) = heap (window 4 + word j) := by
    have miss (a : Word) (n : Nat) (bound : a.toNat + n ≤ (window 4).toNat) :
        DisjointRead a n (window 4 + word j) 1 :=
      (show DisjointRead a n (window 4) 20 from
        separate (bound.trans (by decide)) (by decide) (.inl bound)).field j 1 hj
    have eq := frame _ _ (miss _ _ (by decide)) (miss _ _ (by decide))
      (miss _ _ (by decide)) (miss _ _ (by decide)) (miss _ _ (by decide))
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate, word] using congrArg (BitVec.truncate 8) eq
  exact items.transfer src before after prior result

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
