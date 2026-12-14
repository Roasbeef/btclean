import BtcLean.Impl.ISA.X86.EngineWitnessHashWrites

/-!
  # The three active x86-64 stack items after HASH160

  Checked claims:
  * Both original scriptSig slots and every payload byte survive.
  * The third slot points to the exact HASH160 of the key.
  * The saved links and two-operation charge remain intact.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {heap : Memory}

/-- The stack holds the two original unlocking pushes and the
new digest in order, with the outer links and engine fields intact. -/
structure PublishedStack (m heap : Memory) (sig : List UInt8) (signature key : Script.Token) :
    Prop where
  /-- Earlier text and script reads remain live. -/
  kept : Core.Heap.Preserved live old 296 m heap
  /-- All return addresses needed by the enclosing callers survive. -/
  links : HashLinks heap
  /-- Both locking operations have been charged. -/
  charge : readLE heap (window 0 + 376) 8 = 2
  /-- The current script remains the locking script. -/
  index : readLE heap (window 0 + 160) 8 = 1
  /-- The stack now contains three entries. -/
  head : SliceAt heap (window 0 + 288) (window 2) 3 1003
  /-- The first push and its original backing bytes remain intact. -/
  first : PushItem permissions heap (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The second push still points at the public key in scriptSig. -/
  second : PushItem permissions heap (window 2) 0xc000 sig.length
    signature.byteSize sig.length 1 key
  /-- The allocated result is the new top item. -/
  top : SliceAt heap (StackPush.slot (window 2) 2) (window 4) 20 20
  /-- Its contents agree with the specified digest of the original key. -/
  digest : DigestAt heap (window 4) key

/-- The stack stores miss every byte of the copied digest. -/
theorem DigestAt.published (result : DigestAt heap (hashFrame + 296) key) :
    DigestAt (KeyHash.published heap) (window 4) key := by
  have depth : DisjointRead (window 0 + 296) 8 (window 4) 20 :=
    separate (by decide) (by decide) (by decide)
  have slot : DisjointRead (StackPush.slot (window 2) 2) 24 (window 4) 20 :=
    separate (by decide) (by decide) (by decide)
  intro j hj
  have bound := hj.trans_le (Hash160.hash160_length _).le
  have eq := StackPush.read (vm := window 0) (depth.field j 1 bound) (slot.field j 1 bound)
    (digestTransfer heap (hashFrame + 296) (window 4)) (window 4) 20 20
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (result.transfer (window 4) j hj)
  simpa [KeyHash.published, BitVec.zeroExtend, BitVec.truncate, word] using
    congrArg (BitVec.truncate 8) eq

/-- The copy, depth update and three slice stores realize the new
stack while retaining both original scriptSig items. -/
theorem HashLive.publish (data : HashLive m heap sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (links : HashLinks heap) (digest : DigestAt heap (hashFrame + 296) key) :
    PublishedStack m (published heap) sig signature key := by
  have kept := publishedKept data.kept
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have item {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (before : PushItem permissions heap (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions (published heap) (window 2) 0xc000 sig.length
        pos sig.length j token := by
    have array : RV64.Span (prior 4) (window 2) 48 := priorSpan (by decide)
    have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have older := StackPush.previous (window 2) (d := 2) (slots := 1003) (by decide) (by decide)
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      data.kept kept (fun off n fits => publishedRead (array.field off n (by omega))
        (depth.field off n (by omega)) (older.field off n (by omega)) heap)
    rw [raw] at extend
    exact extend before
  obtain ⟨head, top⟩ := publishedHeader data.head
  refine ⟨kept, links.keep (fun _ _ held _ => publishedLower held _), ?_, ?_,
    head, item (by decide) data.first, item (by decide) data.second, top, digest.published⟩
  · exact (publishedRead (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) heap).trans data.charge
  exact (publishedRead (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)) heap).trans data.index

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
