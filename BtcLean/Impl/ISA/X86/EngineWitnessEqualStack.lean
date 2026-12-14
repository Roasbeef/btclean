import BtcLean.Impl.ISA.X86.EngineWitnessEqualBack

/-!
  # The x86-64 OP_EQUALVERIFY frame and comparison slice

  Checked claims:
  * Both input items retain their headers and backing bytes.
  * The result header has length and capacity one or zero. The
    nonempty case stores the actual byte one.
  * The enclosing wrapper retains its engine, opcode and caller link.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (priorSpan)

variable {s t post : State} {bit : Bool}

/-- The depth, previously occupied entries and updated top item are
visible together after opcodeEqual returns. -/
structure EqualStack (m heap : Memory) (sig : List UInt8)
    (signature key : Script.Token) (bit : Bool) : Prop where
  /-- The two original script slices and code remain protected. -/
  kept : Core.Heap.Preserved live old 296 m heap
  /-- The array now contains three items. -/
  main : SliceAt heap (window 0 + 288) (window 2) 3 1003
  /-- The first push still contains the signature bytes. -/
  first : PushItem permissions heap (window 2) 0xc000 sig.length 0 sig.length 0 signature
  /-- The second push still contains the public key bytes. -/
  second : PushItem permissions heap (window 2) 0xc000 sig.length
    signature.byteSize sig.length 1 key
  /-- The third slot holds the comparison slice. -/
  top : SliceAt heap (StackPush.slot (window 2) 2) (boolPtr bit) (boolLen bit) (boolLen bit)
  /-- A match placed one at the actual allocation. -/
  one : bit = true → heap (window 6) = 1

/-- The four stores replace only the retired digest slot, leaving
the two preceding headers and the optional true byte intact. -/
theorem PlacedEqual.stack
    (run : PlacedEqual bit t post) (enc : Encoded bit s t)
    (head : SliceAt s.mem (window 0 + 288) (window 2) 2 1003)
    (items : HashItems s.mem sig signature key)
    (src : ParseInput permissions live m old 0x6000 0xc000 (word sig.length) sig)
    (before : Core.Heap.Preserved live old 296 m s.mem) :
    EqualStack m post.mem sig signature key bit := by
  have after := run.kept enc before
  have raw : (word sig.length).toNat = sig.length := by
    have bound := lt_of_le_of_lt src.fits src.limit
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have preserve {j pos : Nat} {token : Script.Token} (bound : j < 2)
      (item : PushItem permissions s.mem (window 2) 0xc000 sig.length pos sig.length j token) :
      PushItem permissions post.mem (window 2) 0xc000 sig.length pos sig.length j token := by
    have depth : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have link : DisjointRead (equalFrame + 288) 8 (window 2) 48 :=
      separate (by decide) (by decide) (by decide)
    have older := StackPush.previous (window 2) (d := 2) (slots := 1003) (by decide) (by decide)
    have arr := priorSpan (a := window 2) (i := 6) (n := 48) (by decide)
    have keep (off n : Nat) (fit : off + n ≤ 48) :
        readLE t.mem (window 2 + word off) n = readLE s.mem (window 2 + word off) n := by
      rw [enc.mem]
      exact boolHeap_keep _ _ (arr.field off n fit) (link.field off n fit)
    have extend := fun h => PushItem.keep (token := token) (pos := pos) (d := j) h src
      before after (fun off n fits => (run.readAt (depth.field off n (by omega))
        (older.field off n (by omega))).trans
        (keep off n (by omega)))
    rw [raw] at extend
    exact extend item
  have fields := StackPush.fields (d := 2) (slots := 1003) (enc.header head)
    (separate (by decide) (by decide) (by decide)) (boolPtr bit) (boolLen bit) (boolLen bit)
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := id run
  rw [← mem] at fields
  refine ⟨after, fields.1, preserve (by decide) items.first, preserve (by decide) items.second,
    fields.2, ?_⟩
  intro yes
  have same := run.readAt (a := window 6) (n := 1)
    (separate (by decide) (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte, enc.mem, yes] at same
  have one : boolHeap s.mem true (window 6) = 1 := rfl
  rw [one] at same
  simpa using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
