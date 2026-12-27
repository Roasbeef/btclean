import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxBaseSize
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Leaf
import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.BtcdTypes
import BtcLean.Impl.ISA.RV64.Chain.MerkleTypes
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The id of a transaction in btcd on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx}

/-- The function has stored a new hash in the word at `cell`. -/
def NewHash (G : Program) (m : Memory) (cell : Word) (h : Hash256) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Fresh G m heap [] (q 10, 32) ∧ Owned G.p.readable G.p.writable 8 (q 10, 32) ∧
    readLE heap cell 8 = q 10 ∧ Symbolic.Bytes heap (q 10) h.bytes

set_option maxRecDepth 65536 in
/-- Tx.Hash without the stored bytes of the transaction. -/
theorem leads_txHash_plain (rt : Runtime G) (msg : MessageLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (types : BtcdTypes S)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 8)] [] (G.deep + 240) (2 * G.fee))
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8))
    (cell : Owned G.p.readable G.p.writable 8 (r 10 + 8#64, 8))
    (shown : Shown G.p.readable 8 (r 10, 64)) (one : Within S.I (r 10, 8))
    (two : Within S.I (r 10 + 40#64, 24)) (far : Apart (r 2 + 8#64, 8) (r 10, 64))
    (none : readLE m (r 10 + 8#64) 8 = 0#64) (raw : readLE S.start (r 10 + 40#64) 8 = 0#64)
    (at_ : TxAt G S (S.data (r 10)) tx) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxHashBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 8#64, 8)] (2 * G.fee)
        (NewHash G m (r 10 + 8#64) tx.txid)) := by
  have own : Within S.I (0x4e33c0#64, 48) := types.hash.own
  have size : readLE S.start 0x4e33c0#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have flag := rt.flag
  go_start 240
  go_run
  go_call rt.newObject _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  go_run
  refine leads_have (fun heap => Message G S heap [(r 2 + 18446744073709551376#64, 240)]
    (r 2 + 18446744073709551584#64) (Serialize.Codec.encode tx.body)) ?_ fun value => ?_
  · refine .stripped tx ?_ (by region) (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
      exact at_
  go_call msg.doubleHash _ _ _ [(r 2 + 18446744073709551376#64, 240)]
    (Serialize.Codec.encode tx.body) with u heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  go_run 162
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run 244
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run 326
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run
  go_meet 0x2b9036 [5 ↦ r 10, 10 ↦ q 10] with v heap
  go_run
  go_return
  have out : v 10 = q 10 := by with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [↓readPut, out] using made _ (by simp)
  · simpa only [↓readPut, out] using obj
  · simp only [↓readPut, out, readMemory]
  · simpa only [↓readPut, out] using hash.same len (by region)

/-- The function has stored the hash in the object at `o` and the word at `cell`.
The flag at `f` is still there. -/
def Stored (b o f : Word) (tx : Tx) (h : Hash256) (q : Nat → Word) (heap : Memory) : Prop :=
  q 10 = o ∧ readLE heap (b + 8#64) 8 = o ∧ Symbolic.Bytes heap o h.bytes ∧
    readLE heap (b + 24#64) 8 = f ∧ readLE heap f 1 = if carries tx then 1#64 else 0#64

/-- The storage of Tx.Hash with the stored bytes. The function was entered with the
stack pointer `a`. The structure btcutil.Tx is at `b`, the new hash at `o` and the
flag at `f`. -/
structure HashRoom (G : Program) (a b o f : Word) : Prop where
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (a + 18446744073709551376#64, 240)
  /-- The argument. -/
  spill : Owned G.p.readable G.p.writable 8 (a + 8#64, 8)
  /-- The hash. -/
  obj : Owned G.p.readable G.p.writable 8 (o, 32)
  /-- The frame meets no other range. -/
  frame_away : Away (a + 18446744073709551376#64, 240) [(a + 8#64, 8), (b + 8#64, 24)]
  /-- The argument does not. -/
  spill_away : Away (a + 8#64, 8) [(b + 8#64, 24)]
  /-- The hash does not. -/
  obj_away : Away (o, 32) [(a + 18446744073709551376#64, 240), (a + 8#64, 8), (b + 8#64, 24)]
  /-- The flag does not. -/
  flag_away : Away (f, 1)
    [(o, 32), (a + 18446744073709551376#64, 240), (a + 8#64, 8), (b + 8#64, 24)]

/-- The ranges that the end of the function writes. -/
abbrev hashRanges (a b o : Word) : List (Word × Nat) :=
  [(o, 32), (a + 18446744073709551376#64, 240), (a + 8#64, 8), (b + 8#64, 8)]

variable {u : Nat → Word} {start : Memory} {writes new : List (Word × Nat)} {cost k : Nat}
  {b o f pc : Word} {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash with the stored bytes of a transaction without witnesses. -/
theorem leads_txHash_whole (rt : Runtime G) (msg : MessageLibrary G)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551376#64) G.deep
      (hashRanges (u 2) b o) ((b + 24#64, 8) :: (f, 1) :: hashRanges (u 2) b o) new k m)
    (room : HashRoom G (u 2) b o f) (box : BoxAt G S b tx) {cap : Nat}
    (raw : RawAt G S (b + 40#64) (Serialize.Codec.encode tx) cap)
    (top : r 2 = u 2 + 18446744073709551376#64) (thread : r 27 = G.thread)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0)
    (back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1)
    (self : readLE m (u 2 + 8#64) 8 = b) (at5 : r 5 = b)
    (place : readLE m (u 2 + 18446744073709551600#64) 8 = o)
    (flag : readLE m (b + 24#64) 8 = f)
    (bit : readLE m f 1 = if carries tx then 1#64 else 0#64)
    (enough : G.fee ≤ k)
    (none : carries tx = false) (small : tx.strippedSize < 2 ^ 32)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G start heap [] s) → Stored b o f tx tx.txid q heap →
      out q heap) :
    Leads G.p G.lib ⟨0x2b91d8#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  unfold hashRanges at now
  obtain ⟨frame, spill, obj, fa, sa, oa, ga⟩ := room
  have barrier := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  obtain ⟨shown, cells, own, own', -, -⟩ := box
  obtain ⟨text, -, len, -, -, -⟩ := raw
  simp only [BitVec.add_assoc, addLiterals] at len
  rw [encode_plain none] at text len
  have size : (Serialize.Codec.encode tx.body).length = tx.strippedSize := rfl
  have shownText := text.shown
  have ownText := text.own
  go_hold own'
  go_hold ownText
  go_run
  refine leads_have (fun heap => Message G S heap [(u 2 + 18446744073709551376#64, 240),
    (b + 40#64, 24), (readLE S.start (b + 40#64) 8, (Serialize.Codec.encode tx.body).length)]
    (u 2 + 18446744073709551536#64) (Serialize.Codec.encode tx.body)) ?_ fun value => ?_
  · refine .boxed b (readLE S.start (b + 40#64) 8) _ ?_ ?_ ?_ ?_ (size ▸ small) (by region)
      (by region) shownText (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · simp only [readMemory]
    · simp only [readMemory]
    · exact text.bytes (now.stores (by region)).world.still
  go_call msg.doubleHash _ _ _ [(u 2 + 18446744073709551376#64, 240), (b + 40#64, 24),
    (readLE S.start (b + 40#64) 8, (Serialize.Codec.encode tx.body).length)]
    (Serialize.Codec.encode tx.body) with v heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  go_run 884
  go_copy heap
  replace hash := hash.copy len.le copy
  go_run
  go_meet 0x2b9264 [5 ↦ b, 10 ↦ o] with w heap
  go_run
  go_return
  have out : w 10 = o := by with_reducible assumption
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut, out]
  · simp only [↓readPut, out, readMemory]
  · exact hash.same len (by region)
  · simp only [readMemory]
  · simp only [readMemory, bit]

end BtcLean.Impl.ISA.RV64.Chain
