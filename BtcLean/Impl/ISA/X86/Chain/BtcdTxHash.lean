import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.BlockRules.Encoding
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt
import BtcLean.Impl.ISA.X86.Chain.BtcdTypes
import BtcLean.Impl.ISA.X86.Chain.Go.HashWords
import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The id of a transaction in btcd on x86-64

  The method Hash of btcutil.Tx hashes the message for the id. It has the
  message from the transaction or from the stored bytes.

  Checked claims:
  * `leads_txHash_plain`: without stored bytes the function stores the id.
  * `leads_txHash_whole`: with the stored bytes of a transaction without
    witnesses it does, too.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given TxAt BoxAt RawAt Fresh Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {tx : Tx} {f : Flags} {fs : Word}

/-- The function has stored a new hash in the word at `cell`. -/
def NewHash (G : Program) (m : Memory) (cell : Word) (h : Hash256) (q : Nat → Word)
    (heap : Memory) : Prop :=
  Fresh G.base m heap [] (q 0, 32) ∧ Owned (reads G.p) (writes G.p) 8 (q 0, 32) ∧
    readLE heap cell 8 = q 0 ∧ Symbolic.Bytes heap (q 0) h.bytes

set_option maxRecDepth 65536 in
/-- Tx.Hash without the stored bytes of the transaction. -/
theorem leads_txHash_plain (rt : Runtime G) (msg : MessageLibrary G)
    (code : Linked G.p BtcdMerkleAMD64.image m) (types : BtcdTypes S)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 8)] [] (G.deep + 248) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8))
    (cell : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 8))
    (shown : Shown (reads G.p) 8 (r 0, 64)) (one : Within S.I (r 0, 8))
    (two : Within S.I (r 0 + 40#64, 24)) (far : Apart (r 4 + 8#64, 8) (r 0, 64))
    (none : readLE m (r 0 + 8#64) 8 = 0#64) (raw : readLE S.start (r 0 + 40#64) 8 = 0#64)
    (at_ : TxAt G.base S (S.data (r 0)) tx) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 8#64, 8)]
        (2 * G.fee) (NewHash G m (r 0 + 8#64) tx.txid)) := by
  have own : Within S.I (0xa0a820#64, 48) := types.hash.own
  have size : readLE S.start 0xa0a820#64 8 = 32#64 := types.hash.read 0 8 32 (by decide)
  have flag := rt.flag
  xgo_start 240
  xgo_run
  xgo_call rt.newObject _ _ _ _ _ 32 8 with q heap ⟨new, obj, _⟩
  xgo_run
  refine leads_have (fun heap => Message G S heap [(r 4 + 18446744073709551576#64, 16)]
    (r 4 + 18446744073709551576#64) (Serialize.Codec.encode tx.body)) ?_ fun value => ?_
  · refine .stripped tx ?_ (by region) (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
      exact at_
  xgo_call msg.doubleHash _ _ _ _ _ [(r 4 + 18446744073709551576#64, 16)]
    (Serialize.Codec.encode tx.body) with u heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap (q 0) tx.txid.bytes) (by xgo_hash hash with len)
    fun hash => ?_
  xgo_meet 0x77a8a6 [1 ↦ r 0, 0 ↦ q 0] with v heap
  xgo_run
  xgo_return
  have out : v 0 = q 0 := by with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [↓readPut, out] using made _ (by simp)
  · simpa only [↓readPut, out] using obj
  · simp only [↓readPut, readMemory, out]
  · simpa only [↓readPut, out] using hash.same len (by region)

/-- The function has stored the hash in the object at `o` and the word at `cell`.
The flag at `f` is still there. -/
def Stored (b o f : Word) (tx : Tx) (h : Hash256) (q : Nat → Word) (heap : Memory) : Prop :=
  q 0 = o ∧ readLE heap (b + 8#64) 8 = o ∧ Symbolic.Bytes heap o h.bytes ∧
    readLE heap (b + 24#64) 8 = f ∧ readLE heap f 1 = if carries tx then 1#64 else 0#64

/-- The storage of Tx.Hash with the stored bytes. The function was entered with the
registers `u` and the memory `start`. The structure btcutil.Tx is at `b`, the new hash at
`o` and the flag at `f`. -/
structure HashRoom (G : Program) (u : Nat → Word) (start : Memory) (b o f : Word) : Prop where
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (u 4 + 18446744073709551368#64, 248)
  /-- It is on the stack. -/
  below : (u 4 + 18446744073709551368#64).toNat + 8 ≤ G.top
  /-- The return address. -/
  top : Shown (reads G.p) 8 (u 4, 8)
  /-- It is canonical. -/
  link : Canonical (readLE start (u 4) 8)
  /-- The goroutine. -/
  thread : u 14 = G.thread
  /-- The zero register. -/
  zero : u 46 = 0#64 ∧ u 47 = 0#64
  /-- The argument. -/
  spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8)
  /-- The hash. -/
  obj : Owned (reads G.p) (writes G.p) 8 (o, 32)
  /-- The frame meets no other range. -/
  frame_away : Away (u 4 + 18446744073709551368#64, 248)
    [(u 4 + 8#64, 8), (u 4, 8), (b + 8#64, 8), (b + 24#64, 8)]
  /-- Nothing overwrites the return address. -/
  link_away : Away (u 4, 8) [(u 4 + 8#64, 8), (b + 8#64, 8)]
  /-- The argument does not. -/
  spill_away : Away (u 4 + 8#64, 8) [(b + 8#64, 8), (b + 24#64, 8)]
  /-- The hash does not. -/
  obj_away : Away (o, 32) [(u 4 + 18446744073709551368#64, 248), (u 4 + 8#64, 8), (u 4, 8),
    (b + 8#64, 8), (b + 24#64, 8)]
  /-- The flag does not. -/
  flag_away : Away (f, 1) [(o, 32), (u 4 + 18446744073709551368#64, 248), (u 4 + 8#64, 8),
    (b + 8#64, 8)]

/-- The ranges that the end of the function writes. -/
abbrev hashRanges (a b o : Word) : List (Word × Nat) :=
  [(o, 32), (a + 18446744073709551368#64, 248), (a + 8#64, 8), (b + 8#64, 8)]

variable {u : Nat → Word} {start : Memory} {writes_ new : List (Word × Nat)} {cost k : Nat}
  {b o c pc : Word} {g : Flags} {out : (Nat → Word) → Memory → Prop}

/-- The state in the middle of Tx.Hash with the stored bytes. -/
structure HashState (G : Program) (S : Given) (u : Nat → Word) (start : Memory)
    (writes_ new : List (Word × Nat)) (cost k : Nat) (b o c : Word) (tx : Tx)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The storage. -/
  now : Now G.base S ⟨u 4, writes_, cost, start⟩ (u 4 + 18446744073709551368#64) G.deep
    (hashRanges (u 4) b o) ((u 4, 8) :: (b + 24#64, 8) :: (c, 1) :: hashRanges (u 4) b o) new k m
  /-- The function is loaded. -/
  code : Linked G.p BtcdMerkleAMD64.image m
  /-- The registers and the saved words. -/
  mid : Midway G 240 u start r m
  /-- The argument. -/
  self : readLE m (u 4 + 8#64) 8 = b
  /-- The place for the hash. -/
  place : readLE m (u 4 + 18446744073709551592#64) 8 = o
  /-- The pointer to the flag. -/
  flag : readLE m (b + 24#64) 8 = c
  /-- The flag. -/
  bit : readLE m c 1 = if carries tx then 1#64 else 0#64

/-- Name the facts about a part of Tx.Hash. -/
macro (name := hashResumeTactic) "hash_resume " rt:ident room:ident st:ident : tactic => do
  let id := Lean.mkIdent
  `(tactic|
    (obtain ⟨$(id `frame), $(id `below), $(id `top), $(id `link), $(id `thread),
       ⟨$(id `low_zero), $(id `high_zero)⟩, $(id `spill), $(id `obj), $(id `fa), $(id `la),
       $(id `sa), $(id `oa), $(id `ga)⟩ := $room
     obtain ⟨$(id `now), $(id `code), ⟨$(id `top_now), $(id `base_now), $(id `thread_now),
       $(id `low_now), $(id `high_now), $(id `forward_now), $(id `back), $(id `saved)⟩,
       $(id `self), $(id `place), $(id `flag), $(id `bit)⟩ := $st
     have $(id `barrier) := ($rt).flag
     have $(id `still) := ($(id `now)).world.still
     have $(id `skirts) := ($(id `now)).skirts
     try simp only [subLiteral] at $(id `top_now):ident $(id `base_now):ident $(id `saved):ident))

/-- Prove that the state is that of Tx.Hash with the stored bytes. -/
macro (name := hashStateTactic) "hash_state" : tactic => `(tactic|
  refine ⟨by first | with_reducible assumption | go_state, by with_reducible assumption,
    by xgo_midway, ?_, ?_, ?_, ?_⟩ <;>
    first | with_reducible assumption | (simp only [readMemory]; done))

set_option maxRecDepth 65536 in
/-- The end of Tx.Hash with the stored bytes of a transaction without witnesses. -/
theorem leads_txHash_whole (rt : Runtime G) (msg : MessageLibrary G)
    (st : HashState G S u start writes_ new cost k b o c tx r m) (room : HashRoom G u start b o c)
    (box : BoxAt G.base S b tx) {cap : Nat}
    (raw : RawAt G.base S (b + 40#64) (Serialize.Codec.encode tx) cap) (at1 : r 1 = b)
    (enough : G.fee ≤ k) (none : carries tx = false) (small : tx.strippedSize < 2 ^ 32)
    (result : ∀ q heap, (∀ s ∈ new, Fresh G.base start heap [] s) →
      Stored b o c tx tx.txid q heap → out q heap) :
    Leads G.p G.lib ⟨0x77aac5#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  hash_resume rt room st
  obtain ⟨shown, cells, own, own', -, -⟩ := box
  replace shown : Shown (reads G.p) 8 (b, 64) := shown
  replace cells : Owned (reads G.p) (writes G.p) 8 (b + 8#64, 24) := cells
  obtain ⟨text, -, len, -, -, -⟩ := raw
  simp only [BitVec.add_assoc, addLiterals] at len
  rw [encode_plain none] at text len
  have size : (Serialize.Codec.encode tx.body).length = tx.strippedSize := rfl
  have shownText : Shown (reads G.p) 1 _ := text.shown
  have ownText := text.own
  replace now := now.input own'
  replace now := now.input ownText
  replace skirts := now.skirts
  xgo_run
  refine leads_have (fun heap => Message G S heap [(u 4 + 18446744073709551528#64, 16),
    (b + 40#64, 24), (readLE S.start (b + 40#64) 8, (Serialize.Codec.encode tx.body).length)]
    (u 4 + 18446744073709551528#64) (Serialize.Codec.encode tx.body)) ?_ fun value => ?_
  · refine .boxed b (readLE S.start (b + 40#64) 8) _ ?_ ?_ ?_ ?_ (size ▸ small) (by region)
      (by region) shownText (by region) ?_
    · simp only [readMemory]
    · simp only [readMemory, BitVec.add_assoc, addLiterals]
    · simp only [readMemory]
    · simp only [readMemory]
    · exact text.bytes (now.stores (by region)).world.still
  xgo_call msg.doubleHash _ _ _ _ _ [(u 4 + 18446744073709551528#64, 16), (b + 40#64, 24),
    (readLE S.start (b + 40#64) 8, (Serialize.Codec.encode tx.body).length)]
    (Serialize.Codec.encode tx.body) with v heap hash
  have len : tx.txid.bytes.length = 32 := tx.txid.length_val
  change Symbolic.Bytes _ _ tx.txid.bytes at hash
  xgo_run
  refine leads_have (fun heap => Symbolic.Bytes heap o tx.txid.bytes) (by xgo_hash hash with len)
    fun hash => ?_
  xgo_meet 0x77ab31 [1 ↦ b, 0 ↦ o] with w heap
  xgo_run
  xgo_return
  refine result _ _ made ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [↓readPut]
  · simp only [readMemory]
  · exact hash.same len (by region)
  · simp only [readMemory]
  · simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
