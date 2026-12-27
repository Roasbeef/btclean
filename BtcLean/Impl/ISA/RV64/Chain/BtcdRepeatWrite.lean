import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode

/-!
  # The outpoints that the transactions of a block create in btcd on RV64

  For the rule of BIP30, btcd collects the outpoints of all outputs of a block.

  Checked claims:
  * `leads_repeatWrite`: `checkBIP0030` writes one outpoint behind the others.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {u : Nat → Word}
  {n depth k room i j : Nat} {p a c d x v b : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {hs hs₀ cs ks new : List (Word × Nat)} {t : CoinTable} {l : List OutPoint} {o : OutPoint}
  {m : Memory}

/-- What `checkBIP0030` writes besides the coins and the array. -/
abbrev repeatWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551296#64, 320), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`, and the BlockChain is at `b`. -/
abbrev repeatHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551296#64, 320), (x + 8#64, 32), (v, 8), (b + 184#64, 8)]

/-- The state of `checkBIP0030` in its first loop. The coin cache in the ranges `cs` has not changed
since `m`. -/
structure RepeatState (G : Program) (S : Given) (V : CoinMapView) (A : Activation)
    (x v b : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs cs ks : List (Word × Nat)) (n : Nat) (t : CoinTable)
    (m heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551296#64) depth (repeatWrites x) (repeatHolds x v b) new k
    heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551296#64) (repeatHolds x v b) hs heap
  /-- It owns the cache. -/
  cache : Pool G S A (x + 18446744073709551296#64) (repeatHolds x v b) cs heap
  /-- It owns other ranges. -/
  other : Pool G S A (x + 18446744073709551296#64) (repeatHolds x v b) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s (cs ++ ks)
  /-- The cache is, too. -/
  off : ∀ s ∈ cs, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The cache is as before. -/
  same : ∀ s ∈ cs, Same s m heap
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s

/-- What the function keeps on its stack and in its arguments. -/
structure RepeatKept (u : Nat → Word) (len : Nat) (p c : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551296#64) 8 = u 1
  /-- The BlockChain. -/
  chain : readLE m (u 2 + 8#64) 8 = u 10
  /-- The view. -/
  view : readLE m (u 2 + 32#64) 8 = u 13
  /-- The number of transactions. -/
  count : readLE m (u 2 + 18446744073709551528#64) 8 = BitVec.ofNat 64 len
  /-- The map of the view. -/
  map : readLE m (u 13) 8 = p
  /-- The coin cache. -/
  cache : readLE m (u 10 + 184#64) 8 = c

/-- What it keeps in the loop over the outputs of the transaction with the number `i`. -/
structure RepeatBody (x a : Word) (i : Nat) (tx : Tx) (m : Memory) : Prop where
  /-- The number of the transaction. -/
  index : readLE m (x + 18446744073709551520#64) 8 = BitVec.ofNat 64 i
  /-- Its place. -/
  place : readLE m (x + 18446744073709551552#64) 8 = a + BitVec.ofNat 64 (8 * i)
  /-- The number of its outputs. -/
  outs : readLE m (x + 18446744073709551512#64) 8 = BitVec.ofNat 64 tx.body.outputs.val.length
  /-- Its id. -/
  id : Symbolic.Bytes m (x + 18446744073709551380#64) tx.txid.bytes

/-- The registers at the head of this loop. -/
structure RepeatRegs (G : Program) (x d : Word) (tx : Tx) (len room j : Nat) (q : Nat → Word) :
    Prop where
  /-- The stack pointer. -/
  top : q 2 = x + 18446744073709551296#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The number of the output. -/
  index : q 9 = BitVec.ofNat 64 j
  /-- The number of outputs. -/
  outs : q 5 = BitVec.ofNat 64 tx.body.outputs.val.length
  /-- The number of outpoints in the array. -/
  len : q 8 = BitVec.ofNat 64 len
  /-- The capacity. -/
  cap : q 6 = BitVec.ofNat 64 room
  /-- The array. -/
  data : q 7 = d

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_repeatWrite {post : State → Prop} {q : Nat → Word} {heap : Memory}
    (lib : CoinRuntime G V)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551296#64, 320))
    (away : Separate (repeatWrites (u 2)) [(u 13, 8), (u 10 + 184#64, 8)])
    (state : RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
      [(d, 36 * room)] n t m heap)
    (kept : RepeatKept u txs.length p c heap) (body : RepeatBody (u 2) a i tx heap)
    (array : NeedAt G A d room l heap) (more : l.length < room)
    (tmp : keyAt heap (u 2 + 18446744073709551380#64) 36 = spendKey o)
    (top : q 2 = u 2 + 18446744073709551296#64) (thread : q 27 = G.thread) (at7 : q 7 = d)
    (at11 : q 11 = BitVec.ofNat 64 l.length + 1#64) (at6 : q 6 = BitVec.ofNat 64 room)
    (at9 : q 9 = BitVec.ofNat 64 j)
    (next : ∀ q heap,
      RepeatState G S V A (u 2) (u 13) (u 10) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m heap →
      RepeatKept u txs.length p c heap → RepeatBody (u 2) a i tx heap →
      NeedAt G A d room (l ++ [o]) heap →
      RepeatRegs G (u 2) d tx (l ++ [o]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x2f5e5a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f5dfa#64, q, heap⟩ post := by
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool, cache,
    other, far, off, coins, same, fresh⟩ := state
  obtain ⟨back, chain, saved, count, map, cached⟩ := kept
  obtain ⟨index, place, outs, id⟩ := body
  delta repeatWrites repeatHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have still := now.world.still
  have skirts := now.skirts
  go_run 0x12c
  rw [outpoint_place]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more array.small
  have own := outpoint_owned more array.small array.cells
  have push := fun heap => array.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = z at *
  have free : Away (z, 36) [(u 2 + 18446744073709551296#64, 320), (u 2 + 8#64, 32), (u 13, 8),
      (u 10 + 184#64, 8)] :=
    fun s mem => apart_parts (hold s mem) part .refl
  go_run 0x17a
  refine leads_name (fun last => ConnectCode G.p last ∧ Changes [(z, 36)] heap last ∧
    Copy heap last z (u 2 + 18446744073709551380#64) 36) ⟨⟨⟨jumps, reads, sigs,
      scripts, merkle, sizes, sanity, code⟩, connect⟩, by region,
        copy_halves (n := 9) fun j lt => ?_⟩ ?_
  · interval_cases j <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals, readMemory] <;>
      exact half_copied _ _
  clear jumps reads sigs scripts merkle sizes sanity code connect
  intro last ⟨code, stores, copy⟩
  have slots : RepeatKept u txs.length p c last := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have parts : RepeatBody (u 2) a i tx last := by
    refine ⟨?_, ?_, ?_, id.same (Hash256.length_val _) (by region)⟩ <;> simp only [readMemory]
  have writes : Changes [(d, 36 * room)] heap last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same₁ (s : Word × Nat) (off : Apart s (z, 36)) : Same s heap last := same_off stores
    (away_cons off away_nil)
  have same₂ : ∀ s ∈ hs, Same s heap last := fun s mem => same₁ s
    (apart_parts (far s mem _ (List.mem_append_right _ (.head _))) .refl part)
  obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (writes.mono (by simp))
  have other := pools.split.2.split.2
  refine next _ last ⟨code, now, pools.split.1, pools.split.2.split.1, other, far, off,
    coins.same lib.maps same₂, fun s mem => same_trans (same s mem) (same₁ s
      (apart_parts (off s mem _ (.head _)) .refl part)),
    fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ slots parts
    (push last (fun s _ => same₁ s) ((keyAt_copy copy).trans tmp)
      (array.made.last (other.held _ (.head _)))) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [↓readPut]
  · rw [BitVec.ofNat_add]
  · rw [List.length_append, List.length_singleton, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Chain
