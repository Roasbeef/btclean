import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.RepeatBody
import BtcLean.Impl.ISA.RV64.Chain.RepeatKept
import BtcLean.Impl.ISA.RV64.Chain.RepeatState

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
