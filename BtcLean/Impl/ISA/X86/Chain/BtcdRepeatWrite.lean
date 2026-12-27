import BtcLean.Impl.ISA.X86.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.RepeatBody
import BtcLean.Impl.ISA.X86.Chain.RepeatKept
import BtcLean.Impl.ISA.X86.Chain.RepeatState

/-!
  # The outpoints that the transactions of a block create in btcd on x86-64

  For the rule of BIP30, btcd collects the outpoints of all outputs of a block.

  Checked claims:
  * `leads_repeatWrite`: `checkBIP0030` writes one outpoint behind the others.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView Given copy_halves keyAt keyAt_copy same_off same_trans
  spendKey)
open BtcLean.Impl.ISA.RV64.Chain (NeedAt outpoint_owned outpoint_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word}
  {n depth k room i j cost cost' D : ℕ} {p a c d v b : Word} {bs : List Word} {txs : List Tx}
  {tx : Tx} {hs hs₀ cs ks new ws : List (Word × Nat)} {t : CoinTable} {l : List OutPoint}
  {o : OutPoint} {r : Nat → Word} {m m₀ start : Memory} {g : Flags} {fs : Word}

/-- The registers at the head of this loop. -/
structure RepeatRegs (x d : Word) (tx : Tx) (len room j : Nat) (q : Nat → Word) : Prop where
  /-- The number of the output. -/
  index : q 0 = BitVec.ofNat 64 j
  /-- The outpoint in the frame. -/
  tmp : q 1 = x + 18446744073709551364#64
  /-- The number of outputs. -/
  outs : q 2 = BitVec.ofNat 64 tx.body.outputs.val.length
  /-- The capacity. -/
  cap : q 3 = BitVec.ofNat 64 room
  /-- The array. -/
  data : q 6 = d
  /-- The number of outpoints in the array. -/
  len : q 7 = BitVec.ofNat 64 len

set_option maxRecDepth 65536 in
/-- The outpoint is in the frame. -/
theorem leads_repeatWrite {post : State → Prop} (lib : CoinRuntime G V)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 7, 8), (u 0 + 184#64, 8)] D cost)
    (big : 328 ≤ D) (mid : Midway G 320 u start r m)
    (state : RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs
      hs₀ hs cs [(d, 36 * room)] n t m₀ m)
    (kept : RepeatKept u p c m) (body : RepeatBody (u 4) a txs.length i tx m)
    (array : NeedAt G.base ⟨u 4, ws, cost', start⟩ d room l m) (more : l.length < room)
    (tmp : keyAt m (u 4 + 18446744073709551364#64) 36 = spendKey o) (at0 : r 0 = BitVec.ofNat 64 j)
    (at1 : r 1 = u 4 + 18446744073709551364#64)
    (at2 : r 2 = BitVec.ofNat 64 tx.body.outputs.val.length) (at3 : r 3 = BitVec.ofNat 64 room)
    (at6 : r 6 = d) (at8 : r 8 = BitVec.ofNat 64 (l.length + 1))
    (next : ∀ q g heap,
      RepeatState G S V ⟨u 4, ws, cost', start⟩ (u 4) (u 7) (u 0) depth new k p bs txs hs₀ hs cs
        [(d, 36 * room)] n t m₀ heap →
      Midway G 320 u start q heap → RepeatKept u p c heap →
      RepeatBody (u 4) a txs.length i tx heap →
      NeedAt G.base ⟨u 4, ws, cost', start⟩ d room (l ++ [o]) heap →
      RepeatRegs (u 4) d tx (l ++ [o]).length room (j + 1) q →
      Leads G.p G.lib ⟨0x7c46a0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c4669#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, cache, other, far, off,
    coins, older, fresh⟩ := state
  obtain ⟨chain, view, map, cached⟩ := kept
  obtain ⟨index, size, list, outs, id⟩ := body
  delta repeatWrites repeatHolds at *
  have ready' := ready
  xgo_resume 320
  xgo_run 341
  rw [outpoint_before]
  have hold : Away (d, 36 * room) _ := other.away _ (.head _)
  have part := outpoint_part d more array.small
  have own : Owned (reads G.p) (writes G.p) 4 _ := outpoint_owned more array.small array.cells
  have push := fun heap => array.push (heap := heap) (o := o) more
  generalize d + BitVec.ofNat 64 (36 * l.length) = y at *
  have free : Away (y, 36) [(u 4 + 18446744073709551288#64, 328), (u 4 + 8#64, 32), (u 4, 8),
      (u 7, 8), (u 0 + 184#64, 8)] := fun s mem => apart_parts (hold s mem) part .refl
  xgo_run 369
  refine leads_name (fun last => ConnectCode G last ∧ Changes [(y, 36)] m last ∧
    Copy m last y (u 4 + 18446744073709551364#64) 36) ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩,
      connect⟩, by region, by copy_halves 9⟩ ?_
  clear sigs scripts merkle sizes code connect
  intro last ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, stores, copy⟩
  have slots : RepeatKept u p c last := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [readMemory]
  have parts : RepeatBody (u 4) a txs.length i tx last := by
    refine ⟨?_, ?_, ?_, ?_, id.same (Hash256.length_val _) (by region)⟩ <;>
      simp only [readMemory]
  have back' : readLE last (u 4) 8 = readLE start (u 4) 8 := by simp only [readMemory]
  have saved' : readLE last (u 4 + 18446744073709551608#64) 8 = u 5 := by simp only [readMemory]
  have writes : Changes [(d, 36 * room)] m last := fun z off => stores z (outside_iff.mpr
    fun s one hit => outside_iff.mp off _ (.head _) (part z (List.mem_singleton.mp one ▸ hit)))
  have same₁ (s : Word × Nat) (off : Apart s (y, 36)) : Same s m last := same_off stores
    (away_cons off away_nil)
  have same₂ : ∀ s ∈ hs, Same s m last := fun s mem => same₁ s
    (apart_parts (far s mem _ (List.mem_append_right _ (.head _))) .refl part)
  obtain ⟨now, pools⟩ := now.commit (pool.join (cache.join other)) (writes.mono (by simp))
  have other := pools.split.2.split.2
  xgo_run 384
  refine next _ _ last ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pools.split.1,
    pools.split.2.split.1, other, far, off,
    coins.same lib.maps same₂, fun s mem => same_trans (older s mem) (same₁ s
      (apart_parts (off s mem _ (.head _)) .refl part)),
    fun s mem => (fresh s mem).last (pools.split.1.held s mem)⟩ (by xgo_midway) slots parts
    (push last (fun s _ => same₁ s) ((keyAt_copy copy).trans tmp)
      (array.made.last (other.held _ (.head _)))) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [↓readPut]
  · rw [BitVec.ofNat_add]
  · rw [List.length_append, List.length_singleton]

end BtcLean.Impl.ISA.X86.Chain
