import BtcLean.Impl.ISA.RV64.Decode.BlockNext

/-!
  # A transaction joins the block in btcd's block reader

  Checked claims:

  * `leads_blockAppend`: the function stores the address of the transaction in the array and goes to
    the head of its loop.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m₀ M heap : Memory} {cost cost₀ : Nat}
  {ws given : List (Word × Nat)} {p a d x : Word} {n : Nat} {h : BlockHeader} {txs : List Tx}
  {tx : Tx} {s : Arena} {N : List (Word × Nat)} {left k : Nat} {bs : List UInt8}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The transaction `tx` at `x` joins the block. -/
theorem leads_blockAppend (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost₀)
    (l : BlockLoop G S r m₀ ⟨r 2, ws, cost, M⟩ given p a d n h txs s N left k heap bs)
    (one : TxAt G (S.keep heap N) x tx) (more : txs.length < n)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (index : readLE heap (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 txs.length)
    (new : readLE heap (r 2 + 18446744073709551592#64) 8 = x)
    (next : ∀ q heap, q 2 = r 2 + 18446744073709551320#64 → q 27 = G.thread →
      q 7 = BitVec.ofNat 64 (txs ++ [tx]).length → q 6 = BitVec.ofNat 64 n →
      BlockLoop G S r m₀ ⟨r 2, ws, cost, M⟩ given p a d n h (txs ++ [tx]) s N left k heap bs →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 696#64, q, heap⟩
        (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out)) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 744#64, u, heap⟩
      (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out) := by
  have held := l.toBlockHeld
  obtain ⟨⟨now, hold, pairs, fresh, first, cover, vars, loop, arena, chunks, buf, slots, apart₁,
    apart₂, apart₃⟩, header, ptr, len, cap, items, buffer, few, short, budget⟩ := l
  have near := blockAppend.loaded (vars.code .blockDecode)
  have near₂ := blockNext.loaded (vars.code .blockDecode)
  have ⟨code, jumps, _, _, _, _, _, _, _, _, msg, _, _, _⟩ := vars
  have ⟨count, _, _, _, _⟩ := loop
  have rt := lib.rt
  have barrier := rt.flag
  have own₁ := args.spill
  have own₂ := args.msg
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockOwn blockFrame blockRanges blockDepth txDepth at now
  unfold blockOwn blockFrame blockRanges at hold
  unfold blockFrame blockRanges at apart₁ apart₂ apart₃
  go_rest 296
  have small : (BitVec.ofNat 64 txs.length + 1#64).toNat = txs.length + 1 := by bv_omega
  have small' : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have last : BitVec.ofNat 64 txs.length + 1#64 = BitVec.ofNat 64 (txs.length + 1) :=
    (BitVec.ofNat_add _ _).symm
  have place : (BitVec.ofNat 64 (txs.length + 1) + 18446744073709551615#64) <<< 3 + d =
      d + BitVec.ofNat 64 (8 * txs.length) := by
    bv_omega
  have slot : Owned G.p.readable G.p.writable 8 (d + BitVec.ofNat 64 (8 * txs.length), 8) :=
    owned_part slots (by omega)
  have inside : Part (d + BitVec.ofNat 64 (8 * txs.length), 8) (d, 8 * n) :=
    Chain.part_slice (by omega)
  go_run
  rw [small, small', ite_eq_left (by omega), last]
  go_run 838
  rw [place]
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  refine leads_know (P := fun heap => BlockFrame G S r p heap) (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    fun vars => ?_
  iterate 8 rv_fact
  refine leads_know (P := fun heap => BlockVars r a n heap)
    (loop.same (by region) (by region) (by region)) fun loop => ?_
  go_meet_keep hold 0x2a5674 [7 ↦ d + BitVec.ofNat 64 (8 * txs.length), 8 ↦ x] with q heap₁
  have old : Same (d, 8 * n) heap heap₁ := by region
  go_run 696
  refine leads_hold hold now (by region) (by region) fun hold now same₂ => ?_
  have saved : ∀ q ∈ arenaRanges s ++ N, Same q heap _ := fun q mem y hit =>
    (same₂ q mem y hit).trans ((bytes q mem y hit).trans (same₁ q mem y hit))
  have stored : Changes [(d + BitVec.ofNat 64 (8 * txs.length), 8)] heap₁
      (storeLE 8 heap₁ (d + BitVec.ofNat 64 (8 * txs.length)) x) := by region
  have extends_ := extends_more held.now.world.still now.world.still
    (fun q mem => ⟨q, mem, .refl⟩) fun q mem => saved q (List.mem_append_right _ mem)
  have size : (txs ++ [tx]).length = txs.length + 1 := by simp
  refine next _ _ ?_ ?_ ?_ ?_ ⟨⟨now, hold, pairs, ?_, first, cover,
    vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, loop.same ?_ ?_ ?_, arena.same ?_ (saved _ (.head _)),
    fun c mem => ?_, buf, slots, apart₁, apart₂, apart₃⟩, header.same ?_, ?_, ?_, ?_, ?_,
    buffer.same ?_, few, short, budget⟩
  case refine_1 | refine_2 | refine_4 => rv_fact
  case refine_3 =>
    simp only [↓readPut, size]
    exact last
  case refine_5 =>
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fresh _ (.head _)).last (now.held _ (.head _))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fresh _ (.tail _ (.head _))).last (now.held _ (.tail _ (.head _)))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fresh _ (.tail _ (.tail _ (.head _)))).last (now.held _ (.tail _ (.tail _ (.head _))))
    · exact (fresh q (.tail _ (.tail _ (.tail _ mem)))).last (hold.held q mem)
  case refine_18 =>
    obtain ⟨i, chunk⟩ := chunks c mem
    exact ⟨i, chunk.same (saved _ (List.mem_append_left _ (.tail _
      (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))))⟩
  case refine_21 =>
    rw [size]
    rv_fact
  case refine_23 =>
    intro i lt
    rw [size] at lt
    by_cases earlier : i < txs.length
    · have other : Same (d + BitVec.ofNat 64 (8 * i), 8) heap₁
          (storeLE 8 heap₁ (d + BitVec.ofNat 64 (8 * txs.length)) x) := fun y hit =>
        stored y (outside_iff.mpr (List.forall_mem_singleton.mpr fun hit' => by
          unfold Hits at hit hit'
          dsimp only at hit hit'
          bv_omega))
      rw [other.read .refl, old.read (Chain.part_slice (o := 8 * i) (k := 8) (by omega)),
        List.getElem_append_left earlier]
      exact extends_.tx (items i earlier)
    · obtain rfl : i = txs.length := by omega
      rw [List.getElem_concat_length rfl]
      have at_ : readLE (storeLE 8 heap₁ (d + BitVec.ofNat 64 (8 * txs.length)) x)
          (d + BitVec.ofNat 64 (8 * txs.length)) 8 = x := by
        rv_fact
        simp only [BitVec.ushiftRight_zero, BitVec.setWidth_eq]
      rw [at_]
      exact extends_.tx one
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
