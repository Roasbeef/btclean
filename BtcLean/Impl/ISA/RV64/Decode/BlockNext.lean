import BtcLean.Impl.ISA.RV64.Decode.BlockLoop
import BtcLean.Impl.ISA.RV64.Decode.BlockLibrary
import BtcLean.Impl.ISA.RV64.Decode.BlockWindows
import BtcLean.Impl.ISA.RV64.Decode.BlockSwap
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockInputs
import BtcLean.Impl.ISA.RV64.Decode.TxPaid
import BtcLean.Impl.ISA.RV64.Parse.TxTakes

/-!
  # The next transaction in btcd's block reader

  Checked claims:

  * `leads_blockNext`: the function reads the next transaction into a new object, or it gets an
    error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m₀ M heap : Memory} {cost cost₀ : Nat}
  {ws given : List (Word × Nat)} {p a d : Word} {n : Nat} {h : BlockHeader} {txs : List Tx}
  {s : Arena} {N : List (Word × Nat)} {left k : Nat} {bs : List UInt8}
  {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The function reads the next transaction. -/
theorem leads_blockNext (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost₀)
    (l : BlockLoop G S r m₀ ⟨r 2, ws, cost, M⟩ given p a d n h txs s N (left + 1) k heap bs)
    (more : txs.length < n)
    (u2 : u 2 = r 2 + 18446744073709551320#64) (u27 : u 27 = G.thread)
    (u7 : u 7 = BitVec.ofNat 64 txs.length) (u6 : u 6 = BitVec.ofNat 64 n)
    (bad : (∀ (tx : Tx) rest, Codec.decode bs = some (tx, rest) → slots tx = []) →
      ∀ ws given M s N k q heap, q 10 ≠ 0#64 → q 2 = r 2 + 18446744073709551320#64 →
      q 27 = G.thread → 10 * G.fee ≤ k →
      BlockHeld G S r m₀ ⟨r 2, ws, k, M⟩ given p a d n s N k heap →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 870#64, q, heap⟩
        (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given k out))
    (next : ∀ (tx : Tx) rest, Codec.decode bs = some (tx, rest) → slots tx ≠ [] →
      ∀ x ws given M s N k q heap, q 2 = r 2 + 18446744073709551320#64 → q 27 = G.thread →
      BlockLoop G S r m₀ ⟨r 2, ws, k, M⟩ given p a d n h txs s N left k heap rest →
      TxAt G (S.keep heap N) x tx →
      readLE heap (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 txs.length →
      readLE heap (r 2 + 18446744073709551592#64) 8 = x →
      Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 744#64, q, heap⟩
        (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given k out)) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 696#64, u, heap⟩
      (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out) := by
  have held := l.toBlockHeld
  have was := l.now
  obtain ⟨⟨now, hold, pairs, fresh, first, cover, vars, loop, arena, chunks, buf, slots, apart₁,
    apart₂, apart₃⟩, header, ptr, len, cap, items, buffer, few, short, budget⟩ := l
  have near := blockNext.loaded (vars.code .blockDecode)
  have near₂ := blockAppend.loaded (vars.code .blockDecode)
  have near₃ := blockTxEnd.loaded (vars.code .blockDecode)
  have ⟨code, jumps, _, cap₀, slot, _, _, _, _, _, msg, table, self, enc⟩ := vars
  have ⟨count, arena', _, _, _⟩ := loop
  have own₁ := args.spill
  have own₂ := args.msg
  have own₃ := args.self
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  unfold blockOwn blockFrame blockRanges blockDepth txDepth at now
  unfold blockOwn blockFrame blockRanges at hold
  unfold blockFrame blockRanges at apart₁ apart₂ apart₃
  have paid : 30 * G.fee ≤ k := by
    unfold blockBudget at budget
    rw [Nat.add_mul, Nat.one_mul] at budget
    omega
  go_rest 296
  have type : Within S.I (0x532a00#64, 48) := lib.tables.transaction.own
  have size : readLE S.start 0x532a00#64 8 = 64#64 :=
    lib.tables.transaction.read 0 8 64 (by decide)
  have small : (BitVec.ofNat 64 txs.length).toNat = txs.length :=
    Nat.mod_eq_of_lt (by omega)
  have small' : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  go_run
  rw [small, small', ite_eq_right (by omega)]
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace vars := vars.same code jumps (by region) (by region) (by region) (by region)
    (by region) (by region)
  refine leads_know (P := fun heap => BlockVars r a n heap)
    (loop.same (by region) (by region) (by region)) fun loop => ?_
  have live := hold.live
  go_keep hold lib.rt.newObject _ _ _ 64 8 with v heap₁ ⟨new, obj, zero⟩
  replace hold := hold.cons new live
  replace vars := vars.same code jumps (by region) (by region) (by region) (by region)
    (by region) (by region)
  replace loop := loop.same (heap := heap₁) (by region) (by region) (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₂ => ?_
  refine leads_know (P := fun heap' => ∀ q ∈ arenaRanges s ++ N, Same q heap heap')
    (fun q mem x hit => (same₂ q mem x hit).trans ((bytes q mem x hit).trans
      (same₁ q mem x hit))) fun saved => ?_
  refine leads_know (P := fun heap => BlockFrame G S r p heap) (vars.same ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    fun vars => ?_
  iterate 8 rv_fact
  refine leads_know (P := fun heap => BlockVars r a n heap)
    (loop.same (by region) (by region) (by region)) fun loop => ?_
  refine leads_know (P := fun heap => ArenaAt G heap a s)
    (arena.same ?_ (saved _ (.head _))) fun arena => ?_
  · region
  refine leads_know (P := fun heap => BufferAt G S heap (r 12) bs) (buffer.same (by region))
    fun buffer => ?_
  refine leads_know (P := fun heap => ∀ c ∈ s.chunks, ∃ i, ChunkAt G heap c i) (fun c mem => ?_)
    fun chunks => ?_
  · obtain ⟨i, chunk⟩ := chunks c mem
    exact ⟨i, chunk.same (saved _ (List.mem_append_left _ (.tail _
      (List.mem_flatMap.mpr ⟨c, mem, .head _⟩))))⟩
  obtain ⟨front, others⟩ := hold.split
  obtain ⟨one, two⟩ := Pool.split (hs := [(s.array, 8 * s.room)]) (ks := chunkRanges s.chunks) front
  have pairs₁ := (List.pairwise_append.mp pairs).1
  have chain := two.more (qs := [(s.array, 8 * s.room)]) fun t mem =>
    List.forall_mem_singleton.mpr ((List.pairwise_cons.mp pairs₁).1 t mem).symm
  have taken := now.take one
  simp only [List.cons_append, List.nil_append] at taken chain
  have off : ∀ q ∈ arenaRanges s, Off G q := fun q mem =>
    (fresh q (.tail _ (.tail _ (.tail _ (List.mem_append_left _ mem))))).off ready.world
      fun _ mem => nomatch mem
  have apart₄ := one.away _ (.head _)
  refine leads_trade (gs := arenaRanges s) (hs := N) now hold
    (fun q mem u at_ => (List.pairwise_append.mp pairs).2.2 q mem u at_)
    (Leads.mono (leads_txDecode (s := s) (bs := bs) (cost := k - G.fee - 10 * G.fee)
      (spare := 8 * (left * G.fee) + 13 * G.fee) lib.toReaderLibrary ?args jumps code
      (taken.ready_pool (qs := []) chain ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) chain.able
      (List.pairwise_cons.mp pairs₁).2 ?_ ?_ (fun q mem => off q (.tail _ mem)) ?_ ?_ ?_
        ?budget)
      fun _ => Gave.told) ?_ ?_ ?_ ?_ ?_ ?_ off (fun _ out _ => out) ?rest
  all_goals try (first | (rv_fact; done) | (go_side; done))
  case args =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [↓readPut, BitVec.add_assoc, addLiterals]
    all_goals first | rfl | region
  case budget =>
    unfold blockBudget at budget
    rw [Nat.add_mul, Nat.one_mul] at budget
    omega
  case rest =>
    intro q heap₂ top thread' ⟨res, told, live⟩ still _
    obtain ⟨t, N', k', made, spent, spare, done⟩ := res.paid (by omega) told
    simp only [↓readPut] at made done live
    refine ⟨arenaRanges t ++ N', k', arenaRanges t ++ [(a, 72), (p, 8)], made.whole, spent, ?_, ?_⟩
    · exact held.allowed now.live made
    intro now' spares hold' bytes' frozen
    simp only [txRanges, ↓readPut, BitVec.add_assoc, addLiterals] at spares
    have msg₁ : Same (r 10, 128) heap heap₂ := by region
    have slots₁ : Same (d, 8 * n) heap heap₂ := by region
    rv_transport frozen
    have state := held.swap now (.head _) (by region) (fun q mem => hold.live q
      (List.mem_append_right _ mem)) made live rfl now' hold' (vars.same code jumps (by region)
        (by region) (by region) (by region) (by region) (by region)) (loop.same (by region)
          (by region) (by region))
    simp only [↓readPut]
    go_run
    rcases done with ⟨wrong, none⟩ | ⟨fine, tx, rest, found, some, made', buffer', budget'⟩
    · rw [ite_eq_right wrong]
      exact bad none _ _ _ _ _ _ _ _ wrong top thread' spare state
    · rw [ite_eq_left fine]
      refine next tx rest found some (v 10) _ _ _ _ _ _ _ _ top thread' ⟨state, ?_, ?_, ?_, ?_, ?_,
        buffer', few, ?_, budget'⟩ ?_ ?_ ?_
      · exact header.same fun x hit => msg₁ x ((by region : Part (r 10, 104) (r 10, 128)) x hit)
      · exact (msg₁.read (by region)).trans ptr
      · exact (msg₁.read (by region)).trans len
      · exact (msg₁.read (by region)).trans cap
      · intro i lt
        rw [slots₁.read (Chain.part_slice (o := 8 * i) (k := 8) (by omega))]
        exact (extends_more was.world.still still (fun q mem => ⟨q, .tail _
          (List.mem_append_right _ mem), .refl⟩) fun q mem x hit =>
            (bytes' q mem x hit).trans
              (saved q (List.mem_append_right _ mem) x hit)).tx (items i lt)
      · have := Parse.tx_takes found
        omega
      · exact (extends_more still still (fun q mem => ⟨q, (List.mem_cons.mp mem).elim
          (fun eq => eq ▸ .head _) fun mem => .tail _ (List.mem_append_left _ mem), .refl⟩)
            fun _ _ _ _ => rfl).tx made'
      all_goals rv_fact
  all_goals
    simp only [txRanges, ↓readPut, BitVec.add_assoc, addLiterals, List.cons_append,
      List.nil_append]
    go_side

end BtcLean.Impl.ISA.RV64.Decode
