import BtcLean.Impl.ISA.RV64.Decode.BlockLibrary
import BtcLean.Impl.ISA.RV64.Decode.BlockState
import BtcLean.Impl.ISA.RV64.Decode.BlockWindows
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.TxOpen

/-!
  # The entry of btcd's block reader

  Checked claims:

  * `leads_blockOpen`: the function stores its arguments and gets a small buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {m m₀ : Memory} {cost k : Nat}
  {p : Word} {u : Nat → Word} {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- What the function does behind the small buffer. -/
def BehindBuffer (G : Program) (S : Given) (r : Nat → Word) (m₀ : Memory) (cost : Nat)
    (bs : List UInt8) (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ p k heap u, BlockState G S r m₀ cost p k heap bs → cost ≤ k + (G.fee + 2 * 8) →
    u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread → u 5 = p → u 6 = 8#64 →
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 192#64, u, heap⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out)

set_option maxRecDepth 65536 in
/-- The function has a small buffer. It stores the variables of the function that returns it. -/
private theorem leads_blockBuffer (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (ready : Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost)
    (code : Linked G.p BtcdDecodeRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (now : Now G S ⟨r 2, blockRanges r, cost, m₀⟩ (r 2 + 18446744073709551320#64) (blockDepth G)
      ((p, 8) :: blockFrame r :: blockRanges r) ((p, 8) :: blockFrame r :: blockRanges r) [(p, 8)]
      k m)
    (buf : Owned G.p.readable G.p.writable 1 (p, 8))
    (apart : Away (p, 8) (blockFrame r :: blockRanges r)) (buffer : BufferAt G S m (r 12) bs)
    (back : readLE m (r 2 + 18446744073709551320#64) 8 = r 1)
    (msg : readLE m (r 2 + 8#64) 8 = r 10)
    (table : readLE m (r 2 + 16#64) 8 = bufferReaderTable)
    (self : readLE m (r 2 + 24#64) 8 = r 12) (enc : readLE m (r 2 + 36#64) 4 = 2#64)
    (paid : cost ≤ k + (G.fee + 2 * 8)) (u2 : u 2 = r 2 + 18446744073709551320#64)
    (u27 : u 27 = G.thread) (u5 : u 5 = p) (u6 : u 6 = 8#64)
    (next : BehindBuffer G S r m₀ cost bs out) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + 136#64, u, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m₀⟩ (blockRanges r) cost out) := by
  have near := blockHeader.loaded (code .blockDecode)
  have own₁ := args.spill
  have shown := lib.channel_shown
  have within := lib.channel_own
  unfold blockRanges blockDepth txDepth at ready
  unfold blockFrame blockRanges blockDepth txDepth at now
  go_rest 296
  go_run 56
  refine leads_know (P := fun heap => BlockFrame G S r p heap) ?_ fun frame => ?_
  · refine ⟨code, jumps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rv_fact
    rfl
  refine leads_know (P := fun heap => BufferAt G S heap (r 12) bs) (buffer.same (by region))
    fun buffer => ?_
  refine next p k _ _ ⟨now.stores (by region), frame, buf, apart, buffer⟩ paid ?_ ?_ ?_ ?_ <;>
    rv_fact

set_option maxRecDepth 65536 in
/-- The function stores its arguments and gets a small buffer. -/
theorem leads_blockOpen (lib : BlockLibrary G S pool) (args : BlockArgs G r)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m (blockRanges r) [] (blockDepth G + 296) cost)
    (paid : G.fee + 2 * 8 ≤ cost) (buffer : BufferAt G S m (r 12) bs)
    (next : BehindBuffer G S r m cost bs out) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase, r, m⟩
      (Returned G ⟨btcdRV64BlockDecodeBase, r, m⟩ (blockRanges r) cost out) := by
  have near := blockOpen.loaded (code .blockDecode)
  have near₂ := blockHeader.loaded (code .blockDecode)
  have own₁ := args.spill
  have table := args.table
  have shown := lib.channel_shown
  have within := lib.channel_own
  have room := ready
  unfold blockRanges blockDepth txDepth at room
  go_start 296
  go_run
  refine leads_know (P := fun heap => BufferAt G S heap (r 12) bs) (buffer.same (by region))
    fun buffer' => ?_
  have enc : (r 14).setWidth 32 = 2#32 := args.enc
  replace enc : (r 14 >>> 0).setWidth 32 = 2#32 := by
    rw [show r 14 >>> 0 = r 14 from BitVec.ushiftRight_zero _, enc]
  refine leads_know (P := fun heap => Now G S _ _ _ _ _ _ _ heap) (now.stores (by region))
    fun prior => ?_
  replace now := prior
  go_call lib.pools.receiveBuffer S _ _ with q heap got
  replace buffer := buffer'.same (heap := heap) (by region)
  clear buffer'
  go_run
  by_cases none : q 10 &&& 255#64 = 0#64
  · rw [ite_eq_left none]
    clear prior got
    have type : Within S.I (0x4a1a40#64, 48) := lib.tables.byte.own
    have size : readLE S.start 0x4a1a40#64 8 = 1#64 := lib.tables.byte.read 0 8 1 (by decide)
    go_run
    go_call lib.rt.makeSlice S _ _ 1 8 8 1 with q₂ heap₂ ⟨new, buf, _⟩
    replace now := now
    rw [Nat.one_mul] at now
    replace buffer := buffer.same (heap := heap₂) (by region)
    go_run 136
    refine leads_blockBuffer lib args ready code jumps (k := cost - (G.fee + 2 * 8)) ?_ buf ?_
      buffer
      ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ next
    · go_state
    · region
    all_goals rv_fact
    rw [enc]
    rfl
  · rw [ite_eq_right none]
    obtain ⟨d, at_, cap, new, buf⟩ := got none
    have was := prior
    replace now := now
    go_new
    clear prior
    go_run 136
    refine leads_blockBuffer lib args ready code jumps (k := cost) ?_ buf ?_ buffer
      ?_ ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ next
    · go_state
    · region
    all_goals rv_fact
    rw [enc]
    rfl

end BtcLean.Impl.ISA.RV64.Decode
