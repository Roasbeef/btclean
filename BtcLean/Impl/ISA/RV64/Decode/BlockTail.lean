import BtcLean.Impl.ISA.RV64.Decode.BlockFrame
import BtcLean.Impl.ISA.RV64.Decode.BlockLibrary
import BtcLean.Impl.ISA.RV64.Decode.BlockWindows
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.ReturnBuffer

/-!
  # The block reader of btcd on RV64: the last steps

  Checked claims:
  * `leads_tailSize`, `leads_tailCount`, `leads_tailHeader`, `leads_tailErrorCount`,
    `leads_tailTx`, `leads_tailDone`: the function gives its small buffer back and returns the
    stored result. It changes nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r u pool : Nat → Word} {m M : Memory} {p e : Word}
  {cost k : Nat} {ws hs : List (Word × Nat)} {out : (Nat → Word) → Memory → Prop}

/-- The function has its result in the frame. It gives the small buffer back and returns. -/
def BlockTail (G : Program) (S : Given) (pool : Nat → Word) (o : Word) : Prop :=
  ∀ (r u : Nat → Word) (m₀ m M : Memory) (p e : Word) (cost₀ cost k : Nat)
    (ws given hs new : List (Word × Nat))
    (out : (Nat → Word) → Memory → Prop),
    BlockLibrary G S pool → BlockFrame G S r p m →
    Ready G S r m₀ (blockRanges r) [] (blockDepth G + 296) cost₀ →
    Now G S ⟨r 2, ws, cost, M⟩ (r 2 + 18446744073709551320#64) (blockDepth G) [blockFrame r]
      [blockFrame r] new k m →
    Pool G S ⟨r 2, ws, cost, M⟩ (r 2 + 18446744073709551320#64) [blockFrame r] ((p, 8) :: hs) m →
    (∀ s ∈ hs, Apart (p, 8) s) → Owned G.p.readable G.p.writable 1 (p, 8) → Off G (p, 8) →
    (∀ x, G.heap.live M x → Outside given x → ¬Hits (p, 8) x) →
    readLE m (r 2 + 18446744073709551440#64) 8 = e → G.fee ≤ k →
    u 2 = r 2 + 18446744073709551320#64 → u 27 = G.thread →
    (∀ q heap, q 10 = e → Still S.I S.start heap → (∀ s ∈ hs, Same s m heap) →
      (∀ s ∈ hs, ∀ x, Hits s x → G.heap.live heap x) → out q heap) →
    Leads G.p G.lib ⟨btcdRV64BlockDecodeBase + o, u, m⟩
      (Gave G ⟨btcdRV64BlockDecodeBase, r, M⟩ ws given cost out)

set_option hygiene false in
/-- The steps of `BlockTail` in one window of the code. -/
macro (name := blockTail) "block_tail " w:term : tactic => `(tactic| (
  intro r u m₀ m M p e cost₀ cost k ws given hs new out lib frame ready now hold cross buf off cover
    result paid u2 u27 next
  have near := $w (frame.code .blockDecode)
  obtain ⟨code, jumps, back, cap, slot, back_fn, back_chan, back_buf, back_cap, back_vars, -, -, -,
    -⟩ := frame
  unfold blockRanges blockDepth txDepth at ready
  unfold blockDepth txDepth at now
  unfold blockFrame at now hold
  go_rest 296
  go_run
  replace hold : Pool G S _ _ _ ([(p, 8)] ++ hs) m := hold
  have apart := hold.away _ (.head _)
  have channel := lib.channel_own
  go_give hold [] leads_returnBuffer lib.pools code with q heap -
  case far => exact List.forall_mem_singleton.mpr cross
  case off => exact List.forall_mem_singleton.mpr off
  case cover => exact fun x live out => outside_iff.mpr (List.forall_mem_singleton.mpr
    (cover x live out))
  case wider => exact fun _ out _ => out
  case next =>
    go_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    go_return
    exact next _ _ (by rv_fact) now.world.still bytes hold.live
  all_goals first | rv_fact | region))

set_option maxRecDepth 65536 in
/-- After a number that is too large for the input. -/
theorem leads_tailSize : BlockTail G S pool 592#64 := by
  block_tail blockSizeEnd.loaded

set_option maxRecDepth 65536 in
/-- After a number that is not complete. -/
theorem leads_tailCount : BlockTail G S pool 624#64 := by
  block_tail blockCountEnd.loaded

set_option maxRecDepth 65536 in
/-- After a header that is not complete. -/
theorem leads_tailHeader : BlockTail G S pool 656#64 := by
  block_tail blockHeaderEnd.loaded

set_option maxRecDepth 65536 in
/-- After too many transactions. -/
theorem leads_tailErrorCount : BlockTail G S pool 414#64 := by
  block_tail blockErrorCount.loaded

set_option maxRecDepth 65536 in
/-- After an error of a transaction. -/
theorem leads_tailTx : BlockTail G S pool 890#64 := by
  block_tail blockTxEnd.loaded

set_option maxRecDepth 65536 in
/-- After the last transaction. -/
theorem leads_tailDone : BlockTail G S pool 938#64 := by
  block_tail blockDone.loaded

end BtcLean.Impl.ISA.RV64.Decode
