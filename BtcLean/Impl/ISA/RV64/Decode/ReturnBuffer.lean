import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.GoGive
import BtcLean.Impl.ISA.RV64.Decode.GoRest
import BtcLean.Impl.ISA.RV64.Decode.ScriptPools

/-!
  # The function that returns the small buffer of the block reader

  btcd runs this function when the block reader ends. X26 points to its variables: the channel
  and the slice with the buffer.

  Checked claims:

  * `leads_returnBuffer`: the function gives the buffer away or leaves it alone.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {pool : Nat → Word} {d : Word}

set_option maxRecDepth 65536 in
/-- The function gives the buffer away or leaves it alone. -/
theorem leads_returnBuffer (pools : ScriptPools G pool)
    (code : Linked G.p BtcdDecodeRV64.image m)
    (ready : Ready G S r m [(d, 8)] [(r 26, 40)] (G.deep + 48) G.fee)
    (vars : Shown G.p.readable 8 (r 26, 40)) (own : Within S.I (bufferChannel, 8))
    (buf : Owned G.p.readable G.p.writable 1 (d, 8)) (off : Off G (d, 8))
    (chan : readLE m (r 26 + 8#64) 8 = readLE S.start bufferChannel 8)
    (ptr : readLE m (r 26 + 16#64) 8 = d) (cap : readLE m (r 26 + 32#64) 8 = 8#64) :
    Leads G.p G.lib ⟨btcdRV64BlockDecodeReturnBase, r, m⟩
      (Gave G ⟨btcdRV64BlockDecodeReturnBase, r, m⟩ [] [(d, 8)] G.fee fun _ _ => True) := by
  refine Leads.mono ?_ fun _ (h : Gave G _ [(d, 8)] _ _ _ _) => h.narrow fun x _ two => two
  go_start 48
  go_run
  generalize readLE m (r 26 + 24#64) 8 = len at *
  have both : Now G S ⟨r 2, [(d, 8)], G.fee, m⟩ (r 2 + 18446744073709551568#64) G.deep
      ([(r 2 + 18446744073709551568#64, 48)] ++ [(d, 8)])
      ([(r 2 + 18446744073709551568#64, 48), (r 26, 40)] ++ [(d, 8)]) [] G.fee m := by
    refine now.less ?_ ?_ ?_ le_rfl le_rfl <;>
      (try simp only [List.cons_append, List.nil_append]) <;> region
  have hold := both.pool (List.forall_mem_singleton.mpr (by region))
  have now' := both.drop_pool
  refine ((pools.sendBuffer S _ _ d ?_ own ?_ ?_ ?_ ?_ buf off).frozen G.keep).bind
    fun t ⟨sent, frozen⟩ => ?_
  · refine Now.ready now ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> go_side
  all_goals try simp only [↓readPut, BitVec.add_assoc, addLiterals]
  · region
  · rv_fact
  · rv_fact
  simp only [↓readPut, BitVec.add_assoc, addLiterals] at sent
  rcases sent with back' | back'
  · refine now'.gives (gs := []) (hs := [(d, 8)]) (given' := [(d, 8)]) hold (by simp)
      (back'.gave []) frozen (by region) (by simp only [readPut]) ready.thread (by region)
      (by region) (by region) le_rfl (by simp) (fun _ _ => id) (fun _ out _ => out)
      fun q heap' top thread' now still spares pool' same no frozen => ?_
    clear now' both
    rv_transport frozen
    simp only [readPut]
    go_run
    refine Leads.mono ?_ fun _ h => Returned.gave h [(d, 8)]
    go_return
  · refine now'.gives (gs := [(d, 8)]) (hs := []) (given' := []) hold
      (fun _ _ _ mem => nomatch mem) back' frozen (by region) (by simp only [readPut]) ready.thread
      (by region) (by region) (by region) le_rfl (List.forall_mem_singleton.mpr off)
      (fun _ _ => by simp) (fun _ out _ => out)
      fun q heap' top thread' now still spares _ _ yes frozen => ?_
    clear now' both
    rv_transport frozen
    simp only [readPut]
    go_run
    refine Leads.mono ?_ fun _ h => Returned.gave h []
    go_return

end BtcLean.Impl.ISA.RV64.Decode
