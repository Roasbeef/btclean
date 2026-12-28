import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.RV64.Chain.JoinState
import BtcLean.Impl.ISA.RV64.Chain.SigOpLimit

/-!
  # Errors of btcd's checkConnectBlock on RV64

  Checked claims:
  * `joinError_costs`: the function returns a RuleError if the signature operations cost too much.
  * `joinError_fees`: it returns one if the sum of the fees is too large.
  * `joinError_amount`: it returns one if the coinbase transaction gets too much.
  * `joinError_locks`: it returns one if a relative lock time is not over.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m₁ heap : Memory}
  {ws hs₀ hs ks new : List (Word × Nat)} {cost depth k n : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop} {q : Nat → Word}

set_option maxRecDepth 65536 in
/-- The signature operations cost too much. -/
theorem joinError_costs (lib : CoinRuntime G V) (gl : CoinInputs G S) (most : SigOpLimit G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (finish : ∀ q last, JoinError G start ks m₁ q last → claim q last) :
    Leads G.p G.lib ⟨0x2fc35c#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain, node, block, view_, none, best, hash, map⟩ := kept
  clear coins far fresh pool
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have rt := lib.rt
  have type : Within S.I (0x52c600#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5e2f90#64, 8) := most.word.own
  have limits' : Shown G.p.readable 8 (0x5e2f90#64, 8) := most.shown
  replace now := now.input limits
  replace others := others.input limits
  have still := now.world.still
  have skirts := now.skirts
  have was := others
  have able := now.able
  go_run
  go_keep others rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace others := others.cons_unseen was able (by region) unseen₁
  replace same := same_all same bytes
  clear was able bytes
  have was := others
  have able := now.able
  go_run
  go_keep others rt.sprintf _ _ _ [(q₁ 10, 8), (0x5e2f90#64, 8)] 2 with q₂ heap
    ⟨short, text, own⟩
  · go_prints
  · go_prints
  replace others := others.cons_stores was able (by region) text
  replace same := same_all same bytes
  clear was able bytes
  go_run
  go_keep others rt.convT _ _ _ 24 8 with v last ⟨new, -, -⟩
  replace same := same_all same bytes
  go_run
  go_return
  exact finish _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩

set_option maxRecDepth 65536 in
/-- The sum of the fees does not fit into a signed number of 64 bits. -/
theorem joinError_fees (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (finish : ∀ q last, JoinError G start ks m₁ q last → claim q last) :
    Leads G.p G.lib ⟨0x2fc318#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain, node, block, view_, none, best, hash, map⟩ := kept
  clear coins far fresh pool
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have rt := lib.rt
  have type : Within S.I (0x52c600#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  go_run
  go_keep others rt.convT _ _ _ 24 8 with v last ⟨new, -, -⟩
  replace same := same_all same bytes
  go_run
  go_return
  exact finish _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩

set_option maxRecDepth 65536 in
/-- The coinbase transaction gets too much. -/
theorem joinError_amount (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (finish : ∀ q last, JoinError G start ks m₁ q last → claim q last) :
    Leads G.p G.lib ⟨0x2fc48a#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain, node, block, view_, none, best, hash, map⟩ := kept
  clear coins far fresh pool
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have rt := lib.rt
  have type : Within S.I (0x52c600#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have was := others
  have able := now.able
  go_run
  go_keep others rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace others := others.cons_unseen was able (by region) unseen₁
  replace same := same_all same bytes
  clear was able bytes
  have was := others
  have able := now.able
  go_run
  go_keep others rt.convT64 _ _ _ with q₃ heap ⟨some₃, held₃, unseen₃, box₃, value₃⟩
  replace others := others.cons_unseen was able (by region) unseen₃
  replace same := same_all same bytes
  clear was able bytes
  have was := others
  have able := now.able
  go_run
  go_keep others rt.sprintf _ _ _ [(q₁ 10, 8), (q₃ 10, 8)] 2 with q₂ heap ⟨short, text, own⟩
  · go_prints
  · go_prints
  replace others := others.cons_stores was able (by region) text
  replace same := same_all same bytes
  clear was able bytes
  go_run
  go_keep others rt.convT _ _ _ 24 8 with v last ⟨new, -, -⟩
  replace same := same_all same bytes
  go_run
  go_return
  exact finish _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩

set_option maxRecDepth 65536 in
/-- A relative lock time is not over. -/
theorem joinError_locks (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 2 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551384#64, 232))
    (away : Separate (joinWrites (u 2) (u 13)) [(u 13, 8)])
    (link : (u 1).toNat % 2 = 0) (thread' : u 27 = G.thread)
    (state : JoinState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 13) depth new k p bs txs hs₀ hs ks t
      n m₁ heap) (kept : JoinKept u p heap)
    (top : q 2 = u 2 + 18446744073709551384#64) (thread : q 27 = G.thread)
    (finish : ∀ q last, JoinError G start ks m₁ q last → claim q last) :
    Leads G.p G.lib ⟨0x2fc57a#64, q, heap⟩
      (Returned G ⟨btcdRV64ConnectBlockBase, u, start⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, header⟩,
    flagsCode, indexes, views⟩, now, pool, others, far, coins, same, fresh⟩ := state
  obtain ⟨back, chain, node, block, view_, none, best, hash, map⟩ := kept
  clear coins far fresh pool
  delta joinWrites joinHolds at *
  obtain ⟨clear, clear', clear'', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear' clear''
  have rt := lib.rt
  have type : Within S.I (0x52c600#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x52c600#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have was := others
  have able := now.able
  go_run
  go_keep others rt.sprintf _ _ _ [] 0 with q₂ heap ⟨short, text, own⟩
  · exact List.forall_mem_singleton.mpr ⟨_, .head _, fun x hit => absurd hit (Nat.not_lt_zero _)⟩
  · exact ⟨List.forall_mem_singleton.mpr fun x _ hit => Nat.not_lt_zero _ hit, trivial⟩
  · exact (owned_empty (write := G.p.writable) 8).toShown
  replace others := others.cons_stores was able (by region) text
  replace same := same_all same bytes
  clear was able bytes
  go_run
  go_keep others rt.convT _ _ _ 24 8 with v last ⟨new, -, -⟩
  replace same := same_all same bytes
  go_run
  go_return
  exact finish _ _ ⟨by simp only [↓readPut], same, others.fresh start⟩

end BtcLean.Impl.ISA.RV64.Chain
