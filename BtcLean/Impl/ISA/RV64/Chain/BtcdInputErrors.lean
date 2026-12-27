import BtcLean.Impl.ISA.BlockRules.CoinInputs
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.RV64.Chain.Go.PrintId

/-!
  # The errors of CheckTransactionInputs in btcd on RV64

  The function formats a message for each failed check, copies a RuleError to the heap and returns
  it. Two of the messages have the id of the transaction.

  Checked claims:
  * Each of these pieces of code returns a RuleError and keeps the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `CheckTransactionInputs` writes besides the ids. -/
abbrev inputWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551280#64, 336), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`. -/
abbrev inputHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551280#64, 336), (x + 8#64, 32), (v, 8)]

/-- The state of `CheckTransactionInputs`. -/
structure InputState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551280#64) depth (inputWrites x) (inputHolds x v) new k heap
  /-- The function owns the ids. -/
  pool : Pool G S A (x + 18446744073709551280#64) (inputHolds x v) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n

/-- What the function keeps on its stack. -/
structure InputKept (u : Nat → Word) (height : Nat) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551280#64) 8 = u 1
  /-- The transaction. -/
  tx : readLE m (u 2 + 8#64) 8 = u 10
  /-- The height of the block. -/
  height : readLE m (u 2 + 16#64) 4 = BitVec.ofNat 64 height
  /-- The view. -/
  view : readLE m (u 2 + 24#64) 8 = u 12
  /-- The parameters of the chain. -/
  params : readLE m (u 2 + 32#64) 8 = u 13
  /-- The map of the view. -/
  map : readLE m (u 12) 8 = p

/-- The code at `at_` returns a RuleError from `CheckTransactionInputs`. -/
def InputError (G : Program) (S : Given) (V : CoinMapView) (u : Nat → Word) (start : Memory)
    (ws : List (Word × Nat)) (cost depth k height : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (at_ : Word)
    (more : (Nat → Word) → Memory → Prop) (claim : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ q heap new, InputState G S V ⟨u 2, ws, cost, start⟩ (u 2) (u 12) depth new k p bs txs hs t n
    heap → InputKept u height p heap → q 2 = u 2 + 18446744073709551280#64 → q 27 = G.thread →
    more q heap →
    (∀ q last hs', q 11 = ruleErrorTable → BlockCoins G S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G start last hs s) → claim q last) →
    Leads G.p G.lib ⟨at_, q, heap⟩
      (Returned G ⟨btcdRV64ConnectInputsBase, u, start⟩ ws cost claim)

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- A coin has a negative amount. -/
theorem inputError_negative (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) :
    InputError G S V u start ws cost depth k height p bs txs hs t n 0x2f6374#64
      (fun _ _ => True) claim := by
  intro q heap new state kept top thread _ finish
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, -⟩ := kept
  delta inputWrites inputHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x51b560#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have still := now.world.still
  have skirts := now.skirts
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool lib.errors.sprintf _ _ _ [(q₁ 10, 8)] 1 with q₂ heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .amount (by region) (by region)
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  go_run
  go_keep pool rt.convT _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  go_run
  go_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

set_option maxRecDepth 65536 in
/-- The amount of a coin is too large. -/
theorem inputError_value (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) :
    InputError G S V u start ws cost depth k height p bs txs hs t n 0x2f62fc#64
      (fun _ _ => True) claim := by
  intro q heap new state kept top thread _ finish
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, -⟩ := kept
  delta inputWrites inputHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x51b560#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5d0870#64, 1192) := gl.gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.gl.limitsShown
  replace now := now.input limits
  replace pool := pool.input limits
  have still := now.world.still
  have skirts := now.skirts
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool lib.errors.sprintf _ _ _ [(q₁ 10, 8), (0x5d0870#64, 1192)] 2
    with q₂ heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .amount (by region) (by region)
    · exact .plain (.number _ 8 (by decide) (by region) (by region))
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  go_run
  go_keep pool rt.convT _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  go_run
  go_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

set_option maxRecDepth 65536 in
/-- The sum of the amounts is too large. -/
theorem inputError_sum (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551280#64, 336))
    (away : Separate (inputWrites (u 2)) [(u 12, 8)]) (link : (u 1).toNat % 2 = 0)
    (thread' : u 27 = G.thread) :
    InputError G S V u start ws cost depth k height p bs txs hs t n 0x2f6284#64
      (fun _ _ => True) claim := by
  intro q heap new state kept top thread _ finish
  obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨back, -⟩ := kept
  delta inputWrites inputHolds at *
  obtain ⟨clear, clear', -⟩ := away
  simp only [List.cons_append, List.nil_append] at clear clear'
  have rt := lib.rt
  have type : Within S.I (0x51b560#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0x51b560#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0x5d0870#64, 1192) := gl.gl.limits.own
  have limits' : Shown G.p.readable 8 (0x5d0870#64, 1192) := gl.gl.limitsShown
  replace now := now.input limits
  replace pool := pool.input limits
  have still := now.world.still
  have skirts := now.skirts
  have was := pool
  have able := now.able
  go_run
  go_keep pool rt.convT64 _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  go_run
  go_keep pool lib.errors.sprintf _ _ _ [(q₁ 10, 8), (0x5d0870#64, 1192)] 2
    with q₂ heap ⟨short, made', text⟩
  · change Shown G.p.readable 8 (_, 32)
    region
  · intro i lt
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .plain (.number _ 8 (by decide) (by region) (by region))
    · exact .plain (.number _ 8 (by decide) (by region) (by region))
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  go_run
  go_keep pool rt.convT _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  go_run
  go_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

end BtcLean.Impl.ISA.RV64.Chain
