import BtcLean.Impl.ISA.BlockRules.CoinInputs
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolBox
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.PrintId
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The errors of CheckTransactionInputs in btcd on x86-64

  The function formats a message for each failed check, copies a RuleError to the heap and returns
  it. Two of the messages have the id of the transaction.

  Checked claims:
  * Each of these pieces of code returns a RuleError and keeps the coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool same_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `CheckTransactionInputs` writes besides the ids. -/
abbrev inputWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551272#64, 344), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`. -/
abbrev inputHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551272#64, 344), (x + 8#64, 32), (x, 8), (v, 8)]

/-- The state of `CheckTransactionInputs`. -/
structure InputState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551272#64) depth (inputWrites x) (inputHolds x v) new
    k heap
  /-- The function owns the ids. -/
  pool : Pool G.base S A (x + 18446744073709551272#64) (inputHolds x v) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n

/-- What the function keeps on its stack. -/
structure InputKept (u : Nat → Word) (height : Nat) (p : Word) (m : Memory) : Prop where
  /-- The transaction. -/
  tx : readLE m (u 4 + 8#64) 8 = u 0
  /-- The height of the block. -/
  height : readLE m (u 4 + 16#64) 4 = BitVec.ofNat 64 height
  /-- The view. -/
  view : readLE m (u 4 + 24#64) 8 = u 1
  /-- The parameters of the chain. -/
  params : readLE m (u 4 + 32#64) 8 = u 7
  /-- The map of the view. -/
  map : readLE m (u 1) 8 = p

/-- The code at `at_` returns a RuleError from `CheckTransactionInputs`. -/
def InputError (G : Program) (S : Given) (V : CoinMapView) (u : Nat → Word) (g₀ : Flags)
    (start : Memory) (fs : Word) (ws : List (Word × Nat)) (cost depth k height : Nat) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat)
    (at_ : Word) (more : (Nat → Word) → Memory → Prop)
    (claim : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ q g heap new, InputState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) depth new k p bs txs hs t n
    heap → InputKept u height p heap → Midway G 336 u start q heap → more q heap →
    (∀ q last hs', q 3 = ruleErrorTable → BlockCoins G.base S V last p bs txs hs' t n →
      (∀ s ∈ hs', Fresh G.base start last hs s) → claim q last) →
    Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectInputsBase, u, g₀, start, fs⟩ ws cost claim)

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs : List (Word × Nat)} {cost depth k height n : Nat} {p : Word} {bs : List Word}
  {txs : List Tx} {t : CoinTable} {claim : (Nat → Word) → Memory → Prop} {g₀ : Flags} {fs : Word}
  {D : Nat}

set_option maxRecDepth 65536 in
/-- A coin has a negative amount. -/
theorem inputError_negative (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D) :
    InputError G S V u g₀ start fs ws cost depth k height p bs txs hs t n 0x7c4d92#64
      (fun _ _ => True) claim := by
  intro q g heap new state kept mid _ finish
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  delta inputWrites inputHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa42ba0#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  xgo_resume 336
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 8)] 1 with q₂ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 16)
    region
  · intro i lt
    obtain rfl : i = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero]
    exact .amount (by region) (by region)
  replace pool := pool.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  xgo_run
  xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

set_option maxRecDepth 65536 in
/-- The amount of a coin is too large. -/
theorem inputError_value (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D) :
    InputError G S V u g₀ start fs ws cost depth k height p bs txs hs t n 0x7c4ce1#64
      (fun _ _ => True) claim := by
  intro q g heap new state kept mid _ finish
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  delta inputWrites inputHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa42ba0#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.gl.limitsShown
  replace now := now.input limits
  replace pool := pool.input limits
  xgo_resume 336
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 8), (0xaf8000#64, 1024)] 2
    with q₂ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 32)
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
  xgo_run
  xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

set_option maxRecDepth 65536 in
/-- The sum of the amounts is too large. -/
theorem inputError_sum (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 3 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 32)] [(u 1, 8)] D cost) (big : 344 ≤ D) :
    InputError G S V u g₀ start fs ws cost depth k height p bs txs hs t n 0x7c4c30#64
      (fun _ _ => True) claim := by
  intro q g heap new state kept mid _ finish
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
  delta inputWrites inputHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa42ba0#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.gl.limitsShown
  replace now := now.input limits
  replace pool := pool.input limits
  xgo_resume 336
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace pool := pool.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := pool
  have able := now.able
  xgo_run
  xgo_keep pool lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 8), (0xaf8000#64, 1024)] 2
    with q₂ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 32)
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
  xgo_run
  xgo_keep pool rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  exact finish _ _ hs (by simp only [↓readPut]) (coins.same lib.maps (same_all first bytes))
    (pool.fresh start)

end BtcLean.Impl.ISA.X86.Chain
