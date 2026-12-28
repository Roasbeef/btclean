import BtcLean.Impl.ISA.X86.Chain.CheckConnectState
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The errors of the loop of btcd's checkConnectBlock on x86-64

  The loop has two errors of its own: the signature operation costs of the block are too high,
  and the sum of the fees overflows.

  Checked claims:
  * `checkError_cost` and `checkError_fees`: each of these pieces of code returns a RuleError and
    leaves the other ranges and the locks alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool same_all
  same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The code at `at_` returns a RuleError from `checkConnectBlock`. The ranges `ks` stay as they
were in the memory `m`, and the locks at `i` and `c` stay free. -/
def CheckError (G : Program) (S : Given) (V : CoinMapView) (u : Nat → Word) (g₀ : Flags)
    (start : Memory) (fs : Word) (ws : List (Word × Nat)) (cost depth k : Nat) (i c : Word)
    (p : Word) (bs : List Word) (txs : List Tx) (hs₀ zs ks : List (Word × Nat)) (m : Memory)
    (at_ : Word) (claim : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ (q : Nat → Word) (g : Flags) (heap : Memory) (new hs : List (Word × Nat)) (t : CoinTable)
    (n : Nat) (coins : List Coin) (e : Nat),
    CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs txs hs₀ hs zs
      ks (u 6) n t coins e m heap → Midway G 232 u start q heap →
    readLE heap i 4 = 0#64 → readLE heap c 4 = 0#64 →
    (∀ q last, q 0 = ruleErrorTable → (∀ s ∈ ks, Same s m last) → readLE last i 4 = 0#64 →
      readLE last c 4 = 0#64 → claim q last) →
    Leads G.p G.lib ⟨at_, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim)

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m : Memory}
  {ws hs₀ zs ks : List (Word × Nat)} {cost depth k D : Nat} {i c p : Word} {bs : List Word}
  {txs : List Tx} {claim : (Nat → Word) → Memory → Prop} {g₀ : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The sum of the fees overflows. -/
theorem checkError_fees (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (cheap : G.fee ≤ k)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D) :
    CheckError G S V u g₀ start fs ws cost depth k i c p bs txs hs₀ zs ks m 0x7ccc57#64 claim := by
  intro q g heap new hs t n coins e state mid free free' finish
  obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coins'⟩, connect⟩, header⟩, flags, indexes,
    views⟩ := code
  delta checkConnectWrites checkConnectHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa4fc60#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  xgo_resume 232
  have was := other
  xgo_run
  xgo_keep other rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  refine finish _ _ (by simp only [↓readPut]) (same_all same ?_) ?_ ?_
  · exact bytes
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The signature operation costs of the block are too high. -/
theorem checkError_cost (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (cheap : 3 * G.fee ≤ k)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D) :
    CheckError G S V u g₀ start fs ws cost depth k i c p bs txs hs₀ zs ks m 0x7cccb4#64 claim := by
  intro q g heap new hs t n coins e state mid free free' finish
  obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coins'⟩, connect⟩, header⟩, flags, indexes,
    views⟩ := code
  delta checkConnectWrites checkConnectHolds at *
  have rt := lib.rt
  have type : Within S.I (0xa4fc60#64, 48) := gl.types.ruleError.own
  have size : readLE S.start 0xa4fc60#64 8 = 24#64 := gl.types.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xb062c8#64, 1024) := gl.gl.limits
  have limits' : Shown (reads G.p) 8 (0xb062c8#64, 1024) := gl.gl.limitsShown
  replace now := now.input limits
  replace other := other.input limits
  xgo_resume 232
  have was := other
  have able := now.able
  xgo_run
  xgo_keep other rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace other := other.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := other
  have able := now.able
  xgo_run
  xgo_keep other lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 8), (0xb062c8#64, 1024)] 2
    with q₂ heap ⟨short, made', text⟩
  · change Shown (reads G.p) 8 (_, 32)
    region
  · intro j lt
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp only [Nat.mul_zero, Nat.zero_add, addLiterals, readMemory, BitVec.add_zero,
      Nat.mul_one, Nat.reduceAdd]
    · exact .plain (.number _ 8 (by decide) (by region) (by region))
    · exact .plain (.number _ 8 (by decide) (by region) (by region))
  replace other := other.cons_stores was able (by region) made'
  replace first := same_all first bytes
  clear was able bytes
  xgo_run
  xgo_keep other rt.convT _ _ _ _ _ 24 8 with v heap ⟨fresh', error, copy'⟩
  xgo_run
  xgo_return
  refine finish _ _ (by simp only [↓readPut]) ?_ ?_ ?_
  · exact fun s mem => same_trans (same s mem)
      (same_all first bytes s mem)
  all_goals simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
