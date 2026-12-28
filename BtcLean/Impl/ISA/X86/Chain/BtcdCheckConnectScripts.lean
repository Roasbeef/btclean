import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.X86.Chain.CheckConnectKept
import BtcLean.Impl.ISA.X86.Chain.CheckConnectState
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.X86.Chain.ScriptStates

/-!
  # The scripts and the return of btcd's checkConnectBlock on x86-64

  **Unfinished.** `BtcLean.lean` does not import this module. `leads_checkCopy` has a complete
  proof. In `leads_checkScripts` the path without the call is done, and the side goals of the call
  to `checkBlockScripts` and the run behind it are `sorry`.

  Checked claims:
  * `leads_checkScripts`: the function checks the scripts unless it adds the block fast. If they
    pass it makes the block the best one of the view and returns nil. Otherwise it returns the
    error of `checkBlockScripts`. The check of the scripts is an assumption.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (BlockCoins CoinMapView Fresh Given Pool)
open BtcLean.Impl.ISA.RV64.Chain (JoinTxs)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {D : DeploymentView} {u : Nat → Word}
  {start m heap : Memory} {ws hs₀ hs zs ds new : List (Word × Nat)} {cost depth k Dr n e : Nat}
  {i c p d : Word} {bs : List Word} {t : CoinTable} {coins : List Coin} {b : BtcLean.Block}
  {flags : Script.Flags} {active : Word → List BlockHeader → Prop} {claim : (Nat → Word) → Memory → Prop} {g₀ g : Flags} {fs : Word}
  {q : Nat → Word} {quick : Prop} [Decidable quick]

set_option maxRecDepth 65536 in
/-- The function copies the hash of the block into the view and returns nil. -/
theorem leads_checkCopy (code : CheckConnectCode G heap)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] Dr cost)
    (big : 240 ≤ Dr)
    (now : RV64.Go.Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551376#64) depth
      (checkConnectWrites (u 4) (u 7) i c) (checkConnectHolds (u 4) (u 7) i c) new k heap)
    (mid : Midway G 232 u start q heap)
    (best : readLE heap (u 4 + 18446744073709551504#64) 8 = u 7 + 8#64)
    (hash : readLE heap (u 4 + 18446744073709551536#64) 8 = u 3 + 16#64)
    (node : Shown (reads G.p) 8 (u 3 + 16#64, 32)) (node' : Within S.I (u 3 + 16#64, 32))
    (into : Owned (reads G.p) (writes G.p) 8 (u 7 + 8#64, 32))
    (finish : ∀ q last, q 0 = 0#64 → Changes [(u 7 + 8#64, 32)] heap last →
      readLE last (u 7 + 8#64) 8 = readLE S.start (u 3 + 16#64) 8 ∧
        readLE last (u 7 + 16#64) 8 = readLE S.start (u 3 + 24#64) 8 ∧
        readLE last (u 7 + 24#64) 8 = readLE S.start (u 3 + 32#64) 8 ∧
        readLE last (u 7 + 32#64) 8 = readLE S.start (u 3 + 40#64) 8 → claim q last) :
    Leads G.p G.lib ⟨0x7cd08e#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
    views⟩ := code
  delta checkConnectWrites checkConnectHolds at *
  xgo_resume 232
  xgo_run
  xgo_return
  refine finish _ _ (by simp only [↓readPut]) (by region) ⟨?a, ?b, ?c, ?d⟩
  all_goals simp only [readMemory]

set_option maxRecDepth 65536 in
/-- The function checks the scripts unless `quick` holds, and returns. -/
theorem leads_checkScripts {sdeep : Nat} {scost : BtcLean.Block → Nat} (lib : CoinRuntime G V)
    (states : DeploymentStates G S D (u 0) active)
    (scripts_ : ScriptStates G S V D (u 0) sdeep scost)
    (field : Shown (reads G.p) 8 (u 0 + 72#64, 8)) (field' : Within S.I (u 0 + 72#64, 8))
    (head : Shown (reads G.p) 8 (u 0 + 96#64, 8)) (head' : Within S.I (u 0 + 96#64, 8))
    (box : BlockBoxAt G S (u 2) b)
    (at_bs : ∀ j < b.txs.val.length,
      bs[j]? = some (S.data (S.data (u 2 + 72#64) + BitVec.ofNat 64 (8 * j))))
    (list : JoinTxs b.txs.val) (entries : ∀ tx ∈ b.txs.val, ∀ o ∈ spentBy tx, (t.entry o).isSome)
    (view : Shown (reads G.p) 8 (u 7, 8))
    (node : Shown (reads G.p) 8 (u 3 + 16#64, 32)) (node' : Within S.I (u 3 + 16#64, 32))
    (witness : flags.witness = true → flags.p2sh = true)
    (taproot : flags.taproot = true → flags.witness = true)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (into : Owned (reads G.p) (writes G.p) 8 (u 7 + 8#64, 32))
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] Dr cost)
    (big : 240 ≤ Dr) (deep : sdeep ≤ depth) (cheap : scost b ≤ k)
    (state : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs
      b.txs.val hs₀ hs zs ds (u 6) n t coins e m heap)
    (holds : D.holds heap ds)
    (mid : Midway G 232 u start q heap)
    (kept : CheckConnectKept u p d b.txs.val.length flags heap)
    (fast : (q 0).setWidth 8 = if quick then 1#8 else 0#8)
    (word : (q 1).setWidth 32 = Spend.btcdFlagWord flags)
    (finish : ∀ q last, Verdict (quick ∨ t.ScriptsPass flags b.txs.val) (q 0) →
      (quick ∨ t.ScriptsPass flags b.txs.val →
        readLE last (u 7 + 8#64) 8 = readLE S.start (u 3 + 16#64) 8 ∧
        readLE last (u 7 + 16#64) 8 = readLE S.start (u 3 + 24#64) 8 ∧
        readLE last (u 7 + 24#64) 8 = readLE S.start (u 3 + 32#64) 8 ∧
        readLE last (u 7 + 32#64) 8 = readLE S.start (u 3 + 40#64) 8) →
      (∃ hs', BlockCoins G.base S V last p bs b.txs.val hs' t n) → claim q last) :
    Leads G.p G.lib ⟨0x7cd060#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
  have code' := code
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
    views⟩ := code
  obtain ⟨chain_, node_, block_, view_, list_, map_, count_, rows_, hash_, best_, word_, hashes_,
    witness_⟩ := kept
  delta checkConnectWrites checkConnectHolds at *
  xgo_resume 232
  xgo_run
  by_cases yes : quick
  · rw [ite_eq_left yes] at fast
    rw [fast, ite_eq_right (by decide)]
    refine leads_checkCopy (claim := claim) code' ready big now ?mid best_ hash_ node node' into
      fun w last zero stores bytes => ?done
    case mid => xgo_midway
    case done =>
      refine finish w last ⟨fun _ => zero, fun no => absurd (.inl yes) no⟩
        (fun _ => bytes) ⟨hs, table.same lib.maps fun s mem =>
          pool.same (w := [(u 7 + 8#64, 32)]) (by region) stores s (List.mem_append_left _ mem)⟩
  · rw [ite_eq_right yes] at fast
    rw [fast, ite_eq_left rfl]
    xgo_run
    obtain ⟨pool_hs, pool_zs⟩ := pool.split
    have changed := pool_hs.join other
    have apart : ∀ s ∈ hs ++ ds, Away s zs := fun s mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact far s mem
      · exact fun x inZ a one two => off x (List.mem_append_right _ inZ) s mem a two one
    have inside : ∀ s ∈ ds, Away s hs := fun s mem x inH a one two =>
      off x (List.mem_append_left _ inH) s mem a two one
    have st : Changes [(u 4 + 18446744073709551376#64, 240)] heap
        (Btcd.RiscV.storeLE 8 heap (u 4 + 18446744073709551376#64) 8179849#64) := by region
    refine leads_renew (rs := [(u 4 + 18446744073709551376#64 + 8#64, 40)]) (cost := scost b) now
      changed pool_zs apart
      (scripts_.check _ _ _ _ p bs hs ds t n b flags
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
          views⟩ ?r7 ?r6 ?box ?at_bs list entries ?shown ?map ?table ?holds witness taproot ?word
        ?ready changed.able ?away inside ?spill)
      ?stores ?htop ?sub ?use ?inner cheap ?after
    case box => simp only [↓readPut]; exact box
    case at_bs => simp only [↓readPut]; exact at_bs
    case shown => simp only [↓readPut]; exact view
    case table =>
      exact table.same lib.maps fun s mem => pool_hs.same
        (w := [(u 4 + 18446744073709551376#64, 240)]) (by region) st s mem
    case holds =>
      exact states.same holds (other.same
        (w := [(u 4 + 18446744073709551376#64, 240)]) (by region) st)
    case word => simp only [↓readPut]; exact word
    case away =>
      simp only [↓readPut]
      exact (changed.less (qs := [(u 7, 8)]) (by region)).away
    case ready =>
      simp only [↓readPut]
      refine ready_pool (qs := [(u 7, 8)]) now changed ?r1 ?r2 ?r3 ?r4 ?r5 ?r6' ?r7' ?r8 ?r9 ?r10
        ?r11 ?r12 ?r13 ?r14 ?r15
      case r13 => exact deep
      case r14 => exact cheap
      all_goals sorry
    all_goals sorry

end BtcLean.Impl.ISA.X86.Chain
