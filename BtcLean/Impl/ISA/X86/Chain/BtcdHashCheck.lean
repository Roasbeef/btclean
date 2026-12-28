import BtcLean.Impl.ISA.RV64.Chain.HashBytes
import BtcLean.Impl.ISA.X86.Chain.BtcdHashMissing
import BtcLean.Impl.ISA.X86.Chain.BtcdPrecise
import BtcLean.Impl.ISA.X86.Chain.BtcdSpendMark

/-!
  # One input in btcd's CountP2SHSigOps on x86-64

  Checked claims:
  * `leads_hashCheck`: the function adds the count for one coin, or it returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView FoundCoin Given InputAt hash_bytes hash_size)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start : Memory}
  {ws hs new : List (Word × Nat)} {cost depth k n i len j sum D : Nat} {p a d y : Word}
  {bs : List Word} {txs : List Tx} {tx : Tx} {t : CoinTable}
  {claim : (Nat → Word) → Memory → Prop} {input : SegwitInput} {q : Nat → Word} {heap : Memory}
  {g g₀ : Flags} {fs : Word}

/-- What the loop keeps in the frame: the number of inputs, the index of this input, the sum of
the counts before, the array of the pointers to the inputs, and the pointer to this input. -/
structure HashLoopSaved (x : Word) (len j sum : Nat) (d y : Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  size : readLE m (x + 18446744073709551488#64) 8 = BitVec.ofNat 64 len
  /-- The index. -/
  index : readLE m (x + 18446744073709551472#64) 8 = BitVec.ofNat 64 j
  /-- The sum. -/
  total : readLE m (x + 18446744073709551480#64) 8 = BitVec.ofNat 64 sum
  /-- The array. -/
  list : readLE m (x + 18446744073709551600#64) 8 = d
  /-- The pointer. -/
  point : readLE m (x + 18446744073709551496#64) 8 = y

set_option maxRecDepth 65536 in
/-- `mapaccess1` has returned a pointer to the word `a`. The inputs before have the count
`sum`. -/
theorem leads_hashCheck (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (one : bs[i]? = some (u 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (deep : G.deep + 424 ≤ depth) (cheap : idCost G tx + 6 * G.fee ≤ k)
    (ready : Ready G S u start [(u 4 + 8#64, 24)] [(u 1, 8)] D cost) (big : 248 ≤ D)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24))
    (state : CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 24 depth new k p bs txs hs t n
      heap) (kept : CostKept u p heap) (saved : HashLoopSaved (u 4) len j sum d y heap)
    (mid : Midway G 240 u start q heap)
    (at_y : InputAt G.base S y input) (short : input.input.scriptSig.code.val.length < 2 ^ 31)
    (fits : ∀ c, coinOf (t.entry input.input.prevout) = some c →
      sum + inputPayToScriptHashSigOps input.input.scriptSig.code.val c < 2 ^ 63)
    (slot : Shown (reads G.p) 8 (q 0, 8)) (value : readLE heap (q 0) 8 = a)
    (found : FoundCoin G.base S V heap p bs txs hs t n input.input.prevout a)
    (finish : ∀ q last, CostError G S V start p bs txs hs t n q last →
      coinOf (t.entry input.input.prevout) = none → claim q last)
    (next : ∀ q g last c, coinOf (t.entry input.input.prevout) = some c →
      CostState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 1) 24 depth new (k - 6 * G.fee) p bs txs hs
        t n last → CostKept u p last → HashLoopSaved (u 4) len j sum d y last →
      Midway G 240 u start q last →
      q 10 = BitVec.ofNat 64 (sum + inputPayToScriptHashSigOps input.input.scriptSig.code.val c) →
      Leads G.p G.lib ⟨0x7c9a7c#64, q, g, last, fs⟩
        (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7c9af3#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim) := by
  have shown : Shown (reads G.p) 8 (y, 96) := at_y.shown
  have own := at_y.own
  have point := saved.point
  have missing : coinOf (t.entry input.input.prevout) = none →
      ∀ q g, Midway G 240 u start q heap → Leads G.p G.lib ⟨0x7c9c10#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim) :=
    fun no q g mid => hashError_missing lib gl one two small (by omega) (by omega) ready big args
      state kept mid (by rw [point]; region) (by rw [point]; region)
      fun q last out => finish q last out no
  have state' := state
  have kept' := kept
  have saved' := saved
  have mid' := mid
  obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool,
    coins⟩ := state
  obtain ⟨tx_, view, map⟩ := kept
  obtain ⟨size, index, total, list, -⟩ := saved
  delta costWrites costHolds at *
  have still := now.world.still
  have skirts := now.skirts
  unfold FoundCoin at found
  have ready' := ready
  xgo_resume 240
  xgo_run
  cases entry : t.entry input.input.prevout with
  | none =>
    rw [entry] at found
    rw [ite_eq_left found]
    exact missing (by rw [entry]; rfl) _ _ (by xgo_midway)
  | some e =>
    rw [entry] at found
    obtain ⟨mem, at_, -⟩ := found
    rw [ite_eq_right at_.some]
    have flags := at_.flags
    have len' := at_.len
    have text' := at_.script
    obtain ⟨space, room, roomy', big'⟩ := at_.room
    have cells : Shown (reads G.p) 8 (a, 40) := at_.cells.toShown
    xgo_run
    cases spent : e.spent with
    | true =>
      rw [ite_eq_right (by rw [flag_spent, spent]; decide)]
      exact missing (by rw [entry]; simp [coinOf, spent]) _ _ (by xgo_midway)
    | false =>
    rw [ite_eq_left ((flag_spent e).mpr spent)]
    have coin : coinOf (t.entry input.input.prevout) = some e.coin := by
      rw [entry]; simp [coinOf, spent]
    xgo_run
    have low := fits _ coin
    have counts : inputPayToScriptHashSigOps input.input.scriptSig.code.val e.coin =
        if isPayToScriptHash e.coin.output.scriptPubKey.code.val then
          payToScriptHashSigOpCount e.coin.output.scriptPubKey.code.val
            input.input.scriptSig.code.val else 0 := rfl
    generalize e.coin.output.scriptPubKey.code.val = key at *
    have other (kind : isPayToScriptHash key = false) (q : Nat → Word) (g : Flags)
        (mid : Midway G 240 u start q heap) :
        Leads G.p G.lib ⟨0x7c9b35#64, q, g, heap, fs⟩
          (Returned G ⟨btcdAMD64ConnectP2SHBase, u, g₀, start, fs⟩ ws cost claim) := by
      have ready' := ready
      xgo_resume 240
      xgo_run 92
      refine next _ _ heap e.coin coin ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩,
        connect⟩, now.cheaper (Nat.sub_le _ _), pool, coins⟩ ⟨tx_, view, map⟩
        ⟨size, index, total, list, point⟩ (by xgo_midway) ?_
      rw [counts, kind]
      simp only [↓readPut, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    by_cases len23 : key.length = 23
    · obtain ⟨a₁, b₁, c₁, bytes⟩ := hash_bytes (G := G.base) text' len23
      have shown₁ : Shown (reads G.p) 1 (_, 23) := bytes.shown
      have own₁ := bytes.own
      have first := bytes.first
      have second := bytes.second
      have last := bytes.last
      have test := bytes.test
      have ptr := bytes.some
      rw [len23, ite_eq_left (by rfl)]
      xgo_run
      have eq_a := same_byte a₁ (k := 169) (by decide)
      have eq_b := same_byte b₁ (k := 20) (by decide)
      have eq_c := same_byte c₁ (k := 135) (by decide)
      cases kind : isPayToScriptHash key with
      | false =>
        rw [kind] at test
        refine leads_branch (fun one => ?_) fun _ => ?_
        · xgo_run
          refine leads_branch (fun two => ?_) fun _ => ?_
          · xgo_run
            rw [ite_eq_right fun three => Bool.false_ne_true
              (test.mpr ⟨eq_a.mp one, eq_b.mp two, eq_c.mp three⟩)]
            exact other kind _ _ (by xgo_midway)
          · exact other kind _ _ (by xgo_midway)
        · exact other kind _ _ (by xgo_midway)
      | true =>
        obtain ⟨one, two, three⟩ := test.mp kind
        rw [ite_eq_left (eq_a.mpr one)]
        xgo_run
        rw [ite_eq_left (eq_b.mpr two)]
        xgo_run
        rw [ite_eq_left (eq_c.mpr three)]
        xgo_run
        rw [ite_eq_right ptr]
        rw [ite_eq_left kind] at counts
        xgo_run
        obtain ⟨⟨len₂, -, cap, space₂, roomy, big₂⟩, text⟩ := at_y.script
        simp only [BitVec.add_assoc, addLiterals] at len₂ space₂
        have was := pool
        xgo_keep pool leads_precise (cap := cap) (space := space) (script :=
          input.input.scriptSig.code.val) (key := key) lib.rt lib.tokens gl.table with q' last out
        · rw [len23]
        rw [← counts] at out
        xgo_run
        rw [ite_eq_left (by
          rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]
          omega)]
        refine next _ _ last e.coin coin ⟨⟨⟨sigs, scripts, merkle, sizes,
          code⟩, connect⟩, now, pool, coins.same lib.maps bytes⟩ ⟨?_, ?_, ?_⟩
          ⟨?_, ?_, ?_, ?_, ?_⟩ (by xgo_midway) (by
            simp only [↓readPut]
            exact (BitVec.ofNat_add ..).symm)
        all_goals simp only [readMemory]
    · have small' : key.length < 2 ^ 63 := by omega
      rw [ite_eq_right fun same => len23 (by
        have := congrArg BitVec.toNat same
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
        omega)]
      exact other (hash_size len23) _ _ (by xgo_midway)

end BtcLean.Impl.ISA.X86.Chain
