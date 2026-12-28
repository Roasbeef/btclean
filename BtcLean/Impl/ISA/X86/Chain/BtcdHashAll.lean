import BtcLean.Impl.ISA.X86.Chain.BtcdHashEach
import BtcLean.Impl.ISA.X86.Chain.Go.Verdict

/-!
  # btcd's CountP2SHSigOps on x86-64

  Checked claims:
  * `leads_hashCount`: `CountP2SHSigOps` returns the count for the script hashes that a
    transaction spends. It returns an error exactly if the view lacks one of the coins.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able BlockCoins CoinMapView Fresh Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {hs : List (Word × Nat)} {n i : Nat} {p : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable}
  {g g₀ : Flags} {fs : Word}

/-- The function takes at most this much from the heap. -/
def scriptHashCost (G : Program) (tx : Tx) : Nat :=
  idCost G tx + tx.body.inputs.val.length * (6 * G.fee)

/-- The result of `CountP2SHSigOps`. -/
def HashResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (tx : Tx)
    (q : Nat → Word) (last : Memory) : Prop :=
  Verdict (tx.Coinbase ∨ t.HasCoins (slots tx)) (q 3) ∧
    (tx.Coinbase ∨ t.HasCoins (slots tx) →
      q 0 = BitVec.ofNat 64 (if tx.Coinbase then 0 else t.hashSum (slots tx))) ∧
    ∃ hs', BlockCoins G.base S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G.base m last hs s

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at RAX, RBX says whether it is a coinbase, and the view is at RCX. -/
theorem leads_hashCount (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] ([(r 1, 8)] ++ hs) (G.deep + 672)
      (scriptHashCost G tx))
    (able : ∀ s ∈ hs, Able G.base S s) (apart : ∀ s ∈ hs, Away s [(r 4, 8), (r 1, 8)])
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (view : Shown (reads G.p) 8 (r 1, 8)) (map : readLE m (r 1) 8 = p)
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some (r 0))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31)
    (first : r 3 = if tx.Coinbase then 1#64 else 0#64) :
    Leads G.p G.lib ⟨btcdAMD64ConnectP2SHBase, r, g₀, m, fs⟩
      (Returned G ⟨btcdAMD64ConnectP2SHBase, r, g₀, m, fs⟩ ([(r 4 + 8#64, 24)] ++ hs)
        (scriptHashCost G tx) (HashResult G S V m p bs txs hs t n tx)) := by
  have pool := ready.pool able apart (n := 248) (by omega) rfl
  have ready' := ready.known
  have box := coins.box one two
  have msg := box.msg
  have head : Shown (reads G.p) 8 _ := box.shown
  have head' := box.own
  have body : Shown (reads G.p) 8 _ := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length : (slots tx).length = tx.body.inputs.val.length := by
    rw [← slots_inputs, List.length_map]
  have low := t.hash_small tx
  clear ready able apart
  obtain ⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩ := code
  xgo_start 240
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  xgo_run 32
  by_cases yes : tx.Coinbase
  · rw [ite_eq_right (by rw [ite_eq_left yes]; decide)]
    xgo_run
    xgo_return
    exact ⟨.yes (.inl yes) rfl, fun _ => by rw [ite_eq_left yes]; rfl, hs,
      coins.same lib.maps (pool.same (w := [(r 4 + 18446744073709551368#64, 248),
        (r 4 + 8#64, 24)]) (by region) (by region)), (pool.stores now.able (by region)).fresh m⟩
  · rw [ite_eq_left (by rw [ite_eq_right yes]; rfl)]
    have both : tx.Coinbase ∨ t.HasCoins (slots tx) ↔ t.HasCoins (slots tx) := or_iff_right yes
    xgo_run 132
    refine leads_name (fun mid => CostState G S V ⟨r 4, [(r 4 + 8#64, 24)] ++ hs,
          scriptHashCost G tx, m⟩ (r 4) (r 1) 24 (G.deep + 424) [] (scriptHashCost G tx) p bs txs hs
          t n mid ∧
        CostKept r p mid ∧
        readLE mid (r 4 + 18446744073709551488#64) 8 = BitVec.ofNat 64 (slots tx).length ∧
        readLE mid (r 4 + 18446744073709551600#64) 8 = S.data (S.data (r 0) + 8#64) ∧
        readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
        readLE mid (r 4 + 18446744073709551608#64) 8 = r 5)
      ⟨⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now.stores ?_,
        pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ ?rest
    case same =>
      exact pool.same (w := [(r 4 + 18446744073709551368#64, 248), (r 4 + 8#64, 24)]) (by region)
        (by region)
    case rest =>
      clear now pool coins sigs scripts merkle sizes code connect map
      intro mid ⟨state, kept, count, list, back, saved⟩
      refine leads_hashEach (xs := slots tx) (d := S.data (S.data (r 0) + 8#64)) (i := i)
        (tx := tx) lib gl one two small le_rfl ready' (by omega) args view ins
        (by rw [length]; exact many) ?_ (slots tx).length 0 0 (scriptHashCost G tx) _ _ mid []
        (Nat.zero_add _) ?_ (by rw [length]; exact le_rfl) state kept (by xgo_midway) count list
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last out no => ?_) fun q g last new k all state mid at7
          => ?_
      case refine_9 =>
        rw [List.drop_zero, ← both] at no
        exact ⟨.no no out.1, fun yes => absurd yes no, out.2⟩
      case refine_10 =>
        rw [List.drop_zero] at all at7
        rw [Nat.zero_add] at at7
        obtain ⟨⟨⟨sigs, scripts, merkle, sizes, code⟩, connect⟩, now, pool, coins⟩ := state
        have ready'' := ready'
        delta costWrites costHolds at *
        xgo_resume 240
        xgo_run
        xgo_return
        refine ⟨.yes (both.mpr all) rfl, fun _ => ?_, hs, coins, pool.fresh m⟩
        rw [ite_eq_right yes]
        simp only [↓readPut]
        try exact at7
      · intro x mem
        have := (script_size_le tx).1 x.input (by
          rw [← slots_inputs]; exact List.mem_map_of_mem mem)
        omega
      · rw [List.drop_zero]
        omega
      all_goals simp only [↓readPut]
    all_goals first | simp only [readMemory] | region

end BtcLean.Impl.ISA.X86.Chain
