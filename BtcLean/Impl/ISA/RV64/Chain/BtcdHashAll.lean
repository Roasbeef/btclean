import BtcLean.Impl.ISA.RV64.Chain.BtcdHashEach
import BtcLean.Impl.ISA.RV64.Chain.Go.Verdict

/-!
  # btcd's CountP2SHSigOps on RV64

  Checked claims:
  * `leads_hashCount`: `CountP2SHSigOps` returns the count for the script hashes that a
    transaction spends. It returns an error exactly if the view lacks one of the coins.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r : Nat → Word} {m : Memory}
  {hs : List (Word × Nat)} {n i : Nat} {p : Word} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable}

/-- The function takes at most this much from the heap. -/
def scriptHashCost (G : Program) (tx : Tx) : Nat :=
  idCost G tx + tx.body.inputs.val.length * (6 * G.fee)

/-- The result of `CountP2SHSigOps`. -/
def HashResult (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (tx : Tx)
    (q : Nat → Word) (last : Memory) : Prop :=
  Verdict (tx.Coinbase ∨ t.HasCoins (slots tx)) (q 11) ∧
    (tx.Coinbase ∨ t.HasCoins (slots tx) →
      q 10 = BitVec.ofNat 64 (if tx.Coinbase then 0 else t.hashSum (slots tx))) ∧
    ∃ hs', BlockCoins G S V last p bs txs hs' t n ∧ ∀ s ∈ hs', Fresh G m last hs s

set_option maxRecDepth 65536 in
/-- The btcutil.Tx is at X10, X11 says whether it is a coinbase, and the view is at X12. -/
theorem leads_hashCount (lib : CoinRuntime G V) (gl : CoinInputs G S) (code : ConnectCode G.p m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] ([(r 12, 8)] ++ hs) (G.deep + 632)
      (scriptHashCost G tx))
    (able : ∀ s ∈ hs, Able G S s) (apart : ∀ s ∈ hs, Away s [(r 12, 8)])
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (r 12, 8)) (map : readLE m (r 12) 8 = p)
    (coins : BlockCoins G S V m p bs txs hs t n) (one : bs[i]? = some (r 10))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31)
    (first : r 11 = if tx.Coinbase then 1#64 else 0#64) :
    Leads G.p G.lib ⟨btcdRV64ConnectP2SHBase, r, m⟩
      (Returned G ⟨btcdRV64ConnectP2SHBase, r, m⟩ ([(r 2 + 8#64, 24)] ++ hs) (scriptHashCost G tx)
        (HashResult G S V m p bs txs hs t n tx)) := by
  have pool := ready.pool able apart (n := 240) (by omega) rfl
  have ready' := ready.known
  have thread_ := ready.thread
  have box := coins.box one two
  have msg := box.msg
  have head := box.shown
  have head' := box.own
  have body := msg.shown
  have body' := msg.own
  have ins := msg.inputs
  have count := msg.ins.len
  simp only [BitVec.add_assoc, addLiterals] at count
  have length := slots_length tx
  have low := t.hash_small tx
  clear ready able apart
  obtain ⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩ := code
  go_start 240
  replace now := now.widen (hs := hs)
  simp only [subLiteral, List.cons_append, List.nil_append] at pool now
  have away' : Separate (costWrites (r 2) 24) [(r 12, 8)] := by
    refine ⟨?_, ?_, trivial⟩ <;> simp only [List.cons_append, List.nil_append] <;> region
  go_run
  by_cases yes : tx.Coinbase
  · rw [ite_eq_left yes]
    rw [ite_eq_right (by decide)]
    go_run
    go_return
    exact ⟨.yes (.inl yes) rfl, fun _ => by rw [ite_eq_left yes]; rfl, hs,
      coins.same lib.maps (pool.same (w := [(r 2 + 18446744073709551376#64, 240), (r 2 + 8#64, 24)])
        (by region) (by region)), (pool.stores now.able (by region)).fresh m⟩
  · rw [ite_eq_right yes, ite_eq_left (by rfl)]
    go_run 0x72
    have both : tx.Coinbase ∨ t.HasCoins (slots tx) ↔ t.HasCoins (slots tx) := or_iff_right yes
    refine leads_name (fun mid =>
        CostState G S V ⟨r 2, [(r 2 + 8#64, 24)] ++ hs, scriptHashCost G tx, m⟩ (r 2) (r 12) 24
          (G.deep + 392) [] (scriptHashCost G tx) p bs txs hs t n mid ∧ CostKept r p mid ∧
        readLE mid (r 2 + 18446744073709551496#64) 8 = BitVec.ofNat 64 (slots tx).length)
      ⟨⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now.stores ?_,
        pool.stores now.able ?_, coins.same lib.maps ?same⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ ?rest
    case same =>
      exact pool.same (w := [(r 2 + 18446744073709551376#64, 240), (r 2 + 8#64, 24)]) (by region)
        (by region)
    case rest =>
      clear now pool coins jumps reads sigs scripts merkle sizes sanity code connect map
      intro mid ⟨state, kept, count⟩
      refine leads_hashEach (xs := slots tx) (d := S.data (S.data (r 10) + 8#64)) (i := i)
        (tx := tx) lib gl one two small (by omega) frame args away' view link thread_ ins
        (by rw [length]; exact many) ?_ (slots tx).length 0 0 (scriptHashCost G tx) _ mid []
        (Nat.zero_add _) ?_ (by rw [length]; exact le_rfl) state kept count
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun q last out no => ?_) fun q last new k all state kept
          regs => ?_
      case refine_11 =>
        rw [List.drop_zero, ← both] at no
        exact ⟨.no no out.1, fun yes => absurd yes no, out.2⟩
      case refine_12 =>
        rw [List.drop_zero] at all regs
        obtain ⟨⟨⟨jumps, reads, sigs, scripts, merkle, sizes, sanity, code⟩, connect⟩, now, pool,
          coins⟩ := state
        obtain ⟨back, tx_, saved, map⟩ := kept
        obtain ⟨top, thread, at5, at6, at7, at8, at10, at12⟩ := regs
        delta costWrites costHolds at *
        rw [Nat.zero_add] at at7
        go_run
        go_return
        exact ⟨.yes (both.mpr all) rfl, fun _ => by rw [ite_eq_right yes]; rfl, hs, coins,
          pool.fresh m⟩
      · intro x mem
        have := (script_size_le tx).1 x.input (by
          rw [← slots_inputs]; exact List.mem_map_of_mem mem)
        omega
      · rw [List.drop_zero]
        omega
      all_goals simp only [↓readPut, BitVec.add_zero, Nat.mul_zero]
    all_goals first | simp only [readMemory] | region

end BtcLean.Impl.ISA.RV64.Chain
