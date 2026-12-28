import BtcLean.Impl.ISA.X86.Chain.BtcdConnectCall
import BtcLean.Impl.ISA.X86.Chain.BtcdInputAll
import BtcLean.Impl.ISA.X86.Chain.BtcdSigCost

/-!
  # The calls that btcd's checkConnectBlock makes for each transaction on x86-64

  `checkConnectBlock` calls `GetSigOpCost` and `CheckTransactionInputs`. Both write the storage of
  the caller for their arguments, and both can copy ids. They leave the other ranges alone.

  Checked claims:
  * `leads_callSigCost`: the call of `GetSigOpCost` as a step of its caller.
  * `leads_callInputs`: the call of `CheckTransactionInputs` as a step of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus (maxMoney)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given MaturityAt Now Pool)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {A : Activation} {r : Nat → Word}
  {m m' : Memory} {sp v b p : Word} {depth k n i height : Nat}
  {w l new hs ks : List (Word × Nat)} {bs : List Word} {txs : List Tx} {tx : Tx}
  {t : CoinTable} {post : State → Prop} {g : Flags} {fs : Word}

/-- What the caller knows after one of these calls. The ranges `ks` stay as they are, and the
ranges of the coins and the ids are now `hs'`. -/
def AskedCall (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (sp : Word)
    (l hs ks : List (Word × Nat)) (m : Memory) (p : Word) (bs : List Word) (txs : List Tx)
    (t : CoinTable) (n : Nat) (out : List (Word × Nat) → Prop) (heap : Memory) : Prop :=
  Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ ∃ hs',
    BlockCoins G.base S V heap p bs txs hs' t n ∧ Pool G.base S A sp l hs' heap ∧
    (∀ s ∈ hs', Away s ks) ∧ (∀ s ∈ hs', Fresh G.base A.mem heap hs s) ∧ out hs'

/-- `GetSigOpCost` for the transaction with the number `i`. -/
theorem leads_callSigCost {flags : BtcLean.Script.Flags} (lib : CoinRuntime G V)
    (gl : CoinInputs G S) (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (other : Pool G.base S A sp l ks m)
    (off : ∀ s ∈ hs, Away s ks) (code : ConnectCode G m')
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (short : ShortSpends t tx)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 32)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = b)
    (at11 : r 1 = v)
    (first : (r 3).setWidth 8 = if tx.Coinbase then 1#8 else 0#8)
    (hash : (r 7).setWidth 8 = if flags.p2sh then 1#8 else 0#8)
    (segwit : (r 6).setWidth 8 = if flags.witness then 1#8 else 0#8)
    (deep : G.deep + 920 ≤ depth) (sub : Covered [(sp + 8#64, 32)] w)
    (use : Covered [(sp + 8#64, 32)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l) (cheap : sigCost G tx ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 32))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (beside : Away (sp + 8#64, 32) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - sigCost G tx) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 32)] m' heap →
      AskedCall G S V A sp l hs ks m p bs txs t n (fun _ =>
        match t.costOf? flags tx with
        | some c => q 3 = 0#64 ∧ q 0 = BitVec.ofNat 64 c
        | none => q 3 = ruleErrorTable) heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64ConnectSigCostBase, r, g, m', fs⟩ post := by
  subst top at10 at11
  replace coins := coins.same lib.maps (pool.same inner stores)
  have wide : Covered [(r 4, 8), (r 1, 8)] l := List.forall_mem_cons.mpr ⟨own' _ (.head _), own⟩
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using beside, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 32)]) (cost := sigCost G tx)
    (out := CostResult G S V m' p bs txs hs t n (t.costOf? flags tx)) now pool other off
    (leads_sigCost lib gl code ready pool.able (pool.less wide).away args view map coins one two
      small many short first hash segwit)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, result, hs', coins, fresh⟩ := out
  obtain ⟨pool, off, fresh⟩ := renew hs' fresh
  exact next q g heap top same forward was after still spares ⟨other, bytes, hs', coins, pool,
    off, fresh, result⟩ frozen

/-- `CheckTransactionInputs` for the transaction with the number `i`. -/
theorem leads_callInputs (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l hs m) (other : Pool G.base S A sp l ks m)
    (off : ∀ s ∈ hs, Away s ks) (code : ConnectCode G m')
    (coins : BlockCoins G.base S V m p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31)
    (many : tx.body.inputs.val.length < 2 ^ 31) (pos : 0 < tx.body.inputs.val.length)
    (sums : tx.valueOut ≤ maxMoney) (low : height < 2 ^ 31)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 32)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at10 : r 0 = b)
    (at11 : r 3 = BitVec.ofNat 64 height) (at12 : r 1 = v)
    (old : MaturityAt G.base S (r 7))
    (deep : G.deep + 592 ≤ depth) (sub : Covered [(sp + 8#64, 32)] w)
    (use : Covered [(sp + 8#64, 32)] l) (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l) (cheap : inputsCost G tx ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 32))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (beside : Away (sp + 8#64, 32) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - inputsCost G tx) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 32)] m' heap →
      AskedCall G S V A sp l hs ks m p bs txs t n (fun _ =>
        Verdict (tx.Coinbase ∨ t.InputsOk height tx) (q 3) ∧
          (tx.Coinbase ∨ t.InputsOk height tx →
            q 0 = BitVec.ofNat 64 (if tx.Coinbase then 0 else t.inputFee height tx))) heap →
      Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64ConnectInputsBase, r, g, m', fs⟩ post := by
  subst top at10 at12
  replace coins := coins.same lib.maps (pool.same inner stores)
  have wide : Covered [(r 4, 8), (r 1, 8)] l := List.forall_mem_cons.mpr ⟨own' _ (.head _), own⟩
  have ready := ready_pool now pool stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using beside, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 32)]) (cost := inputsCost G tx)
    (out := InputResult G S V m' p bs txs hs t n height tx) now pool other off
    (leads_checkInputs lib gl code ready pool.able (pool.less wide).away args view map coins one
      two small many pos sums at11 low old)
    stores rfl sub use inner cheap
    fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, verdict, value, hs', coins, fresh⟩ := out
  obtain ⟨pool, off, fresh⟩ := renew hs' fresh
  exact next q g heap top same forward was after still spares ⟨other, bytes, hs', coins, pool,
    off, fresh, verdict, fun yes => (value yes).1⟩ frozen

end BtcLean.Impl.ISA.X86.Chain
