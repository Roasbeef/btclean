import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAddLoop
import BtcLean.Impl.ISA.X86.Chain.BtcdCoinAdd
import BtcLean.Impl.ISA.X86.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.X86.Chain.Go.IdsAt
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The loop of btcd's AddTxOuts on x86-64

  Checked claims:
  * `leads_addEach`: the loop adds the outputs one by one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinMapView CoinsIn Constant Fresh Given Held Now OutputAt Pointers
  Pool keyAt_spend same_trans)
open BtcLean.Impl.ISA.RV64.Chain (creates_drop height_stored)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {t : CoinTable} {n height : Nat} {p sp : Word} {cs hs ws w new : List (Word × Nat)}
  {A : Activation} {post : State → Prop} {depth k : Nat}
  {g₀ : Flags} {fs : Word}

/-- The ranges that `AddTxOuts` writes. The caller has the stack pointer `x`. -/
abbrev addAllWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551472#64, 144), (x + 8#64, 24)]

/-- The ranges that it relies on, apart from the coins and the ids. The view is at `v`. -/
abbrev addAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551472#64, 144), (x + 8#64, 24), (x, 8), (v, 8)]

/-- What `AddTxOuts` keeps on its stack during the loop. -/
structure AddSlots (u : Nat → Word) (body : TxBody) (base : Bool) (height : Nat) (p d : Word)
    (m : Memory) : Prop where
  /-- The view. -/
  view : readLE m (u 4 + 8#64) 8 = u 0
  /-- The map of the view. -/
  map : readLE m (u 0) 8 = p
  /-- The transaction is a coinbase. -/
  first : readLE m (u 4 + 18446744073709551547#64) 1 = if base then 1#64 else 0#64
  /-- The height. -/
  at_ : readLE m (u 4 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The id. -/
  key : Symbolic.Bytes m (u 4 + 18446744073709551548#64) body.txid.bytes
  /-- The outputs. -/
  outs : readLE m (u 4 + 18446744073709551600#64) 8 = d
  /-- The number of outputs. -/
  count : readLE m (u 4 + 18446744073709551592#64) 8 = BitVec.ofNat 64 body.outputs.val.length

set_option maxRecDepth 65536 in
/-- The loop adds the outputs from the number `i` on. -/
theorem leads_addEach {body : TxBody} {d : Word} {base : Bool} {cost N : Nat}
    {cs₀ : List (Word × Nat)} {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (tokens : TokenLibrary G) (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdAMD64CoinEntryTypeBase btcdAMD64CoinEntryType)
    (outs : Pointers G.base S (OutputAt G.base S) d body.outputs.val)
    (few : body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31)
    (ready : Ready G S u start [(u 4 + 8#64, 24)] [(u 0, 8)] (G.deep + 632) cost)
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 24)) (view : Shown (reads G.p) 8 (u 0, 8))
    (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (g : Flags) (heap : Memory) (cs : List (Word × Nat))
      (t : CoinTable) (n e : Nat), i + j = body.outputs.val.length →
    (Linked G.p BtcdSigOpsAMD64.image heap ∧ Linked G.p BtcdScriptAMD64.image heap ∧
      Linked G.p BtcdCoinsAMD64.image heap) → Midway G 136 u start q heap →
    Now G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551472#64) (G.deep + 488)
      (addAllWrites (u 4)) (addAllHolds (u 4) (u 0)) new (j * (3 * G.fee + V.total N) + e) heap →
    Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551472#64)
      (addAllHolds (u 4) (u 0)) cs heap →
    Pool G.base S ⟨u 4, ws, cost, start⟩ (u 4 + 18446744073709551472#64)
      (addAllHolds (u 4) (u 0)) hs heap →
    (∀ s ∈ cs, Away s hs) → (∀ s ∈ cs, Fresh G.base start heap cs₀ s) →
    CoinsIn G.base S V heap p cs t n → n + j ≤ N → AddSlots u body base height p d heap →
    q 0 = BitVec.ofNat 64 i → q 1 = u 4 + 18446744073709551548#64 →
    q 2 = BitVec.ofNat 64 body.outputs.val.length → q 3 = d →
    (∀ v last cs', (∀ s ∈ hs, Same s heap last) →
      CoinsIn G.base S V last p cs' (t.putAll ⟨height, base⟩ (body.creates.drop i)) (n + j) →
      (∀ s ∈ cs', Fresh G.base start last cs₀ s) → (∀ s ∈ cs', Away s hs) →
      (∀ s ∈ hs, Held G.base (u 4 + 18446744073709551472#64) last s) → claim v last) →
    Leads G.p G.lib ⟨0x7bfba1#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64CoinAddAllBase, u, g₀, start, fs⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q g heap cs t n e eq ⟨sigs, scripts, code⟩ mid now pool other far fresh coins le
      ⟨saved, map, first, at_, key, data, count⟩ at0 at1 at2 at3 finish
    obtain rfl : i = body.outputs.val.length := by omega
    delta addAllWrites addAllHolds at *
    xgo_resume 136
    xgo_run
    rw [ite_eq_right (lt_irrefl _)]
    xgo_run
    xgo_return
    refine finish _ _ cs (fun _ _ => same_refl) ?_ fresh far other.held
    rw [List.drop_eq_nil_of_le (by simp [TxBody.creates])]
    exact coins.grow lib (by omega)
  | succ j ih =>
    intro i q g heap cs t n e eq ⟨sigs, scripts, code⟩ mid now pool other far fresh coins le
      ⟨saved, map, first, at_, key, data, count⟩ at0 at1 at2 at3 finish
    delta addAllWrites addAllHolds at *
    have lt : i < body.outputs.val.length := by omega
    obtain ⟨shown, own, out⟩ := outs.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    xgo_resume 136
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run
    refine leads_callAdd (out := body.outputs.val[i]) (base := base) (height := height) (p := p)
      (n := n) (t := t) (o := ⟨body.txid, UInt32.ofNat i⟩)
      (b := S.data (d + BitVec.ofNat 64 (8 * i))) (v := u 0) rt tokens
      table lib type now pool other far sigs scripts code ?coins out
      (short _ (List.getElem_mem lt)) low ?stores ?link ?high ?clear ?forward ?lz ?hz ?top ?thread
      ?at10 ?at11 ?first ?at_ ?key ?deep ?sub ?use ?inner ?own ?own' ?cheap ?args view ?map ?off
      ?next
    case coins =>
      refine coins.same lib (pool.same (w := [(u 4 + 18446744073709551472#64, 144)]) ?_ ?_) <;>
        xgo_side
    case first => simp only [↓readPut]; cases base <;> rfl
    case cheap =>
      have := lib.mono (show n ≤ N by omega)
      rw [Nat.succ_mul j]
      exact (Nat.add_le_add_left this _).trans ((Nat.le_add_left _ _).trans
        (Nat.le_add_right _ _))
    case map => simp only [readMemory]
    case at11 => simp only [↓readPut, index_eight]
    case at_ => simp only [↓readPut]; exact height_low low
    case key =>
      refine keyAt_spend (fun k lt => ?_) ?_
      · refine .trans ((?_ : Copy heap _ _ (u 4 + 18446744073709551548#64) 32) k
          (by simpa using lt)) (key k lt)
        copy_halves 8
      · simp only [BitVec.add_assoc, addLiterals, readMemory, high_half]
        rw [height_low (by omega), height_stored (by omega)]
        exact congrArg _
          (UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)).symm
    case next =>
      clear pool other far coins
      xgo_next q heap ⟨other, bytes, cs', coins, pool, far, fresh'⟩
      xgo_run 321
      refine ih (i + 1) _ _ heap cs' _ (n + 1) e (by omega) ⟨sigs, scripts, code⟩
        (by xgo_midway) (now.cheaper ?_) pool other far (fun s mem => (fresh' s mem).trace fresh)
        coins (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_
        fun v last cs' same coins fresh far held =>
          finish v last cs' (fun s mem => same_trans (bytes s mem) (same s mem)) ?_ fresh far held
      · have := lib.mono (show n ≤ N by omega)
        rw [Nat.succ_mul j]
        omega
      case refine_6 => exact key.same (Hash256.length_val _) (by region)
      case refine_9 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add i 1).symm
      case refine_13 =>
        rw [creates_drop lt, Nat.add_comm j 1, ← Nat.add_assoc]
        exact coins
      all_goals first | simp only [↓readPut] | simp only [readMemory]
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
