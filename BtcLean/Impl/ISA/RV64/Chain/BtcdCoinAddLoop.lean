import BtcLean.Impl.ISA.RV64.Chain.BtcdCoinAdd
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxCoinbase
import BtcLean.Impl.ISA.RV64.Chain.Go.IdsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun

/-!
  # The parts of btcd's AddTxOuts on RV64

  Checked claims:
  * `leads_addCoinbase`: the inlined test for a coinbase.
  * `leads_addEach`: the loop adds the outputs one by one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {r u : Nat → Word} {m start heap : Memory}
  {t : CoinTable} {n height : Nat} {p sp : Word} {cs hs ws w new : List (Word × Nat)}
  {A : Activation} {post : State → Prop} {depth k : Nat}

/-- The ranges that `AddTxOuts` writes. The caller has the stack pointer `x`. -/
abbrev addAllWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551480#64, 136), (x + 8#64, 24)]

/-- The ranges that it relies on, apart from the coins and the ids. The view is at `v`. -/
abbrev addAllHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551480#64, 136), (x + 8#64, 24), (v, 8)]

set_option maxRecDepth 65536 in
/-- The test for a coinbase in `AddTxOuts`. Its result is in X5. -/
theorem leads_addCoinbase {tx : Tx} {x v b : Word} (lib : BlockLibrary G)
    (gl : Globals G S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdCoinsRV64.image m)
    (now : Now G S A (x + 18446744073709551480#64) depth (addAllWrites x) (addAllHolds x v) new k
      m)
    (pool : Pool G S A (x + 18446744073709551480#64) (addAllHolds x v) hs m)
    (deep : G.deep ≤ depth)
    (_ : Owned G.p.readable G.p.writable 8 (x + 18446744073709551480#64, 136))
    (args : Owned G.p.readable G.p.writable 8 (x + 8#64, 24)) (box : BoxAt G S b tx)
    (top : r 2 = x + 18446744073709551480#64) (thread : r 27 = G.thread) (at11 : r 11 = b)
    (saved : readLE m (x + 8#64) 8 = v) (saved' : readLE m (x + 16#64) 8 = b) :
    Leads G.p G.lib ⟨0x2f7b78#64, r, m⟩ (Meet G S A (x + 18446744073709551480#64) depth
      (addAllWrites x) (addAllHolds x v) new hs k m m 0x2f7bd4#64 fun q =>
        q 2 = x + 18446744073709551480#64 ∧ q 27 = G.thread ∧
          q 5 = (if tx.Coinbase then 1#64 else 0#64) ∧ q 11 = b) := by
  delta addAllWrites addAllHolds at *
  have at_ := box.msg
  have shown := at_.shown
  have within := at_.own
  have shown' := box.shown
  have within' := box.own
  have still := now.world.still
  have skirts := now.skirts
  have len := at_.ins.len
  have lt := at_.ins.small
  have rows := at_.inputs
  simp only [BitVec.add_assoc, addLiterals] at len
  have tell := coinbase_slots tx
  generalize slots tx = xs at *
  have single : BitVec.ofNat 64 xs.length + 18446744073709551615#64 = 0#64 ↔ xs.length = 1 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  go_run
  refine leads_branch (fun one => ?_) fun more => ?_
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (single.mp one)
    obtain ⟨shown', inside, one, rest⟩ := rows
    have vout := one.index
    have size : x.input.prevout.txid.bytes.length = 32 := x.input.prevout.txid.2
    have shownx := one.shown
    have ownx := one.own
    have mask : 18446744073709551615#64 >>> 32 = 4294967295#64 := by decide
    go_run
    rw [mask]
    refine leads_branch (fun last => ?_) fun other => ?_
    · go_run
      go_keep pool lib.texts x.input.prevout.txid.bytes (List.replicate 32 0) with q heap eq
      · rw [size]
      · exact one.hash
      · exact gl.zeroHash
      · rw [size, List.length_replicate]
      by_cases zero : x.input.prevout.txid.bytes = List.replicate 32 0
      · rw [ite_eq_left zero] at eq
        go_run 0x8c
        exact .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], by
          rw [ite_eq_left (tell.mpr ⟨x, rfl, (null_parts _).mpr ⟨last, zero⟩⟩)]
          simp only [↓readPut], by simp only [↓readPut]⟩, now, spares, pool, bytes⟩
      · rw [ite_eq_right zero] at eq
        go_run 0x8c
        refine .done ⟨rfl, ⟨by simp only [↓readPut], by simp only [↓readPut], ?_, by
          simp only [↓readPut]⟩, now, spares, pool, bytes⟩
        rw [ite_eq_right]
        · simp only [↓readPut]
        · rw [tell]
          rintro ⟨y, eq', null⟩
          cases eq'
          exact zero ((null_parts _).mp null).2
    · go_run 0x8c
      refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
        by simp only [↓readPut], ?_, by simp only [↓readPut]⟩ rfl
      rw [ite_eq_right]
      · simp only [↓readPut]
      · rw [tell]
        simp [null_parts, other]
  · go_run 0x8c
    refine now.met_keep pool (by region) (by region) ⟨by simp only [↓readPut],
      by simp only [↓readPut], ?_, by simp only [↓readPut]⟩ rfl
    rw [ite_eq_right]
    · simp only [↓readPut]
    · rw [tell]
      rintro ⟨y, rfl, -⟩
      exact more (single.mpr rfl)

/-- A height that the program has stored and loaded as a number of 32 bits. -/
theorem signed_height (low : height < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 height)) =
      BitVec.ofNat 64 height := by
  have : BitVec.ofNat 64 height < 2147483648#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  bv_decide

/-- What `AddTxOuts` keeps on its stack during the loop. -/
structure AddSlots (u : Nat → Word) (body : TxBody) (base : Bool) (height : Nat) (p : Word)
    (q : Nat → Word) (m : Memory) : Prop where
  /-- The stack pointer. -/
  top : q 2 = u 2 + 18446744073709551480#64
  /-- The goroutine. -/
  thread : q 27 = u 27
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551480#64) 8 = u 1
  /-- The view. -/
  view : readLE m (u 2 + 8#64) 8 = u 10
  /-- The map of the view. -/
  map : readLE m (u 10) 8 = p
  /-- The transaction is a coinbase. -/
  first : readLE m (u 2 + 18446744073709551555#64) 1 = if base then 1#64 else 0#64
  /-- The height. -/
  at_ : readLE m (u 2 + 24#64) 4 = BitVec.ofNat 64 height
  /-- The id. -/
  key : Symbolic.Bytes m (u 2 + 18446744073709551556#64) body.txid.bytes
  /-- The number of outputs. -/
  count : readLE m (u 2 + 18446744073709551600#64) 8 = BitVec.ofNat 64 body.outputs.val.length

/-- One output more. -/
theorem creates_drop {body : TxBody} {i : Nat} (lt : i < body.outputs.val.length) :
    body.creates.drop i =
      (⟨body.txid, UInt32.ofNat i⟩, body.outputs.val[i]) :: body.creates.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [TxBody.creates] using lt)]
  simp [TxBody.creates]

set_option maxRecDepth 65536 in
/-- The loop adds the outputs from the number `i` on. -/
theorem leads_addEach {body : TxBody} {d : Word} {base : Bool} {cost N : Nat}
    {cs₀ : List (Word × Nat)} {claim : (Nat → Word) → Memory → Prop} (rt : Runtime G)
    (tokens : TokenLibrary G) (table : OpcodeRecords G S) (lib : CoinMapLibrary G V)
    (type : Constant S btcdRV64CoinEntryTypeBase btcdRV64CoinEntryType)
    (outs : Pointers G S (OutputAt G S) d body.outputs.val)
    (few : body.outputs.val.length < 2 ^ 31)
    (short : ∀ o ∈ body.outputs.val, o.scriptPubKey.code.val.length < 2 ^ 31)
    (low : height < 2 ^ 31) (link : (u 1).toNat % 2 = 0) (thread : u 27 = G.thread)
    (frame : Owned G.p.readable G.p.writable 8 (u 2 + 18446744073709551480#64, 136))
    (args : Owned G.p.readable G.p.writable 8 (u 2 + 8#64, 24))
    (view : Shown G.p.readable 8 (u 10, 8))
    (away : Away (u 2 + 18446744073709551480#64, 136) [(u 2 + 8#64, 24), (u 10, 8)])
    (_ : Away (u 2 + 8#64, 24) [(u 10, 8)]) (j : Nat) :
    ∀ (i : Nat) (q : Nat → Word) (heap : Memory) (cs : List (Word × Nat)) (t : CoinTable)
      (n e : Nat), i + j = body.outputs.val.length →
    (Linked G.p BtcdJumpsRV64.image heap ∧ Linked G.p BtcdIndexRV64.image heap ∧
      Linked G.p BtcdSigOpsRV64.image heap ∧ Linked G.p BtcdScriptRV64.image heap ∧
      Linked G.p BtcdCoinsRV64.image heap) →
    Now G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551480#64) (G.deep + 448)
      (addAllWrites (u 2)) (addAllHolds (u 2) (u 10)) new (j * (3 * G.fee + V.total N) + e) heap →
    Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551480#64) (addAllHolds (u 2) (u 10)) cs
      heap →
    Pool G S ⟨u 2, ws, cost, start⟩ (u 2 + 18446744073709551480#64) (addAllHolds (u 2) (u 10)) hs
      heap →
    (∀ s ∈ cs, Away s hs) → (∀ s ∈ cs, Fresh G start heap cs₀ s) →
    CoinsIn G S V heap p cs t n → n + j ≤ N → AddSlots u body base height p q heap →
    q 7 = BitVec.ofNat 64 i → q 5 = BitVec.ofNat 64 body.outputs.val.length →
    q 6 = d + BitVec.ofNat 64 (8 * i) →
    (∀ v last cs', (∀ s ∈ hs, Same s heap last) →
      CoinsIn G S V last p cs' (t.putAll ⟨height, base⟩ (body.creates.drop i)) (n + j) →
      (∀ s ∈ cs', Fresh G start last cs₀ s) → (∀ s ∈ cs', Away s hs) →
      (∀ s ∈ hs, Held G (u 2 + 18446744073709551480#64) last s) → claim v last) →
    Leads G.p G.lib ⟨0x2f7ce0#64, q, heap⟩
      (Returned G ⟨btcdRV64CoinAddAllBase, u, start⟩ ws cost claim) := by
  induction j with
  | zero =>
    intro i q heap cs t n e eq ⟨jumps, reads, sigs, scripts, code⟩ now pool other far fresh coins le
      ⟨top, thread', back, saved, map, first, at_, key, count⟩ at7 at5 at6 finish
    obtain rfl : i = body.outputs.val.length := by omega
    delta addAllWrites addAllHolds at *
    go_run
    rw [ite_eq_right (lt_irrefl _)]
    go_run
    go_return
    refine finish _ _ cs (fun _ _ => same_refl) ?_ fresh far other.held
    rw [List.drop_eq_nil_of_le (by simp [TxBody.creates])]
    exact coins.grow lib (by omega)
  | succ j ih =>
    intro i q heap cs t n e eq ⟨jumps, reads, sigs, scripts, code⟩ now pool other far fresh coins le
      ⟨top, thread', back, saved, map, first, at_, key, count⟩ at7 at5 at6 finish
    delta addAllWrites addAllHolds at *
    have lt : i < body.outputs.val.length := by omega
    obtain ⟨shown, own, out⟩ := outs.at_ lt
    go_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    generalize at_a : d + BitVec.ofNat 64 (8 * i) = a at *
    have still := now.world.still
    have skirts := now.skirts
    go_run
    refine leads_callAdd (out := body.outputs.val[i]) (base := base) (height := height) (p := p)
      (n := n) (t := t) (o := ⟨body.txid, UInt32.ofNat i⟩) (b := S.data a) (v := u 10) rt tokens
      table lib type now pool other far jumps reads sigs scripts code ?coins out
      (short _ (List.getElem_mem lt)) low ?stores ?link ?top ?thread ?at10 ?at11 ?first ?at_ ?key
      ?deep ?sub ?use ?inner ?own ?cheap ?args view ?map ?off ?next
    case coins =>
      refine coins.same lib (pool.same (w := [(u 2 + 18446744073709551480#64, 136)]) ?_ ?_) <;>
        go_side
    case first => simp only [↓readPut]; cases base <;> rfl
    case at_ => simp only [↓readPut]; exact signed_height low
    case cheap =>
      have := lib.mono (show n ≤ N by omega)
      rw [Nat.succ_mul j]
      exact (Nat.add_le_add_left this _).trans ((Nat.le_add_left _ _).trans
        (Nat.le_add_right _ _))
    case map => simp only [readMemory]
    case key =>
      refine keyAt_spend (fun k lt => ?_) ?_
      · refine .trans (copy_halves (n := 8) (m := heap) (b := u 2 + 18446744073709551556#64)
          (fun k lt => ?_) k (by simpa using lt)) (key k lt)
        interval_cases k <;> simp only [Nat.reduceMul, BitVec.add_assoc, addLiterals,
          readMemory] <;> exact half_copied _ _
      · simp only [BitVec.add_assoc, addLiterals, readMemory]
        rw [signed_height (by omega), height_stored (by omega)]
        exact congrArg _ 
          (UInt32.toNat_ofNat_of_lt' (show i < 4294967296 by omega)).symm
    case next =>
      clear pool other far coins
      go_next q heap ⟨other, bytes, cs', coins, pool, far, fresh'⟩
      go_run 0x198
      refine ih (i + 1) _ heap cs' _ (n + 1) e (by omega) ⟨jumps, reads, sigs, scripts, code⟩
        (now.cheaper ?_) pool other far (fun s mem => (fresh' s mem).trace fresh) coins (by omega)
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ fun v last cs' same coins fresh far held =>
          finish v last cs' (fun s mem => same_trans (bytes s mem) (same s mem)) ?_ fresh far held
      · have := lib.mono (show n ≤ N by omega)
        rw [Nat.succ_mul j]
        omega
      case refine_9 => exact key.same (Hash256.length_val _) (by region)
      case refine_13 =>
        simp only [↓readPut, ← at_a, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
      case refine_14 =>
        rw [creates_drop lt, Nat.add_comm j 1, ← Nat.add_assoc]
        exact coins
      case refine_11 =>
        simp only [↓readPut]
        exact (BitVec.ofNat_add i 1).symm
      case refine_3 =>
        simp only [↓readPut]
        exact thread.symm
      all_goals first | simp only [↓readPut] | simp only [readMemory]
    all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
