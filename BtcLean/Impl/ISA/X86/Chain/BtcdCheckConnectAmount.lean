import BtcLean.Impl.ISA.RV64.Chain.Go.RulesAt
import BtcLean.Impl.ISA.RV64.Chain.JoinTxs
import BtcLean.Impl.ISA.X86.Chain.CheckConnectErrors
import BtcLean.Impl.ISA.X86.Chain.CheckConnectKept

/-!
  # The amount of the coinbase transaction in btcd's checkConnectBlock on x86-64

  Checked claims:
  * `leads_checkOuts`: the loop adds the amounts of the outputs.
  * `subsidy_shifted`: the shift of the binary gives the block subsidy.
  * `checkError_amount`: the piece of code for too high an amount returns a RuleError.
  * `leads_checkLimit` and `leads_checkAmount`: the function goes on to `canFastAdd` if the
    coinbase transaction gets at most the subsidy and the fees. Otherwise it returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins BoxAt CoinMapView Fresh Given Now OutputAt
  Pointers Pool RulesAt same_all same_trans)
open BtcLean.Impl.ISA.RV64.Chain (JoinTxs)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u r : Nat → Word} {start m : Memory}
  {ws hs₀ zs ks : List (Word × Nat)} {cost depth k D : Nat} {i c p : Word} {bs : List Word}
  {txs : List Tx} {claim : (Nat → Word) → Memory → Prop} {g₀ g : Flags} {fs : Word}

/-- The subsidy after less than 2^31 halvings is the shifted first subsidy, or zero. -/
theorem subsidy_shifted {a b : Nat} (low : a < 2 ^ 31) (small : b < 2 ^ 31) (pos : 0 < b) :
    (5000000000#64 >>>
        ((BitVec.signExtend 64 (((BitVec.ofNat 64 a).setWidth 32).sdiv
          ((BitVec.ofNat 64 b).setWidth 32))).toNat % 64) &&&
      0#64 - if (BitVec.signExtend 64 (((BitVec.ofNat 64 a).setWidth 32).sdiv
          ((BitVec.ofNat 64 b).setWidth 32))).toNat < 64 then 1#64 else 0#64) =
      BitVec.ofNat 64 (blockSubsidy b a) := by
  have less : a / b < 2 ^ 31 := lt_of_le_of_lt (Nat.div_le_self _ _) low
  rw [narrow_ofNat, narrow_ofNat, Wide.sdiv_small low small pos, signed_small less,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a / b < 2 ^ 64 by omega), blockSubsidy]
  generalize a / b = n at less ⊢
  by_cases lt : n < 64
  · rw [ite_eq_left lt, ite_eq_right (by omega), Nat.mod_eq_of_lt lt]
    clear less
    revert n
    decide
  · rw [ite_eq_right lt, ite_eq_left (by omega)]
    exact BitVec.and_zero

set_option maxRecDepth 65536 in
/-- The loop adds the amounts of the outputs from the output `i` to the sum `s`. -/
theorem leads_checkOuts {post : State → Prop}
    (code : CheckConnectCode G m) (still : Still S.I S.start m) {n : Nat} (small : n < 2 ^ 63)
    (xs : List TxOut) {i s : Nat} (count : i + xs.length = n) (len : r 2 = BitVec.ofNat 64 n)
    (index : r 0 = BitVec.ofNat 64 i) (total : r 1 = BitVec.ofNat 64 s)
    (rows : Pointers G.base S (OutputAt G.base S) (r 6 + BitVec.ofNat 64 (8 * i)) xs)
    (next : ∀ q g, q 1 = BitVec.ofNat 64 (s + (xs.map fun o => o.value.toNat).sum) →
      Keeps [2, 4, 5, 6, 7, 8, 14, 46, 47, 48] q r → Leads G.p G.lib ⟨0x7ccd9a#64, q, g, m, fs⟩
        post) :
    Leads G.p G.lib ⟨0x7ccd95#64, r, g, m, fs⟩ post := by
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coins⟩, connect⟩, header⟩, flags, indexes,
    views⟩ := code
  induction xs generalizing r i s g with
  | nil =>
    obtain rfl : i = n := by simpa using count
    xgo_run
    rw [ite_eq_right (by omega)]
    exact next _ _ (by simpa using total) (by x_keeps)
  | cons x xs ih =>
    obtain ⟨shown, own, one, rest⟩ := rows
    rw [← index_eight] at shown own one
    have value := one.value
    have shown' : Shown (reads G.p) 8 (S.data (r 6 + BitVec.ofNat 64 i <<< 3), 32) := one.shown
    change Shown (reads G.p) 8 (r 6 + BitVec.ofNat 64 i <<< 3, 8) at shown
    have own' := one.own
    rw [List.length_cons] at count
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc] at next
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 1269
    refine ih (i := i + 1) (s := s + x.value.toNat) (by omega) ?len ?index ?total ?rows
      fun q g sum kept => next q g sum (by x_keeps)
    all_goals simp only [↓readPut]
    case index => exact (BitVec.ofNat_add i 1).symm
    case total => exact (BitVec.ofNat_add s x.value.toNat).symm
    case rows =>
      rwa [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]

set_option maxRecDepth 65536 in
/-- The coinbase transaction gets more than the subsidy and the fees. -/
theorem checkError_amount (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (cheap : 4 * G.fee ≤ k)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D) :
    CheckError G S V u g₀ start fs ws cost depth k i c p bs txs hs₀ zs ks m 0x7cce85#64 claim := by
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
  have able := now.able
  xgo_run
  xgo_keep other rt.convT64 _ _ _ _ _ with q₁ heap ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace other := other.cons_unseen was able (by region) unseen₁
  have first := bytes
  clear was able bytes
  have was := other
  have able := now.able
  xgo_run
  xgo_keep other rt.convT64 _ _ _ _ _ with q₂ heap ⟨some₂, held₂, unseen₂, box₂, value₂⟩
  replace other := other.cons_unseen was able (by region) unseen₂
  replace first := same_all first bytes
  clear was able bytes
  have was := other
  have able := now.able
  xgo_run
  xgo_keep other lib.errors.sprintf _ _ _ _ _ [(q₁ 0, 8), (q₂ 0, 8)] 2
    with q₃ heap ⟨short, made', text⟩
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

variable {d : Word} {P : ChainParams} {flags : Script.Flags} {height fees : Nat}
  {q : Nat → Word} {heap : Memory} {new hs : List (Word × Nat)} {t : CoinTable} {n : Nat}
  {coins : List Coin} {e : Nat}

set_option maxRecDepth 65536 in
/-- The function compares the outputs of the coinbase transaction with the subsidy and the fees. -/
theorem leads_checkLimit {out sub : Nat} (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (deep : G.deep ≤ depth) (cheap : 4 * G.fee ≤ k)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D)
    (state : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs txs
      hs₀ hs zs ks (u 6) n t coins e m heap)
    (mid : Midway G 232 u start q heap)
    (hash : readLE heap (u 4 + 18446744073709551536#64) 8 = u 3 + 16#64)
    (free : readLE heap i 4 = 0#64) (free' : readLE heap c 4 = 0#64)
    (fits : fees < 2 ^ 63) (less : sub ≤ 5000000000) (little : out ≤ 2100000000000000)
    (at0 : q 0 = BitVec.ofNat 64 out) (at1 : q 1 = BitVec.ofNat 64 fees + BitVec.ofNat 64 sub)
    (at3 : q 3 = u 0)
    (bad : ∀ q last, q 0 = ruleErrorTable → (∀ s ∈ ks, Same s m last) → readLE last i 4 = 0#64 →
      readLE last c 4 = 0#64 → ¬(fees + sub < 2 ^ 63 ∧ out ≤ fees + sub) → claim q last)
    (done : ∀ q g, fees + sub < 2 ^ 63 → out ≤ fees + sub → q 0 = u 0 → q 3 = u 3 + 16#64 →
      Midway G 232 u start q heap →
      Leads G.p G.lib ⟨0x7cce28#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7cce18#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  have code := state.code
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coins'⟩, connect⟩, header⟩, flags', indexes,
    views⟩ := code
  have now := state.now
  xgo_resume 232
  xgo_run
  rw [← BitVec.ofNat_add, toInt_small (a := out) (by omega)]
  have error := checkError_amount (claim := claim) (g₀ := g₀) (fs := fs) (ws := ws) (k := k)
    (txs := txs) (bs := bs) (p := p) (hs₀ := hs₀) (zs := zs) (ks := ks) (m := m) lib gl deep cheap
    ready big
  by_cases fits' : fees + sub < 2 ^ 63
  · rw [toInt_small fits']
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact error q _ heap new hs t n coins e state mid free free'
        fun w last table same free free' => bad w last table same free free' (by omega)
    · xgo_run 1416
      refine done _ _ fits' (by omega) ?rax ?rbx ?mid
      case mid => xgo_midway
      all_goals simp only [↓readPut]
  · have negative : (BitVec.ofNat 64 (fees + sub)).toInt < (out : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        ite_eq_right (by omega)]
      omega
    rw [ite_eq_left negative]
    exact error q _ heap new hs t n coins e state mid free free'
      fun w last table same free free' => bad w last table same free free' (by omega)

set_option maxRecDepth 65536 in
/-- The function goes on if the coinbase transaction gets at most the subsidy and the fees.
Otherwise it returns a RuleError. -/
theorem leads_checkAmount (lib : CoinRuntime G V) (gl : CoinInputs G S) (deep : G.deep ≤ depth)
    (cheap : 4 * G.fee ≤ k)
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D)
    (rows : Pointers G.base S (BoxAt G.base S) d txs) (list : JoinTxs txs) (some : txs ≠ [])
    (field : Shown (reads G.p) 8 (u 0 + 48#64, 8)) (field' : Within S.I (u 0 + 48#64, 8))
    (rules : RulesAt G.base S (S.data (u 0 + 48#64)) P)
    (low : height < 2 ^ 31)
    (node : Shown (reads G.p) 4 (u 3 + 56#64, 4)) (node' : Within S.I (u 3 + 56#64, 4))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (at_ : readLE S.start (u 3 + 56#64) 4 = BitVec.ofNat 64 height)
    (state : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs txs
      hs₀ hs zs ks (u 6) n t coins e m heap)
    (mid : Midway G 232 u start q heap)
    (kept : CheckConnectKept u p d txs.length flags heap)
    (free : readLE heap i 4 = 0#64) (free' : readLE heap c 4 = 0#64)
    (at0 : q 0 = d) (at3 : q 3 = BitVec.ofNat 64 txs.length) (at8 : q 8 = BitVec.ofNat 64 fees)
    (fits : fees < 2 ^ 63)
    (bad : ∀ q last, q 0 = ruleErrorTable → (∀ s ∈ ks, Same s m last) → readLE last i 4 = 0#64 →
      readLE last c 4 = 0#64 →
      ¬(fees + blockSubsidy P.subsidyHalvingInterval height < 2 ^ 63 ∧
        (txs.head?.map Tx.valueOut).getD 0 ≤
          fees + blockSubsidy P.subsidyHalvingInterval height) → claim q last)
    (done : ∀ q g, fees + blockSubsidy P.subsidyHalvingInterval height < 2 ^ 63 →
      (txs.head?.map Tx.valueOut).getD 0 ≤
        fees + blockSubsidy P.subsidyHalvingInterval height →
      q 0 = u 0 → q 3 = u 3 + 16#64 → Midway G 232 u start q heap →
      Leads G.p G.lib ⟨0x7cce28#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim)) :
    Leads G.p G.lib ⟨0x7ccd6b#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  have code := state.code
  have whole := code
  obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coins'⟩, connect⟩, header⟩, flags', indexes,
    views⟩ := code
  obtain ⟨chain_, node_, block_, view_, list_, map_, count_, rows_, hash_, best_, word_, hashes_,
    witness_⟩ := kept
  have money : Consensus.maxMoney = 2100000000000000 := by decide
  obtain _ | ⟨tx, rest⟩ := txs
  · exact absurd rfl some
  obtain ⟨shown, own, box, -⟩ := rows
  have msg := box.msg
  have shown : Shown (reads G.p) 8 (d, 8) := shown
  have txShown : Shown (reads G.p) 8 (S.data (S.data d), 64) := msg.shown
  have txOwn := msg.own
  have boxShown : Shown (reads G.p) 8 (S.data d, 64) := box.shown
  have boxOwn := box.own
  have len := msg.outs.len
  have few := msg.outs.room
  have sums := list.sums tx (.head _)
  rw [money] at sums
  have count := list.length
  have still := state.now.world.still
  obtain ⟨cap, space, fit, small⟩ := few
  have now := state.now
  xgo_resume 232
  xgo_run
  rw [ite_eq_right (RV64.Go.count_ne_zero (by omega) (by simp))]
  xgo_run 1269
  refine leads_checkOuts whole still (n := tx.body.outputs.val.length) (by omega)
    tx.body.outputs.val (i := 0) (s := 0) (by omega) ?len ?index ?total ?rows
    fun v g' sum regs => ?after
  case index => simp only [↓readPut]
  case total => simp only [↓readPut]
  case rows =>
    simp only [↓readPut]
    simpa only [Nat.mul_zero, BitVec.add_zero] using msg.outputs
  case len => simp only [↓readPut]
  case after =>
    have at8' : v 8 = BitVec.ofNat 64 fees := (regs 8 (by simp)).trans (by simp only [↓readPut])
    have interval := rules.interval
    have shown₁ : Shown (reads G.p) 4 (S.data (u 0 + 48#64) + 136#64, 16) := rules.shown
    have own₁ := rules.own
    have small₁ := rules.small
    have kept_q : ∀ j ∈ [4, 5, 14, 46, 47, 48], v j = q j := fun j mem =>
      (regs j (by revert mem; revert j; decide)).trans (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        have top := mid.top
        have base := mid.base
        simp only [subLiteral] at top base
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [↓readPut, top, base, mid.thread, mid.low, mid.high])
    have mid' : Midway G 232 u start v heap :=
      ⟨(kept_q 4 (by simp)).trans mid.top, (kept_q 5 (by simp)).trans mid.base,
        (kept_q 14 (by simp)).trans mid.thread, (kept_q 46 (by simp)).trans mid.low,
        (kept_q 47 (by simp)).trans mid.high,
        by
          change (v 48).getLsbD 0 = false
          rw [kept_q 48 (by simp)]
          exact mid.forward,
        mid.back, mid.saved⟩
    clear regs mid kept_q
    have mid := mid'
    xgo_resume 232
    xgo_run
    have zero_iff : BitVec.setWidth 32 (BitVec.ofNat 64 P.subsidyHalvingInterval) = 0#32 ↔
        P.subsidyHalvingInterval = 0 := by
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      · intro h
        rw [h]
        rfl
    refine leads_branch (fun yes => ?_) fun no => ?_
    · xgo_run 1400
      have zero := zero_iff.mp yes
      have value : blockSubsidy P.subsidyHalvingInterval height = 5000000000 := by
        rw [zero, blockSubsidy, Nat.div_zero]
        rfl
      rw [value] at bad done
      refine leads_checkLimit (out := tx.valueOut) (sub := 5000000000) (fees := fees) lib gl deep
        cheap ready big state ?mid hash_ free free' fits le_rfl sums ?at0 ?at1 ?at3 bad
        fun w g'' one two rax rbx mid'' => done w g'' one two rax rbx mid''
      case mid => xgo_midway
      all_goals simp only [↓readPut]
      case at0 => rw [Nat.zero_add, Tx.valueOut]
    · have positive : 0 < P.subsidyHalvingInterval :=
        Nat.pos_of_ne_zero fun zero => no (zero_iff.mpr zero)
      have minus_one :
          BitVec.setWidth 32 (BitVec.ofNat 64 P.subsidyHalvingInterval) ≠ 4294967295#32 := by
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        omega
      xgo_run 1400
      rw [ite_eq_right minus_one]
      xgo_run 1400
      simp only [subsidy_shifted low small₁ positive]
      have bound := blockSubsidy_le_initial P.subsidyHalvingInterval height
      refine leads_checkLimit (out := tx.valueOut)
        (sub := blockSubsidy P.subsidyHalvingInterval height) (fees := fees) lib gl deep cheap ready
        big state ?mid2 hash_ free free' fits bound sums ?bt0 ?bt1 ?bt3 bad
        fun w g'' one two rax rbx mid'' => done w g'' one two rax rbx mid''
      case mid2 => xgo_midway
      all_goals simp only [↓readPut]
      case bt0 => rw [Nat.zero_add, Tx.valueOut]

end BtcLean.Impl.ISA.X86.Chain
