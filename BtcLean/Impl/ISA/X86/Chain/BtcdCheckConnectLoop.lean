import BtcLean.Impl.ISA.BlockRules.BlockJoin
import BtcLean.Impl.ISA.RV64.Chain.Go.Built
import BtcLean.Impl.ISA.RV64.Chain.JoinTxs
import BtcLean.Impl.ISA.X86.Chain.CheckConnectErrors
import BtcLean.Impl.ISA.X86.Chain.CheckConnectKept
import BtcLean.Impl.ISA.X86.Chain.CheckConnectRegs
import BtcLean.Impl.ISA.X86.Chain.CheckConnectShort
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # The loop over the transactions of btcd's checkConnectBlock on x86-64

  For each transaction the function adds its signature operation cost, checks its inputs and
  connects it to the view.

  Checked claims:
  * `leads_checkLoop`: the loop returns a RuleError exactly when `CoinTable.Joins` has no result,
    and otherwise ends with the view and the fees of that result.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus (maxBlockSigOpsCost maxMoney)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins BoxAt CoinMapView Fresh Given MaturityAt Now
  Pointers Pool SpentAt same_all same_trans)
open BtcLean.Impl.ISA.RV64.Chain (Bounded JoinTxs)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {u : Nat → Word} {start m : Memory}
  {ws hs₀ zs ks : List (Word × Nat)} {cost depth e D height : Nat} {i c p d : Word}
  {bs : List Word} {txs : List Tx} {flags : BtcLean.Script.Flags}
  {claim : (Nat → Word) → Memory → Prop} {g₀ : Flags} {fs : Word}

/-- The loop and its errors take at most this much from the heap. The view has at most `n`
keys. -/
def checkLoopCost (G : Program) (V : CoinMapView) : List Tx → Nat → Nat
  | [], _ => 3 * G.fee
  | tx :: txs, n => sigCost G tx + inputsCost G tx + connectTxCost G V tx n +
      checkLoopCost G V txs (n + tx.body.outputs.val.length)

/-- The errors of the loop keep this much. -/
theorem checkLoopCost_low (G : Program) (V : CoinMapView) (l : List Tx) (n : Nat) :
    3 * G.fee ≤ checkLoopCost G V l n := by
  induction l generalizing n with
  | nil => exact le_rfl
  | cons tx l ih => exact le_trans (ih _) (Nat.le_add_left _ _)

/-- A signed sum of fees that does not fit is below the first summand. -/
theorem fees_wrap {a b : Nat} (low : a < 2 ^ 63) (small : b ≤ 2100000000000000)
    (high : 2 ^ 63 ≤ a + b) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toInt < (BitVec.ofNat 64 a).toInt := by
  rw [toInt_small low, ← BitVec.ofNat_add, BitVec.toInt_ofNat', Int.bmod]
  omega

set_option maxRecDepth 65536 in
/-- The loop goes on with the transaction `j`. Those before have the signature operation cost
`sum` and the fees `fees`. -/
theorem leads_checkLoop (lib : CoinRuntime G V) (gl : CoinInputs G S)
    (rows : Pointers G.base S (BoxAt G.base S) d txs) (list : JoinTxs txs)
    (at_bs : ∀ j < txs.length, bs[j]? = some (S.data (d + BitVec.ofNat 64 (8 * j))))
    (low : height < 2 ^ 31) (field : Shown (reads G.p) 8 (u 0 + 48#64, 8))
    (field' : Within S.I (u 0 + 48#64, 8)) (old : MaturityAt G.base S (S.data (u 0 + 48#64)))
    (node : Shown (reads G.p) 4 (u 3 + 56#64, 4)) (node' : Within S.I (u 3 + 56#64, 4))
    (at_ : readLE S.start (u 3 + 56#64) 4 = BitVec.ofNat 64 height)
    (view : Shown (reads G.p) 8 (u 7, 8))
    (args : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 40))
    (ready : Ready G S u start
      [(u 4 + 8#64, 40), (u 7 + 8#64, 32), (i, 4), (c, 4)] [(u 7, 8)] D cost)
    (big : 240 ≤ D) (deep : G.deep + 920 ≤ depth) (rest r : Nat) :
    ∀ (j sum fees k n : Nat) (q : Nat → Word) (g : Flags) (heap : Memory)
      (hs new : List (Word × Nat)) (t : CoinTable) (coins : List Coin),
      j + r = txs.length → sum ≤ maxBlockSigOpsCost → fees < 2 ^ 63 →
      checkLoopCost G V (txs.drop j) n + rest ≤ k → (∀ tx ∈ txs, ShortSpends t tx) →
    CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k p bs txs hs₀ hs zs
      ks (u 6) n t coins (((txs.drop j).flatMap spentBy).length + e) m heap →
    Midway G 232 u start q heap → CheckConnectKept u p d txs.length flags heap →
    readLE heap i 4 = 0#64 → readLE heap c 4 = 0#64 →
    CheckConnectRegs d txs.length j sum fees flags q →
    (∀ q last, q 0 = ruleErrorTable → (∀ s ∈ ks, Same s m last) → readLE last i 4 = 0#64 →
      readLE last c 4 = 0#64 →
      (¬∃ t' fees', CoinTable.Joins flags height t (txs.drop j) sum fees t' fees') →
      claim q last) →
    (∀ (q : Nat → Word) (g : Flags) (heap : Memory) (hs new : List (Word × Nat)) (k' n' : Nat)
      (t' : CoinTable) (coins' : List Coin) (sum' fees' : Nat),
      CoinTable.Joins flags height t (txs.drop j) sum fees t' fees' → fees' < 2 ^ 63 →
      rest ≤ k' →
      CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new k' p bs txs hs₀ hs
        zs ks (u 6) n' t' coins' e m heap →
      Midway G 232 u start q heap → CheckConnectKept u p d txs.length flags heap →
      readLE heap i 4 = 0#64 → readLE heap c 4 = 0#64 → q 0 = d →
      q 3 = BitVec.ofNat 64 txs.length → q 8 = BitVec.ofNat 64 fees' →
      q 9 = BitVec.ofNat 64 sum' →
      Leads G.p G.lib ⟨0x7ccd6b#64, q, g, heap, fs⟩
        (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim)) →
    Leads G.p G.lib ⟨0x7ccb60#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) := by
  have small_len := list.length
  induction r with
  | zero =>
    intro j sum fees k n q g heap hs new t coins eq sum_le fees_lt cheap short state mid kept
      free free' regs _ done
    obtain rfl : j = txs.length := by omega
    obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
    have code' := code
    obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
      views⟩ := code'
    obtain ⟨rows_, count, index, -, -, paid, total⟩ := regs
    delta checkConnectWrites checkConnectHolds at *
    have ready' := ready
    xgo_resume 232
    xgo_run
    rw [ite_eq_left le_rfl]
    rw [List.drop_length] at cheap spent done
    refine done _ _ _ hs new k n t coins sum fees ⟨rfl, rfl⟩ fees_lt
      (by simp only [checkLoopCost] at cheap; omega)
      ⟨code, now, pool, other, off, far, table, by simpa using spent, fresh, same⟩
      (by xgo_midway) kept free free' rows_ count paid total
  | succ r ih =>
    intro j sum fees k n q g heap hs new t coins eq sum_le fees_lt cheap short state mid kept
      free free' regs bad done
    have lt : j < txs.length := by omega
    obtain ⟨code, now, pool, other, off, far, table, spent, fresh, same⟩ := state
    obtain ⟨shown, own', box⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have code' := code
    obtain ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
      views⟩ := code'
    obtain ⟨chain, node_, block, view_, list_, map, count_, rows_, hash, best, word, hashes,
      witness⟩ := kept
    obtain ⟨at0, at3, at2, at1, at6, at8, at9⟩ := regs
    delta checkConnectWrites checkConnectHolds at *
    have ready' := ready
    have bound := list.small _ (List.getElem_mem lt)
    have few := list.few _ (List.getElem_mem lt)
    have pos := list.pos _ (List.getElem_mem lt)
    have sums := list.sums _ (List.getElem_mem lt)
    have first := list.first j lt
    have shortNow := short _ (List.getElem_mem lt)
    have here := at_bs j lt
    have there := List.getElem?_eq_getElem lt
    rw [List.drop_eq_getElem_cons lt] at bad done cheap
    rw [List.drop_eq_getElem_cons lt, List.flatMap_cons, List.length_append, Nat.add_assoc] at spent
    rw [checkLoopCost] at cheap
    have tail := checkLoopCost_low G V (txs.drop (j + 1)) (n + txs[j].body.outputs.val.length)
    obtain ⟨hpool, zpool⟩ := pool.split
    have others := zpool.join other
    have offs : ∀ s ∈ hs, Away s (zs ++ ks) := fun s mem x one =>
      (List.mem_append.mp one).elim (far s mem x) (off s (List.mem_append_left _ mem) x)
    xgo_resume 232
    xgo_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 732
    simp only [index_eight]
    xgo_run
    refine leads_callSigCost (i := j) (tx := txs[j]) (flags := flags) (n := n) (t := t) (p := p)
      (v := u 7) (hs := hs) (ks := zs ++ ks) lib gl now hpool others offs
      ⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩ table here there bound.1 bound.2.1
      shortNow ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11 ?a12 ?a13 ?a14 deep ?a15 ?a16 ?a17 ?a18
      ?a19 ?a20 ?a21 view ?a22 ?a23 ?next
    case a20 => omega
    case a22 => simp only [readMemory]
    case a12 =>
      have zero : BitVec.ofNat 64 j = 0#64 ↔ txs[j].Coinbase := by
        rw [first]
        refine ⟨fun h => ?_, fun h => by rw [h]⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      simp only [↓readPut]
      rw [blend_read_8]
      exact if_congr zero rfl rfl
    case a13 =>
      simp only [↓readPut]
      rw [← at1]
      exact BitVec.eq_of_toNat_eq (by simp)
    case a14 =>
      simp only [↓readPut]
      exact at6
    case next =>
      xgo_next q₁ heap₁ ⟨others₁, bytes₁, hs₁, table₁, pool₁, far₁, fresh₁, cost_⟩
      obtain ⟨zpool₁, other₁⟩ := others₁.split
      replace same : ∀ s ∈ ks, Same s m heap₁ := fun s mem =>
        same_trans (same s mem) (bytes₁ s (List.mem_append_right _ mem))
      replace spent := spent.same fun s mem => bytes₁ s (List.mem_append_left _ mem)
      replace fresh : ∀ s ∈ hs₁ ++ zs, Fresh G.base start heap₁ (hs₀ ++ zs) s := fun s mem =>
        (List.mem_append.mp mem).elim
          (fun h => (fresh₁ s h).trace fun o one => fresh o (List.mem_append_left _ one))
          fun h => Fresh.later (fresh s (List.mem_append_right _ h)) (zpool₁.held s h) .refl
      replace off : ∀ s ∈ hs₁ ++ zs, Away s ks := fun s mem =>
        (List.mem_append.mp mem).elim
          (fun h x one => far₁ s h x (List.mem_append_right _ one))
          fun h => off s (List.mem_append_right _ h)
      replace far : ∀ s ∈ hs₁, Away s zs := fun s h x one =>
        far₁ s h x (List.mem_append_left _ one)
      have code₁ : CheckConnectCode G heap₁ :=
        ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
          views⟩
      have kept₁ : CheckConnectKept u p d txs.length flags heap₁ := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [readMemory]
      have free₁ : readLE heap₁ i 4 = 0#64 := by simp only [readMemory]
      have free₁' : readLE heap₁ c 4 = 0#64 := by simp only [readMemory]
      have slot₁ : readLE heap₁ (u 4 + 18446744073709551456#64) 8 = BitVec.ofNat 64 j := by
        simp only [readMemory]
      have slot₂ : readLE heap₁ (u 4 + 18446744073709551448#64) 8 = BitVec.ofNat 64 fees := by
        simp only [readMemory]
      have slot₃ : readLE heap₁ (u 4 + 18446744073709551440#64) 8 = BitVec.ofNat 64 sum := by
        simp only [readMemory]
      have slot₄ : readLE heap₁ (u 4 + 18446744073709551512#64) 8 =
          S.data (d + BitVec.ofNat 64 (8 * j)) := by
        simp only [readMemory]
      cases step₁ : t.costOf? flags txs[j] with
      | none =>
        rw [step₁] at cost_
        change q₁ 3 = ruleErrorTable at cost_
        xgo_run
        xgo_return
        refine bad _ _ (by simp only [↓readPut]) same free₁ free₁'
          fun ⟨_, _, _, some_, _⟩ => ?_
        rw [step₁] at some_
        cases some_
      | some cost₁ =>
        rw [step₁] at cost_
        obtain ⟨zero, value⟩ := cost_
        have small := CoinTable.cost_small step₁ bound.1 few shortNow.items
        have limit : maxBlockSigOpsCost = 80000 := by decide
        have added : (BitVec.ofNat 64 cost₁ + BitVec.ofNat 64 sum).toInt = (cost₁ + sum : Nat) := by
          rw [← BitVec.ofNat_add, toInt_small (by omega)]
        have total : BitVec.ofNat 64 cost₁ + BitVec.ofNat 64 sum =
            BitVec.ofNat 64 (sum + cost₁) := by
          rw [← BitVec.ofNat_add, Nat.add_comm]
        have state₁ : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new
            (k - sigCost G txs[j]) p bs txs hs₀ hs₁ zs ks (u 6) n t coins
            ((spentBy txs[j]).length + (((txs.drop (j + 1)).flatMap spentBy).length + e)) m heap₁ :=
          ⟨code₁, now, pool₁.join zpool₁, other₁, off, far, table₁, spent, fresh, same⟩
        have over (large : ¬sum + cost₁ ≤ 80000) (q' : Nat → Word) (g' : Flags)
            (mid' : Midway G 232 u start q' heap₁) :
            Leads G.p G.lib ⟨0x7cccb4#64, q', g', heap₁, fs⟩
              (Returned G ⟨btcdAMD64ConnectBlockBase, u, g₀, start, fs⟩ ws cost claim) :=
          checkError_cost lib gl (by omega) (by omega) ready' big q' g' heap₁ _ _ _ _ _ _ state₁
            mid' free₁ free₁' fun q last error same' f f' => bad q last error same' f f'
              fun ⟨_, _, c', some_, le, _⟩ => by
                rw [step₁] at some_
                cases some_
                rw [limit] at le
                omega
        xgo_run
        rw [added, toInt_small (by omega), ite_eq_right (by omega)]
        xgo_run
        rw [added]
        refine leads_branch (fun large => ?_) fun cover => ?_
        · exact over (by simp at large; omega) _ _ (by xgo_midway)
        have fits' : sum + cost₁ ≤ 80000 := by simp at cover; omega
        clear over state₁
        xgo_run
        have offs₁ : ∀ s ∈ hs₁, Away s (zs ++ ks) := fun s h x one =>
          (List.mem_append.mp one).elim (far s h x) (off s (List.mem_append_left _ h) x)
        refine leads_callInputs (i := j) (tx := txs[j]) (height := height) (n := n) (t := t)
          (p := p) (v := u 7) (hs := hs₁) (ks := zs ++ ks) lib gl now pool₁ (zpool₁.join other₁)
          offs₁ ⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩ table₁ here there bound.1
          bound.2.1 pos sums low ?b1 ?b2 ?b3 ?b4 ?b5 ?b6 ?b7 ?b8 ?b9 ?b10 ?b11 ?b12 ?b13 (by omega)
          ?b15 ?b16 ?b17 ?b18 ?b19 ?b20 ?b21 view ?b22 ?b23 ?later
        case b20 => omega
        case b22 => simp only [readMemory]
        case b13 =>
          simp only [↓readPut]
          exact old
        case b11 =>
          simp only [↓readPut]
          exact height_low low
        case later =>
          xgo_next q₂ heap₂ ⟨others₂, bytes₂, hs₂, table₂, pool₂, far₂, fresh₂, verdict, fee_⟩
          obtain ⟨zpool₂, other₂⟩ := others₂.split
          replace same : ∀ s ∈ ks, Same s m heap₂ := fun s mem =>
            same_trans (same s mem) (bytes₂ s (List.mem_append_right _ mem))
          replace spent := spent.same fun s mem => bytes₂ s (List.mem_append_left _ mem)
          replace fresh : ∀ s ∈ hs₂ ++ zs, Fresh G.base start heap₂ (hs₀ ++ zs) s := fun s mem =>
            (List.mem_append.mp mem).elim
              (fun h => (fresh₂ s h).trace fun o one => fresh o (List.mem_append_left _ one))
              fun h => Fresh.later (fresh s (List.mem_append_right _ h)) (zpool₂.held s h) .refl
          replace off : ∀ s ∈ hs₂ ++ zs, Away s ks := fun s mem =>
            (List.mem_append.mp mem).elim
              (fun h x one => far₂ s h x (List.mem_append_right _ one))
              fun h => off s (List.mem_append_right _ h)
          replace far : ∀ s ∈ hs₂, Away s zs := fun s h x one =>
            far₂ s h x (List.mem_append_left _ one)
          have code₂ : CheckConnectCode G heap₂ :=
            ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
              views⟩
          have kept₂ : CheckConnectKept u p d txs.length flags heap₂ := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp only [readMemory]
          have free₂ : readLE heap₂ i 4 = 0#64 := by simp only [readMemory]
          have free₂' : readLE heap₂ c 4 = 0#64 := by simp only [readMemory]
          have state₂ : CheckConnectState G S V ⟨u 4, ws, cost, start⟩ (u 4) (u 7) i c depth new
              (k - sigCost G txs[j] - inputsCost G txs[j]) p bs txs hs₀ hs₂ zs ks (u 6) n t coins
              ((spentBy txs[j]).length + (((txs.drop (j + 1)).flatMap spentBy).length + e)) m
              heap₂ :=
            ⟨code₂, now, pool₂.join zpool₂, other₂, off, far, table₂, spent, fresh, same⟩
          by_cases pays : t.Pays height txs[j]
          swap
          · have rejected : q₂ 3 = ruleErrorTable := verdict.2 pays
            xgo_run
            xgo_return
            refine bad _ _ (by simp only [↓readPut]) same free₂ free₂'
              fun ⟨_, _, _, _, _, pays', _⟩ => pays pays'
          have accepted : q₂ 3 = 0#64 := verdict.1 pays
          have paid' : q₂ 0 = BitVec.ofNat 64 (t.feeOf height txs[j]) := fee_ pays
          have least := pays.fee_low
          have money : maxMoney = 2100000000000000 := by decide
          rw [money] at least
          xgo_run
          by_cases small' : fees + t.feeOf height txs[j] < 2 ^ 63
          swap
          · rw [ite_eq_left (fees_wrap fees_lt least (by omega))]
            exact checkError_fees lib gl (by omega) (by omega) ready' big _ _ heap₂ _ _ _ _ _ _
              state₂ (by xgo_midway) free₂ free₂' fun q last error same' f f' =>
                bad q last error same' f f' fun ⟨_, _, _, _, _, _, fits, _⟩ => small' fits
          rw [ite_eq_right (by
            rw [← BitVec.ofNat_add, toInt_small (by omega), toInt_small (by omega)]; omega)]
          clear state₂
          xgo_run
          refine leads_callConnect (i := j) (tx := txs[j]) (height := height) (n := n) (t := t)
            (c := coins) (p := p) (h := u 6) (v := u 7) (zs := zs) (hs := hs₂) (ks := ks)
            (e := ((txs.drop (j + 1)).flatMap spentBy).length + e) lib gl now
            (pool₂.join zpool₂) other₂ off far
            ⟨sigs, scripts, merkle, sizes, coinscode⟩ table₂ spent here there bound.1 bound.2.1
            bound.2.2.1 bound.2.2.2 low ?d1 ?d2 ?d3 ?d4 ?d5 ?d6 ?d7 ?d8 ?d9 ?d10 ?d11 ?d12 ?d13
            (by omega) ?d15 ?d16 ?d17 ?d18 ?d19 ?d20 ?d21 view ?d22 ?d23 ?after
          case d20 => omega
          case d22 => simp only [readMemory]
          case d12 =>
            simp only [↓readPut]
            exact height_low low
          case after =>
            xgo_next q₃ heap₃ ⟨other₃, bytes₃, hs₃, t', c', table₃, spent₃, pool₃, off₃, fresh₃,
              far₃, result⟩
            obtain ⟨x, step⟩ := Option.isSome_iff_exists.mp (CoinTable.connect_some pays)
            rw [step] at result
            obtain ⟨zero₃, -, rfl, rfl⟩ := result
            replace fresh := fun s mem => Fresh.trace (fresh₃ s mem) fresh
            replace same : ∀ s ∈ ks, Same s m heap₃ := fun s mem =>
              same_trans (same s mem) (bytes₃ s mem)
            have code₃ : CheckConnectCode G heap₃ :=
              ⟨⟨⟨⟨sigs, scripts, merkle, sizes, coinscode⟩, connect⟩, header⟩, flagsCode, indexes,
                views⟩
            have kept₃ : CheckConnectKept u p d txs.length flags heap₃ := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                simp only [readMemory]
            have free₃ : readLE heap₃ i 4 = 0#64 := by simp only [readMemory]
            have free₃' : readLE heap₃ c 4 = 0#64 := by simp only [readMemory]
            xgo_run 704
            refine ih (j + 1) (sum + cost₁) (fees + t.feeOf height txs[j])
              (k - sigCost G txs[j] - inputsCost G txs[j] - connectTxCost G V txs[j] n)
              (n + txs[j].body.outputs.val.length) _ _ heap₃ hs₃ new x.1 (coins ++ x.2) (by omega)
              (by omega) small' (by omega) (fun tx' one => (short tx' one).after bound step)
              ⟨code₃, now, pool₃, other₃, off₃, far₃, table₃, spent₃, fresh, same⟩ (by xgo_midway)
              kept₃ free₃ free₃' ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              (fun q last error same' f f' no => bad q last error same' f f' fun
                ⟨t'', fees'', _, cost₂, _, _, _, y, at_y, joins⟩ => no ?_)
              fun q g heap hs new k' n' t' coins' sum' fees' joins => done q g heap hs new k' n'
                t' coins' sum' fees' ⟨cost₁, step₁, by omega, pays, small', x, step, joins⟩
            case refine_8 =>
              cases step₁.symm.trans cost₂
              cases step.symm.trans at_y
              exact ⟨t'', fees'', joins⟩
            case refine_3 =>
              simp only [↓readPut]
              exact (BitVec.ofNat_add j 1).symm
            case refine_6 =>
              simp only [↓readPut]
              exact (BitVec.ofNat_add _ _).symm
            case refine_7 =>
              simp only [↓readPut]
              exact total
            all_goals simp only [↓readPut]
            all_goals split <;> rfl
          all_goals xgo_side
        all_goals xgo_side
    all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
