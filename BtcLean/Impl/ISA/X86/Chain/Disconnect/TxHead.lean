import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinMove
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.IsCoinBase
import BtcLean.Impl.ISA.X86.Chain.Disconnect.Ground
import BtcLean.Impl.ISA.X86.Chain.Disconnect.NullTest
import BtcLean.Impl.ISA.X86.Chain.Disconnect.OutState

/-!
# The start of a round of the loop over the transactions

`DisconnectBlock` reads the transaction, copies its hash into its frame and finds out whether
it is the coinbase. If the transaction has outputs, the loop over them follows.

Checked claims:

* `leads_txHead`: the round reaches the loop over the outputs, or passes it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given InputAt NullPoint Spells TxAt coinbase_iff copy_more
  fixed_copy null_iff)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs vb t w16 w24 : Word} {r u : Nat → Word}
  {f : Flags} {tx : Tx} {m : Memory} {post : State → Prop}

/-- The outputs begin where they end only if there is none. -/
private theorem no_outputs (a : Word) {n : Nat} (small : 40 * n < 2 ^ 63) :
    a = a + BitVec.ofNat 64 (40 * n) ↔ n = 0 := by
  constructor
  · intro eq
    have number := congrArg BitVec.toNat (add_eq_left.mp eq.symm)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 40 * n < 2 ^ 64)] at number
    have zero : (0 : Word).toNat = 0 := rfl
    omega
  · rintro rfl
    exact (BitVec.add_zero a).symm

set_option maxRecDepth 65536 in
/-- With the hash in the frame and the coinbase flag in R15, the round looks at the outputs. -/
private theorem leads_txOutputs {cb : Bool} {v : Nat → Word} {mid : Memory}
    (code : Linked p CoreDisconnectAMD64.image mid)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r)) (object : TxAt (user p) t tx mid)
    (u4 : v 4 = r 4 - 456#64) (u5 : v 5 = r 4 - 8#64) (u12 : v 12 = t)
    (u13 : (v 13).setWidth 8 = 1#8) (u14 : v 14 = 14757395258967641293#64)
    (u15 : v 15 = if cb then 1#64 else 0#64) (df : Forward v)
    (outer : readLE mid (r 4 - 416#64) 8 = w16) (offset : readLE mid (r 4 - 448#64) 8 = w24)
    (hash : Spells (r 4 - 232#64) tx.txid.bytes mid)
    (spends : 0 < tx.body.outputs.val.length → ∀ q g heap,
      Changes [(r 4 - 400#64, 8)] mid heap → OutState r t cb 0 w16 w24 tx.txid.bytes q heap →
      q 2 = readLE mid (t + 24#64) 8 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, q, g, heap, fs⟩ post)
    (none : tx.body.outputs.val.length = 0 → ∀ q g,
      q 4 = v 4 → q 5 = v 5 → q 12 = v 12 → q 13 = v 13 → q 14 = v 14 → Forward q →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 664#64, q, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 349#64, v, f, mid, fs⟩ post := by
  have code' := code .disconnectBlock
  unfold disconnectStack at stack
  have header : Shown (reads p) 8 (t + 24#64, 24) := by
    have whole : Shown (reads p) 8 (t, 128) := object.object.shown
    region
  obtain ⟨data, first, last, room, -⟩ := object.outputs.rows
  have at_ : t + 24#64 + 8#64 = t + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [at_] at last
  x_run code'
  have equal : data = data + BitVec.ofNat 64 (40 * tx.body.outputs.val.length) ↔
      tx.body.outputs.val.length = 0 := no_outputs data (by omega)
  refine leads_branch (fun stop => ?_) fun go => ?_
  · refine none (equal.mp stop) _ _ rfl rfl rfl rfl rfl df
  · x_run code' 448
    have changes : Changes [(r 4 - 400#64, 8)] mid
        (Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709551216#64) 0#64) := by region
    have kept (a : Word) (k : Nat) (gap : Apart (r 4 - 400#64, 8) (a, k)) :
        Copy mid (Btcd.RiscV.storeLE 8 mid (r 4 + 18446744073709551216#64) 0#64) a a k :=
      copy_of_changes changes gap
    refine spends (Nat.pos_of_ne_zero (mt equal.mpr go)) _ _ _ changes ?_ first.symm
    refine ⟨u4, u5, u12, u13, u14, u15, df, by x_fact,
      (read_copied (kept _ 8 (by region))).trans outer,
      (read_copied (kept _ 8 (by region))).trans offset, fun i lt => ?_⟩
    have short : tx.txid.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
    rw [kept (r 4 - 232#64) 32 (by region) i (by omega)]
    exact hash i lt

/-- The addresses of the words of the hash, in the frame and in the transaction. -/
private theorem hash_words (r : Nat → Word) (t : Word) :
    r 4 - 232#64 + 8#64 = r 4 - 224#64 ∧ t + 57#64 + 8#64 = t + 65#64 ∧
      r 4 - 232#64 + 16#64 = r 4 - 216#64 ∧ t + 57#64 + 16#64 = t + 73#64 ∧
      r 4 - 232#64 + 24#64 = r 4 - 208#64 ∧ t + 57#64 + 24#64 = t + 81#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

open Classical in
set_option maxRecDepth 65536 in
/-- The round of the transaction at `t` starts. Its offset in the block is `w16`. -/
theorem leads_txHead (code : Linked p CoreDisconnectAMD64.image m)
    (stack : Owned (reads p) (writes p) 16 (disconnectStack r)) (object : TxAt (user p) t tx m)
    (entry : Shown (reads p) 8 (vb + w16, 8)) (entryAt : readLE m (vb + w16) 8 = t)
    (u1 : u 1 = vb) (u4 : u 4 = r 4 - 456#64) (u5 : u 5 = r 4 - 8#64)
    (u13 : (u 13).setWidth 8 = 1#8) (u14 : u 14 = 14757395258967641293#64) (df : Forward u)
    (outer : readLE m (r 4 - 416#64) 8 = w16) (offset : readLE m (r 4 - 448#64) 8 = w24)
    (spends : 0 < tx.body.outputs.val.length → ∀ v g mid,
      Changes [(r 4 - 232#64, 32), (r 4 - 400#64, 8)] m mid →
      OutState r t (decide tx.Coinbase) 0 w16 w24 tx.txid.bytes v mid →
      v 2 = readLE m (t + 24#64) 8 →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 448#64, v, g, mid, fs⟩ post)
    (none : tx.body.outputs.val.length = 0 → ∀ v g mid,
      Changes [(r 4 - 232#64, 32)] m mid → v 4 = r 4 - 456#64 → v 5 = r 4 - 8#64 → v 12 = t →
      (v 13).setWidth 8 = 1#8 → v 14 = 14757395258967641293#64 → Forward v →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 664#64, v, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectBlockBase + 285#64, u, f, m, fs⟩ post := by
  have code' := code .disconnectBlock
  unfold disconnectStack at stack
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  change Shown (reads p) 8 (t, 24) at shown
  change Fixed (writes p) (t, 24) at fixed
  have whole : Shown (reads p) 8 (t, 128) := object.object.shown
  have txid := object.txid
  have original : (fun _ : Unit => Spells (t + 57#64) tx.txid.bytes m) () := txid
  x_run code'
  set heap := Btcd.RiscV.storeLE 8
    (Btcd.RiscV.storeLE 8
      (Btcd.RiscV.storeLE 8 (Btcd.RiscV.storeLE 8 m (r 4 + 18446744073709551384#64)
        (readLE m (t + 57#64) 8)) (r 4 + 18446744073709551392#64) (readLE m (t + 65#64) 8))
      (r 4 + 18446744073709551400#64) (readLE m (t + 73#64) 8))
    (r 4 + 18446744073709551408#64) (readLE m (t + 81#64) 8) with heapIs
  have changes : Changes [(r 4 - 232#64, 32)] m heap := by
    rw [heapIs]
    region
  have same : Frozen (user p) m heap := fun x fixed => changes x (outside_iff.mpr
    fun q mem hit => by
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨i, lt, eq⟩ :=
        ((by region : Part (r 4 - 232#64, 32) (r 4 - 66072#64, 66072)) x hit).offset
      exact fixed (eq ▸ stack.write.2 i lt))
  have one : readLE heap (r 4 - 232#64) 8 = readLE m (t + 57#64) 8 := by
    rw [heapIs]
    x_fact
  have two : readLE heap (r 4 - 232#64 + 8#64) 8 = readLE m (t + 57#64 + 8#64) 8 := by
    rw [heapIs, (hash_words r t).1, (hash_words r t).2.1]
    x_fact
  have three : readLE heap (r 4 - 232#64 + 16#64) 8 = readLE m (t + 57#64 + 16#64) 8 := by
    rw [heapIs, (hash_words r t).2.2.1, (hash_words r t).2.2.2.1]
    x_fact
  have four : readLE heap (r 4 - 232#64 + 24#64) 8 = readLE m (t + 57#64 + 24#64) 8 := by
    rw [heapIs, (hash_words r t).2.2.2.2.1, (hash_words r t).2.2.2.2.2]
    x_fact
  have copied : Copy m heap (r 4 - 232#64) (t + 57#64) 32 := by
    have step0 : Copy m heap (r 4 - 232#64) (t + 57#64) 0 := fun i lt =>
      absurd lt (Nat.not_lt_zero i)
    have step1 := copy_more step0 (k := 8) (by simpa using one)
    have step2 := copy_more step1 (k := 8) two
    have step3 := copy_more step2 (k := 8) three
    exact copy_more step3 (k := 8) four
  have hash : Spells (r 4 - 232#64) tx.txid.bytes heap := fun i lt => by
    have short : tx.txid.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
    rw [copied i (by omega)]
    exact original i lt
  have now : TxAt (user p) t tx heap := object
  have outerNow : readLE heap (r 4 - 416#64) 8 = w16 :=
    (read_copied (copy_of_changes changes (by region))).trans outer
  have offsetNow : readLE heap (r 4 - 448#64) 8 = w24 :=
    (read_copied (copy_of_changes changes (by region))).trans offset
  have vout : readLE heap (t + 24#64) 8 = readLE m (t + 24#64) 8 := by
    have part : Given (user p) 8 (t + 24#64, 8) := by
      have whole' := object.object
      exact ⟨by have := whole'.shown; region, by have := whole'.fixed; region⟩
    exact read_copied (fixed_copy (p := user p) same part.fixed)
  have finish : ∀ v g, v 4 = r 4 - 456#64 → v 5 = r 4 - 8#64 → v 12 = t →
      (v 13).setWidth 8 = 1#8 → v 14 = 14757395258967641293#64 →
      v 15 = (if decide tx.Coinbase then 1#64 else 0#64) → Forward v →
      Leads p lib ⟨coreAMD64DisconnectBlockBase + 349#64, v, g, heap, fs⟩ post := by
    intro v g v4 v5 v12 v13 v14 v15 vdf
    refine leads_txOutputs (cb := decide tx.Coinbase) code
      (by unfold disconnectStack; exact stack) now v4 v5 v12 v13 v14 v15 vdf outerNow offsetNow
      hash (fun more q g' next changes' state q2 => ?_) fun empty q g' q4 q5 q12 q13 q14 qdf => ?_
    · refine spends more q g' next ?_ state (q2.trans vout)
      exact (changes.parts fun x mem => ⟨x, List.mem_append_left _ mem, .refl⟩).trans
        (changes'.parts fun x mem => ⟨x, List.mem_append_right _ mem, .refl⟩)
    · exact none empty q g' heap changes (q4.trans v4) (q5.trans v5) (q12.trans v12)
        (by rw [q13]; exact v13) (q14.trans v14) qdf
  obtain ⟨data, at_, -, -, records⟩ := now.inputs.rows
  obtain rfl : data = start := at_.symm.trans
    ((read_copied (fixed_copy (p := user p) same
      (show Fixed (user p).writable (t, 8) by
        have : Fixed (user p).writable (t, 24) := fixed
        region))).trans first)
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : tx.body.inputs.val.length = 1 := one_record room yes
    have lt : 0 < tx.body.inputs.val.length := by omega
    have record := records.at lt
    have recordShown : Shown (reads p) 8 (data, 104) := by
      have plain : Shown (reads p) 8 (data + BitVec.ofNat 64 (104 * 0), 104) :=
        record.record.shown
      rwa [show data + BitVec.ofNat 64 (104 * 0) = data from BitVec.add_zero _] at plain
    have answer : tx.Coinbase ↔ NullPoint heap data := by
      obtain ⟨x, single⟩ := List.length_eq_one_iff.mp one
      have here : InputAt (user p) data x heap := by
        have rows' := records
        rw [single] at rows'
        exact rows'.1
      rw [coinbase_iff, null_iff here, single]
      simp
    refine leads_nullTest code recordShown df rfl rfl fun v g kept vdf v15 => ?_
    refine finish v g ((kept 4 (by decide)).trans u4) ((kept 5 (by decide)).trans u5)
      (kept 12 (by decide)) (by rw [kept 13 (by decide)]; exact u13)
      ((kept 14 (by decide)).trans u14) (v15.trans ?_) vdf
    by_cases coinbase : tx.Coinbase
    · rw [ite_eq_left (answer.mp coinbase), ite_eq_left (decide_eq_true coinbase)]
    · rw [ite_eq_right (mt answer.mpr coinbase),
        ite_eq_right (by simpa using coinbase)]
  · have not : ¬tx.Coinbase := fun coinbase => by
      obtain ⟨x, single, -⟩ := (coinbase_iff tx).mp coinbase
      refine no ?_
      rw [single, BitVec.add_comm, BitVec.add_sub_cancel]
      rfl
    refine finish _ _ u4 u5 rfl u13 u14 ?_ df
    rw [ite_eq_right (by simpa using not)]
    rfl

end BtcLean.Impl.ISA.X86.Chain
