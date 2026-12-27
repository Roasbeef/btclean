import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Coinbase
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.RV64.Chain.LegacySigOps

/-!
  # The signature operations in CheckBlock of Core on RV64

  The sum has 32 bits. The size limit keeps it far below this bound.

  Checked claims:
  * `legacy_bound`: a transaction counts at most 20 operations for each byte.
  * `counts`: the function goes on if the number of operations is within the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a : Word} {params : PowParams} {b : BtcLean.Block} {c n : Nat}
  {tx : Tx} {post : State → Prop}

/-- A transaction counts at most 20 operations for each byte. -/
theorem legacy_bound (tx : Tx) : tx.legacySigOpCount ≤ 20 * tx.strippedSize := by
  have one (xs : List TxIn) : inputCount xs ≤ 20 * inputsSize xs := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have := sigOpCount_le_length false x.scriptSig.code.val
      have size : inputsSize (x :: xs) = 40 + packedSize x.scriptSig.code.val.length +
        inputsSize xs := rfl
      have count : inputCount (x :: xs) = sigOpCount false x.scriptSig.code.val +
        inputCount xs := rfl
      unfold packedSize at size
      omega
  have two (xs : List TxOut) : outputCount xs ≤ 20 * outputsSize xs := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have := sigOpCount_le_length false x.scriptPubKey.code.val
      have size : outputsSize (x :: xs) = 8 + packedSize x.scriptPubKey.code.val.length +
        outputsSize xs := rfl
      have count : outputCount (x :: xs) = sigOpCount false x.scriptPubKey.code.val +
        outputCount xs := rfl
      unfold packedSize at size
      omega
  have first := one tx.body.inputs.val
  have second := two tx.body.outputs.val
  rw [stripped_parts, show tx.legacySigOpCount = inputCount tx.body.inputs.val +
    outputCount tx.body.outputs.val from rfl]
  omega

/-- A block counts at most 20 operations for each byte. -/
theorem legacy_sum (few : b.txs.val.length < 2 ^ 64) :
    (b.txs.val.map Tx.legacySigOpCount).sum ≤ 20 * b.strippedSize := by
  have all (xs : List Tx) : (xs.map Tx.legacySigOpCount).sum ≤
      20 * (xs.map (wantedSize false)).sum := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have := legacy_bound x
      have : x.strippedSize = wantedSize false x := rfl
      simp only [List.map_cons, List.sum_cons]
      omega
  have := all b.txs.val
  rw [size_parts few]
  omega

/-- The state in the loop over the counts. The next pointer is `a` and the sum so far
is `n`. -/
structure Adding (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (a last : Word) (n : Nat) (u : Nat → Word) (heap : Memory) :
    Prop extends Stage p lib H cell c r m u heap, Wish r u where
  /-- The next pointer. -/
  u21 : u 21 = a
  /-- The place of the message. -/
  u22 : u 22 = r 2 - 192#64
  /-- The sum. -/
  u23 : u 23 = sx (word n)
  /-- The end of the pointers. -/
  u24 : u 24 = last

set_option maxRecDepth 65536 in
/-- The count of one transaction. -/
theorem added {last : Word} (site : Site p H params b r m)
    (now : Adding p lib H cell c r m a last n u heap) (ref : TxRefAt p a tx heap) :
    Leads p lib ⟨coreRV64CheckBlockBase + 910#64, u, heap⟩ (Reached (if last = a + 16#64 then
      coreRV64CheckBlockBase + 928#64 else coreRV64CheckBlockBase + 910#64) fun u' heap' =>
        Frozen p heap heap' ∧
          Adding p lib H cell c r m (a + 16#64) last (n + tx.legacySigOpCount) u' heap') := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  clear site
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩, u21, u22, u23,
    u24⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have old : Later p heap heap := .refl
  rv_run code'
  rv_call (leads_legacySigOpCount (tx := tx) host code) with q out changes q10
  have step := store [(r 2 - 672#64, 304)] out (by region) (by simpa using by region)
  rv_run code' 910 928
  have sum : ((sx (word tx.legacySigOpCount) + sx (word n)).setWidth 32).signExtend 64 =
      sx (word (n + tx.legacySigOpCount)) := by
    rw [BitVec.add_comm]
    exact sx_sum n tx.legacySigOpCount
  rw [sum]
  refine .done ⟨by dsimp only; split <;> rfl, by assumption, ⟨?_, ?_, by assumption, step.1,
    step.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  all_goals rv_fact

/-- The loop over the counts. -/
theorem addedAll {xs : List Tx} {last : Word} (site : Site p H params b r m)
    (now : Adding p lib H cell c r m a last n u heap)
    (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap)
    (space : a.toNat + 16 * (tx :: xs).length < 2 ^ 63)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length)) :
    Leads p lib ⟨coreRV64CheckBlockBase + 910#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 928#64) fun u' heap' =>
        Adding p lib H cell c r m last last (n + ((tx :: xs).map Tx.legacySigOpCount).sum) u'
          heap') := by
  induction xs generalizing tx a n u heap with
  | nil =>
    refine (added site now rows.1).mono ?_
    rintro ⟨_, q, out⟩ ⟨pc, _, now⟩
    have next : last = a + 16#64 := behind
    rw [ite_eq_left next] at pc
    rw [← next] at now
    exact ⟨pc, by simpa using now⟩
  | cons y xs ih =>
    refine (added site now rows.1).bind ?_
    rintro ⟨_, q, out⟩ ⟨pc, old, now⟩
    dsimp only at pc old now
    rw [ite_eq_right fun eq => more_rows (by decide) space (behind.symm.trans eq)] at pc
    subst pc
    rw [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine ih now (rows.2.frozen old) (next_room space) (behind.trans ?_)
    rw [BitVec.add_assoc]
    exact next_rows

/-- The product with 32 bits. -/
theorem four_times {k : Nat} (small : k * 4 < 2 ^ 31) :
    (((word k).setWidth 32 <<< 2).signExtend 64).toNat = k * 4 := by
  have low : (word k).setWidth 32 <<< 2 = (BitVec.ofNat 64 (k * 4)).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [low, sign_low small, toNat_small (by omega)]

set_option maxRecDepth 65536 in
/-- The test of the signature operations. -/
theorem counts (site : Site p H params b r m) (stage : Stage p lib H cell c r m u heap)
    (wish : Wish r u) (u22 : u 22 = r 2 - 192#64) (fits : b.LengthWithinLimits)
    (large : ∀ u heap, Stage p lib H cell c r m u heap → u 22 = r 2 - 192#64 →
      ¬LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val →
      Leads p lib ⟨Fault.counts.base, u, heap⟩ post)
    (next : ∀ u heap, Stage p lib H cell c r m u heap → Wish r u →
      LegacySigOpCountWithinLimit Tx.legacySigOpCount b.txs.val →
      Leads p lib ⟨coreRV64CheckBlockBase + 942#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 896#64, u, heap⟩ post := by
  have stack := site.stack
  obtain ⟨some, fits, size⟩ := fits
  simp only [witnessScaleFactor, maxBlockWeight] at fits size
  have bound := legacy_sum (b := b) (by omega)
  obtain ⟨⟨shown, fixed⟩, start, first, last, space, rows⟩ := site.txs
  simp only [BitVec.add_assoc, addLiterals] at last
  unfold LegacySigOpCountWithinLimit at large next
  generalize b.txs.val = xs at *
  obtain ⟨tx, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  have code' := saved.code .checkBlock
  have both := fixed_copy later fixed
  have first' : readLE heap (r 10 + 80#64) 8 = start := by rv_fact
  have last' : readLE heap (r 10 + 88#64) 8 =
      start + BitVec.ofNat 64 (16 * (tx :: xs).length) := by rv_fact
  rv_run code' 910 942
  refine leads_branch (fun yes => absurd yes (some_rows (by decide) space)) fun _ => ?_
  rv_run code' 910
  refine (addedAll (cell := cell) (c := c) (a := start) (n := 0) (last := _) site
    ⟨⟨saved, ?_, later, step, fresh⟩, ?_, ?_, ?_, ?_, ?_⟩ (rows.frozen later) space rfl).bind ?_
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
    rfl
  · rv_fact
  clear * - stack large next bound size
  rintro ⟨_, w, out⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  rw [Nat.zero_add] at now
  generalize ((tx :: xs).map Tx.legacySigOpCount).sum = k at *
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩, u21, u22, u23,
    u24⟩ := now
  have code' := saved.code .checkBlock
  rv_run code' 942 960
  rw [four_times (by omega)]
  refine leads_branch (fun more => ?_) fun fits => ?_
  · refine large _ out ⟨saved, ?_, later, step, fresh⟩ (by rv_fact) (Nat.not_le_of_lt more)
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  · refine next _ out ⟨saved, ?_, later, step, fresh⟩ ?_ (Nat.le_of_not_lt fits)
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
