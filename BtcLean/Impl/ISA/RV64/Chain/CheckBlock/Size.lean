import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Reject
import BtcLean.Impl.ISA.RV64.Chain.TransactionLength

/-!
  # The size of a block in CheckBlock of Core on RV64

  Checked claims:
  * `measured`: the function goes on if the block has a transaction and its size without
    witnesses is within the limit. Else it rejects the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {params : PowParams} {b : BtcLean.Block} {c : Nat}
  {post : State → Prop}

/-- The size of the block in the words of the program. -/
theorem size_parts (small : b.txs.val.length < 2 ^ 64) : b.strippedSize =
    80 + prefixSize b.txs.val.length + (b.txs.val.map (wantedSize false)).sum := by
  rw [Block.strippedSize_eq, prefixSize_eq small]
  rfl

set_option maxRecDepth 65536 in
/-- The number of transactions. -/
theorem counted (site : Site p H params b r m) (stage : Stage p lib H cell c r m u heap)
    (wish : Wish r u) (u24 : u 24 = 0#64)
    (size : ∀ u heap, Stage p lib H cell c r m u heap → Wish r u → u 24 = 0#64 →
      ¬b.LengthWithinLimits →
      Leads p lib ⟨Fault.size.base, u, heap⟩ post)
    (next : ∀ u, Stage p lib H cell c r m u heap → Wish r u → u 24 = 0#64 → b.txs.val ≠ [] →
      b.txs.val.length * witnessScaleFactor ≤ maxBlockWeight →
      u 22 = readLE m (r 10 + 80#64) 8 → u 21 = readLE m (r 10 + 88#64) 8 →
      u 26 = BitVec.ofNat 64 b.txs.val.length → u 27 = BitVec.ofNat 64 (16 * b.txs.val.length) →
      Leads p lib ⟨coreRV64CheckBlockBase + 326#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 82#64, u, heap⟩ post := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  simp only [BitVec.add_assoc, addLiterals] at last
  unfold Block.LengthWithinLimits at size
  generalize b.txs.val = xs at *
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  have code' := saved.code .checkBlock
  have first' : readLE heap (r 10 + 80#64) 8 = start := by
    have := fixed_copy later fixed
    rv_fact
  have last' : readLE heap (r 10 + 88#64) 8 = start + BitVec.ofNat 64 (16 * xs.length) := by
    have := fixed_copy later fixed
    rv_fact
  rv_run code' 118 326
  refine leads_branch (fun none => ?_) fun some => ?_
  · have none := rows_none (by decide) room none
    refine size _ heap ⟨saved, ?_, later, step, fresh⟩ ?_ (by rv_fact) fun ok => ok.1
      (List.eq_nil_of_length_eq_zero none)
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
  rv_run code' 118 326
  have count : (BitVec.ofNat 64 (16 * xs.length)).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
    have := record_count (b := start) (n := xs.length) (by omega)
    rwa [add_sub_cancel_word] at this
  have weight : (BitVec.ofNat 64 xs.length <<< 2).toNat = xs.length * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  simp only [add_sub_cancel_word, count, weight]
  refine leads_branch (fun fits => ?_) fun large => ?_
  · refine next _ ⟨saved, ?_, later, step, fresh⟩ ?_ (by rv_fact)
      (fun none => some (by simp [none])) fits ?_ ?_ ?_ ?_
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    all_goals rv_fact
  · refine size _ heap ⟨saved, ?_, later, step, fresh⟩ ?_ (by rv_fact) fun ok => large ok.2.1
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact

/-- The state in the loop over the sizes. The counting stream is on the stack. -/
structure Summing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (c n : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p lib H cell c r m u heap, Wish r u, Ends r m n u heap where
  /-- The result false. -/
  u24 : u 24 = 0#64
  /-- The stream. -/
  u25 : u 25 = r 2 - 336#64
  /-- The stream leads to its counter. -/
  stream : readLE heap (r 2 - 328#64) 8 = r 2 - 344#64

set_option maxRecDepth 65536 in
/-- The size of one transaction. -/
theorem sizeStep {n : Nat} {a w last : Word} {tx : Tx} (site : Site p H params b r m)
    (now : Summing p lib H cell c n r m u heap) (ref : TxRefAt p a tx heap) (u23 : u 23 = a)
    (end_ : u 21 = last) (total : readLE heap (r 2 - 344#64) 8 = w) :
    Leads p lib ⟨coreRV64CheckBlockBase + 366#64, u, heap⟩ (Reached (if last = a + 16#64 then
      coreRV64CheckBlockBase + 384#64 else coreRV64CheckBlockBase + 366#64) fun u' heap' =>
        Summing p lib H cell c n r m u' heap' ∧ u' 23 = a + 16#64 ∧ Frozen p heap heap' ∧
        readLE heap' (r 2 - 344#64) 8 = w + BitVec.ofNat 64 (wantedSize false tx)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have inverses := site.inverses
  clear site
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩,
    ⟨u22, u21, u26, u27, begin_⟩, u24, u25, stream⟩ := now
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, object⟩ := ref
  have code' := code .checkBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have inverses := inverses.frozen later
  have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 368#64)
      (q11 : q 11 = r 2 - 336#64) : Chain.Site p (r 2 - 344#64) q heap := by
    refine ⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [q2, q11]
    case refine_3 => rv_fact
    all_goals region
  have old : Later p heap heap := .refl
  rv_run code'
  rv_call (leads_transactionLength (counter := r 2 - 344#64) (allow := false) (tx := tx) host code
    inverses (place _ ?_ ?_ ?_)) with q out changes added
  rw [total] at added
  have step := store [(r 2 - 528#64, 192)] out (by region) (by simpa using by region)
  rv_run code' 366 384
  refine .done ⟨by dsimp only; split <;> rfl, ⟨⟨?_, ?_, by assumption, step.1, step.2⟩, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, by assumption, added⟩
  · constructor <;> rv_fact
  · constructor
    case kept => dsimp only; rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  · constructor
    case u21 =>
      rv_fact
      exact end_.symm.trans u21
    all_goals rv_fact
  all_goals rv_fact

/-- The sizes of the transactions. -/
theorem sizeLoop {n : Nat} {xs : List Tx} {a w last : Word} {tx : Tx}
    (site : Site p H params b r m)
    (now : Summing p lib H cell c n r m u heap) (rows : Rows p (TxRefAt p) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (u23 : u 23 = a) (end_ : u 21 = last)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (total : readLE heap (r 2 - 344#64) 8 = w) :
    Leads p lib ⟨coreRV64CheckBlockBase + 366#64, u, heap⟩
      (Reached (coreRV64CheckBlockBase + 384#64) fun u' heap' =>
        Summing p lib H cell c n r m u' heap' ∧ readLE heap' (r 2 - 344#64) 8 =
          w + BitVec.ofNat 64 ((tx :: xs).map (wantedSize false)).sum) := by
  induction xs generalizing tx a w u heap with
  | nil =>
    refine (sizeStep site now rows.1 u23 end_ total).mono ?_
    rintro ⟨_, q, out⟩ ⟨pc, now, _, _, total⟩
    rw [ite_eq_left (show last = a + 16#64 from behind)] at pc
    exact ⟨pc, now, by simpa using total⟩
  | cons y xs ih =>
    refine (sizeStep site now rows.1 u23 end_ total).bind ?_
    rintro ⟨_, q, out⟩ ⟨pc, now', q23, old, total⟩
    dsimp only at pc now' q23 old total
    rw [ite_eq_right fun eq => more_rows (by decide) room (behind.symm.trans eq)] at pc
    subst pc
    rw [List.map_cons, List.sum_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine ih now' (rows.2.frozen old) (next_room room) q23 ?_ ?_ total
    · rw [now'.u21, ← now.u21, end_]
    · rw [behind, BitVec.add_assoc]
      exact next_rows

set_option maxRecDepth 65536 in
/-- The test of the size. -/
theorem measured (site : Site p H params b r m) (stage : Stage p lib H cell c r m u heap)
    (wish : Wish r u) (u24 : u 24 = 0#64)
    (size : ∀ u heap, Stage p lib H cell c r m u heap → Wish r u → u 24 = 0#64 →
      ¬b.LengthWithinLimits →
      Leads p lib ⟨Fault.size.base, u, heap⟩ post)
    (next : ∀ u heap, Stage p lib H cell c r m u heap → Wish r u →
      Ends r m b.txs.val.length u heap → b.LengthWithinLimits →
      Leads p lib ⟨coreRV64CheckBlockBase + 400#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 82#64, u, heap⟩ post := by
  refine counted site stage wish u24 size fun u stage wish u24 some fits u22 u21 u26 u27 => ?_
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid)
    site.stackTaken site.stateGap
  have stack := site.stack
  have few : b.txs.val.length < 2 ^ 61 := by
    simp only [witnessScaleFactor, maxBlockWeight] at fits
    omega
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  simp only [BitVec.add_assoc, addLiterals] at last
  have parts := size_parts (b := b) (by omega)
  have small := site.small
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  have code' := saved.code .checkBlock
  have saved' := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .checkBlock
  rv_run code'
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 368#64, 8), (r 2 - 344#64, 24)] heap fin ∧ Later p m fin ∧
    readLE fin (r 2 - 328#64) 8 = r 2 - 344#64 ∧ readLE fin (r 2 - 344#64) 8 = 80#64 ∧
    readLE fin (r 2 - 368#64) 8 = start)
    ⟨?_, by region, by assumption, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  clear saved s1 s8 s9 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 sg host code code'
  rintro fin ⟨⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩,
    stores, later, stream, total, begin_⟩
  have code' := code .checkBlock
  have stream' : readLE fin (r 2 + 18446744073709551280#64 + 8#64) 8 = r 2 - 344#64 := by rv_fact
  rv_call (leads_prefixSize (counter := r 2 - 344#64)) with q out changes added
  rw [toNat_small (by omega), total] at added
  have step := store [(r 2 - 400#64, 32), (r 2 - 368#64, 8), (r 2 - 344#64, 24)] out
    (by region) (by simpa using ⟨by region, by region, by region⟩)
  clear stores
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil some
  rw [cons] at rows room last
  refine (sizeLoop (cell := cell) (n := b.txs.val.length) (a := start) (tx := x) (xs := xs)
    (last := start + BitVec.ofNat 64 (16 * (x :: xs).length)) site
    ⟨⟨?_, ?_, by assumption, step.1, step.2⟩, ?_, ?_, ?_, ?_, ?_⟩ (rows.frozen (by assumption))
    room (by rv_fact) (by rv_fact) rfl added).bind ?_
  · constructor <;> rv_fact
  · constructor
    case kept => rv_keeps
    all_goals rv_fact
  · constructor <;> rv_fact
  · constructor <;> rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  clear * - site size next parts small cons some fits few keep
  rintro ⟨_, w, out⟩ ⟨pc, now, total⟩
  dsimp only at pc now total
  subst pc
  rw [← cons, BitVec.add_assoc, ← BitVec.ofNat_add, show 80#64 = BitVec.ofNat 64 80 from rfl,
    ← BitVec.ofNat_add, ← Nat.add_assoc, ← parts] at total
  have stack := site.stack
  obtain ⟨⟨saved, ⟨u2, u9, u20, kept⟩, later, step, fresh⟩, ⟨u8, u18, u19⟩,
    ⟨u22, u21, u26, u27, begin_⟩, u24, u25, stream⟩ := now
  have code' := saved.code .checkBlock
  have weight : (BitVec.ofNat 64 b.strippedSize <<< 2).toNat = b.strippedSize * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rv_run code' 118 400
  rw [weight]
  refine leads_branch (fun large => ?_) fun fits' => ?_
  · refine size _ out ⟨saved, ?_, later, step, fresh⟩ ?_ (by rv_fact) fun ok => by
      have := ok.2.2
      simp only [witnessScaleFactor, maxBlockWeight] at this
      omega
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
  · refine next _ out ⟨saved, ?_, later, step, fresh⟩ ?_ ?_ ⟨some, fits, Nat.le_of_not_lt fits'⟩
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    · constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
