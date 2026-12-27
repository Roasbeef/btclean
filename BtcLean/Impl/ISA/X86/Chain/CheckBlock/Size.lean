import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Size
import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.Leaves
import BtcLean.Impl.ISA.X86.Chain.SizePrefix
import BtcLean.Impl.ISA.X86.Chain.TransactionLength

/-!
  # The size of a block in CheckBlock of Core on x86-64

  Checked claims:
  * `measured`: the function goes on if the block has a transaction and its size without
    witnesses is within the limit. Else it rejects the block.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Later TxRefAt Rows VectorAt fixed_copy taken_part record_count
  prefixSize prefixSize_eq wantedSize TxAt rows_none more_rows next_room next_rows ends_frozen
  add_sub_cancel_word)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Fault size_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {c : Nat} {g : Flags}
  {post : State → Prop}

/-- The offset of the code of a rejection. -/
abbrev faultBase : Fault → Word
  | .size => coreAMD64CheckBlockBase + 240#64
  | .missing => coreAMD64CheckBlockBase + 872#64
  | .multiple => coreAMD64CheckBlockBase + 663#64
  | .counts => coreAMD64CheckBlockBase + 1470#64

set_option maxRecDepth 65536 in
/-- The number of transactions. -/
theorem counted (site : Site p H params b r m) (host : Host p lib fs)
    (stage : Stage p H fs c r m u heap)
    (wish : Wish r u) (u3 : u 3 = r 7) (u14 : u 14 = 0#64)
    (size : ∀ u g heap, Stage p H fs c r m u heap → Wish r u → u 14 = 0#64 →
      ¬b.LengthWithinLimits → Leads p lib ⟨faultBase .size, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Stage p H fs c r m u heap → Wish r u → u 3 = r 7 → u 14 = 0#64 →
      b.txs.val ≠ [] → b.txs.val.length * witnessScaleFactor ≤ maxBlockWeight →
      Ends r m b.txs.val.length u heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 360#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 185#64, u, g, heap, fs⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, _, _, _⟩ := host
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  simp only [BitVec.add_assoc, addLiterals] at last
  unfold Block.LengthWithinLimits at size
  generalize b.txs.val = xs at *
  obtain ⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩ := stage
  have ⟨u12, u13⟩ := wish
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkBlock
  have copy := fixed_copy (p := user p) later fixed
  have first' : readLE heap (r 7 + 80#64) 8 = start := by x_fact
  have last' : readLE heap (r 7 + 88#64) 8 = start + BitVec.ofNat 64 (16 * xs.length) := by x_fact
  x_run code' 240 360
  refine leads_branch (fun none => ?_) fun some => ?_
  · have none := rows_none (by decide) room none.symm
    refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
      Changes [(r 4 - 336#64, 8)] heap fin ∧ Later (user p) m fin) ⟨?_, by region, by assumption⟩ ?_
    · constructor <;> x_fact
    rintro fin ⟨saved, stores, later⟩
    have now := store _ _ stores (by simpa using by region)
    refine size _ _ _ ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, now.1, now.2⟩ ?_
      (by x_fact) fun ok => ok.1 (List.eq_nil_of_length_eq_zero none)
    constructor <;> simpa only [↓readPut]
  x_run code' 240 360
  have count : (BitVec.ofNat 64 (16 * xs.length)).sshiftRight 4 = BitVec.ofNat 64 xs.length := by
    have := record_count (b := start) (n := xs.length) (by omega)
    rwa [add_sub_cancel_word] at this
  have weight : (BitVec.ofNat 64 xs.length <<< 2).toNat = xs.length * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  simp only [add_sub_cancel_word, count, weight] at code later ⊢
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 336#64, 40)] heap fin ∧ Later (user p) m fin ∧
    readLE fin (r 4 - 336#64) 8 = start ∧ readLE fin (r 4 - 320#64) 8 = BitVec.ofNat 64 xs.length ∧
    readLE fin (r 4 - 304#64) 8 = BitVec.ofNat 64 (16 * xs.length))
    ⟨?_, by region, by assumption, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, stores, later, begin_, number, wide⟩
  have now := store _ _ stores (by simpa using by region)
  refine leads_branch (fun fits => ?_) fun large => ?_
  · refine next _ _ _ ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, now.1, now.2⟩ ?_
      (by x_fact) (by x_fact) (fun none => some (by simp [none])) fits
      ⟨by x_fact, by x_fact, number, wide⟩
    constructor <;> simpa only [↓readPut]
  · refine size _ _ _ ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, now.1, now.2⟩ ?_
      (by x_fact) fun ok => large ok.2.1
    constructor <;> simpa only [↓readPut]

/-- The state in the loop over the sizes. The counting stream is on the stack. -/
structure Summing (p : Permissions) (H : Heap (UserData p)) (fs : Word) (c n : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop extends
    Stage p H fs c r m u heap, Wish r u, Ends r m n u heap where
  /-- The block. -/
  u3 : u 3 = r 7
  /-- The result false. -/
  u14 : u 14 = 0#64
  /-- The address of the stream. -/
  object : readLE heap (r 4 - 328#64) 8 = r 4 - 280#64
  /-- The stream leads to its counter. -/
  stream : readLE heap (r 4 - 272#64) 8 = r 4 - 288#64
  /-- The first pointer is on the stack for another loop. -/
  again : readLE heap (r 4 - 312#64) 8 = readLE m (r 7 + 80#64) 8

set_option maxRecDepth 65536 in
/-- The size of one transaction. -/
theorem sizeStep {n : Nat} {a w last : Word} {tx : Tx} (site : Site p H params b r m)
    (host : Host p lib fs) (now : Summing p H fs c n r m u heap)
    (ref : TxRefAt (user p) a tx heap) (u0 : u 0 = a)
    (end_ : u 15 = last) (total : readLE heap (r 4 - 288#64) 8 = w) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 440#64, u, g, heap, fs⟩ (Reached
      (if last = a + 16#64 then coreAMD64CheckBlockBase + 472#64
        else coreAMD64CheckBlockBase + 440#64) fs fun u' heap' =>
        Summing p H fs c n r m u' heap' ∧ u' 0 = a + 16#64 ∧ Frozen (user p) heap heap' ∧
        readLE heap' (r 4 - 288#64) 8 = w + BitVec.ofNat 64 (wantedSize false tx)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := now.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, wish, ⟨u15, first, count, size⟩, u3, u14,
    object, stream, again⟩ := now
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  obtain ⟨⟨shown, fixed⟩, d, ptr, tx_⟩ := ref
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have code' := code .checkBlock
  have old : Later (user p) heap heap := .refl
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 352#64, 16)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 352#64) 8 = 4289291#64 ∧
    readLE mid (r 4 - 344#64) 8 = a ∧
    readLE mid (r 4 - 336#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE mid (r 4 - 328#64) 8 = r 4 - 280#64 ∧
    readLE mid (r 4 - 320#64) 8 = BitVec.ofNat 64 n ∧
    readLE mid (r 4 - 312#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE mid (r 4 - 304#64) 8 = BitVec.ofNat 64 (16 * n) ∧
    readLE mid (r 4 - 288#64) 8 = w ∧
    readLE mid (r 4 - 272#64) 8 = r 4 - 288#64 ∧ TxAt (user p) d tx mid ∧
    Later (user p) heap mid)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact, by x_fact, by x_fact, by assumption,
      by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later first count size object stream again total
    tx_ old
  rintro mid ⟨stores, saved, later, ret, next, first, object, count, again, size, total, stream,
    tx_, old⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 488#64, 208)] mid out) :
      Changes [(r 4 - 488#64, 208)] heap out := .trans (by region) more
  clear stores
  have low : r 4 + 18446744073709551336#64 = r 4 - 280#64 := by bv_omega
  have stream' : readLE mid (r 4 - 280#64 + 8#64) 8 = r 4 - 288#64 := by x_fact
  rw [low]
  have place (q : Nat → Word) (q4 : q 4 = r 4 - 352#64) (q6 : q 6 = r 4 - 280#64)
      (df : Forward q) : TxLength.Site p (r 4 - 288#64) q mid := by
    refine ⟨?_, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [q4, q6]
    case refine_1 => rw [ret, Wide.Canonical]; decide
    case refine_5 => exact stream'
    all_goals region
  x_call (leads_transactionLength (counter := r 4 - 288#64) (allow := false) (tx := tx) host code
    (place _ (by x_fact) (by x_fact) (by x_fact)) tx_ (by simp only [↓readPut]; rfl))
    with q out changes added
  rw [show r 4 + 18446744073709551328#64 = r 4 - 288#64 by bv_omega, total] at added
  have step := store _ out (early out (by region)) (by simpa using by region)
  clear early store
  have code' := code .checkBlock
  x_run code' 440 472
  refine .done ⟨by dsimp only; split <;> rfl, rfl, ⟨⟨?_, ⟨by x_fact, by x_fact, by x_fact⟩,
    by assumption, step.1, step.2⟩, ?_, ⟨?_, by x_fact, by x_fact, by x_fact⟩, by x_fact,
    by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, old, added⟩
  · constructor <;> x_fact
  · constructor
    · exact (congrArg _ (by x_fact)).trans wish.u12
    · exact (congrArg _ (by x_fact)).trans wish.u13
  · refine .trans ?_ u15
    x_fact

/-- The sizes of the transactions. -/
theorem sizeLoop {n : Nat} {xs : List Tx} {a w last : Word} {tx : Tx}
    (site : Site p H params b r m) (host : Host p lib fs)
    (now : Summing p H fs c n r m u heap)
    (rows : Rows (user p) (TxRefAt (user p)) 16 a (tx :: xs) heap)
    (room : a.toNat + 16 * (tx :: xs).length < 2 ^ 63) (u0 : u 0 = a) (end_ : u 15 = last)
    (behind : last = a + BitVec.ofNat 64 (16 * (tx :: xs).length))
    (total : readLE heap (r 4 - 288#64) 8 = w) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 440#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 472#64) fs fun u' heap' =>
        Summing p H fs c n r m u' heap' ∧ readLE heap' (r 4 - 288#64) 8 =
          w + BitVec.ofNat 64 ((tx :: xs).map (wantedSize false)).sum) := by
  induction xs generalizing tx a w u g heap with
  | nil =>
    refine (sizeStep site host now rows.1 u0 end_ total).mono ?_
    rintro ⟨_, q, f, out, seg⟩ ⟨pc, tls, now, _, _, total⟩
    rw [ite_eq_left (show last = a + 16#64 from behind)] at pc
    exact ⟨pc, tls, now, by simpa using total⟩
  | cons y xs ih =>
    refine from_there (sizeStep site host now rows.1 u0 end_ total)
      fun q f out ⟨now', q0, old, total⟩ => ?_
    rw [ite_eq_right fun eq => more_rows (by decide) room (behind.symm.trans eq)]
    rw [List.map_cons, List.sum_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine ih now' (rows.2.frozen old) (next_room room) q0 ?_ ?_ total
    · rw [now'.u15, ← now.u15, end_]
    · rw [behind, BitVec.add_assoc]
      exact next_rows

set_option maxRecDepth 65536 in
/-- The stream and the size of the number of transactions. -/
theorem sizeStart (site : Site p H params b r m) (host : Host p lib fs)
    (stage : Stage p H fs c r m u heap) (wish : Wish r u) (u3 : u 3 = r 7) (u14 : u 14 = 0#64)
    (few : b.txs.val.length < 2 ^ 61) (ends : Ends r m b.txs.val.length u heap) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 360#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckBlockBase + 440#64) fs fun u' heap' =>
        Summing p H fs c b.txs.val.length r m u' heap' ∧ u' 0 = readLE m (r 7 + 80#64) 8 ∧
          readLE heap' (r 4 - 288#64) 8 =
            80#64 + BitVec.ofNat 64 (prefixSize b.txs.val.length)) := by
  have store (S : List (Word × Nat)) (mid : Memory) := stage.store (S := S) (mid := mid) site
  have stack := site.stack
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩ := stage
  have ⟨u12, u13⟩ := wish
  obtain ⟨u15, first, count, size⟩ := ends
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  generalize b.txs.val.length = n at *
  have code' := code .checkBlock
  x_run code'
  have pair : (Lanes.apply (12679745#64, 0#64) (r 4 + 18446744073709551328#64, 0#64) .lowQ).2 =
      r 4 - 288#64 := by
    change r 4 + 18446744073709551328#64 = _
    bv_omega
  rw [pair] at code later ⊢
  refine leads_pause (known := fun mid => Changes [(r 4 - 352#64, 88)] heap mid ∧
    InsertSaved p fs r m mid ∧ Later (user p) m mid ∧ readLE mid (r 4 - 352#64) 8 = 4289255#64 ∧
    readLE mid (r 4 - 336#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE mid (r 4 - 328#64) 8 = r 4 - 280#64 ∧
    readLE mid (r 4 - 320#64) 8 = BitVec.ofNat 64 n ∧
    readLE mid (r 4 - 304#64) 8 = BitVec.ofNat 64 (16 * n) ∧
    readLE mid (r 4 - 288#64) 8 = 80#64 ∧
    readLE mid (r 4 - 272#64) 8 = r 4 - 288#64)
    ⟨by region, ?_, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg later first count size pair
  rintro mid ⟨stores, saved, later, ret, first, object, count, size, total, stream⟩
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have early (out : Memory) (more : Changes [(r 4 - 376#64, 112)] mid out) :
      Changes [(r 4 - 376#64, 112)] heap out := .trans (by region) more
  clear stores
  have stream' : readLE mid (r 4 + 18446744073709551336#64 + 8#64) 8 = r 4 - 288#64 := by x_fact
  refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = r 4 - 280#64 ∧
    w 6 = BitVec.ofNat 64 n ∧ Wish r w ∧ w 3 = r 7 ∧ w 5 = r 6 ∧ w 14 = 0#64 ∧
    w 15 = readLE m (r 7 + 88#64) 8 ∧ Forward w) ⟨by x_fact, by x_fact, by x_fact,
    ?_, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> simpa only [↓readPut]
  rintro w ⟨w4, w7, w6, wish, w3, w5, w14, w15, df⟩
  replace stream' : readLE mid (w 7 + 8#64) 8 = r 4 - 288#64 := by
    rw [w7]
    x_fact
  have link : Canonical (readLE mid (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  x_call (leads_prefixSize (counter := r 4 - 288#64) host code link df (by rw [w4]; region)
    (by rw [w4]; region) (by rw [w7]; region) stream' (by region) (by rw [w4]; region))
    with q out changes added
  rw [w6, toNat_small (by omega), show r 4 + 18446744073709551328#64 = r 4 - 288#64 by bv_omega,
    total] at added
  rw [show w 4 + 18446744073709551592#64 = r 4 - 376#64 by rw [w4]; bv_omega] at changes
  have code' := code .checkBlock
  x_run code' 440
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧ Later (user p) m fin ∧
    Changes [(r 4 - 312#64, 8)] out fin ∧ Ends r m n (put q 0 (readLE m (r 7 + 80#64) 8)) fin ∧
    readLE fin (r 4 - 328#64) 8 = r 4 - 280#64 ∧
    readLE fin (r 4 - 272#64) 8 = r 4 - 288#64 ∧
    readLE fin (r 4 - 312#64) 8 = readLE m (r 7 + 80#64) 8 ∧
    readLE fin (r 4 - 288#64) 8 = 80#64 + BitVec.ofNat 64 (prefixSize n))
    ⟨?_, by assumption, by region, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact,
      by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  rintro fin ⟨saved, later, stores, ends, object, stream, again, total⟩
  have step := store _ fin ((early out (by region)).trans (by region))
    (by simpa using by region)
  refine reached ⟨⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step.1, step.2⟩, ?_, ends,
    by x_fact, by x_fact, object, stream, again⟩, by x_fact, total⟩
  constructor
  · exact (congrArg _ (by x_fact)).trans wish.u12
  · exact (congrArg _ (by x_fact)).trans wish.u13

set_option maxRecDepth 65536 in
/-- The test of the size. -/
theorem measured (site : Site p H params b r m) (host : Host p lib fs)
    (stage : Stage p H fs c r m u heap) (wish : Wish r u) (u3 : u 3 = r 7) (u14 : u 14 = 0#64)
    (size : ∀ u g heap, Stage p H fs c r m u heap → Wish r u → u 14 = 0#64 →
      ¬b.LengthWithinLimits → Leads p lib ⟨faultBase .size, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Summing p H fs c b.txs.val.length r m u heap → b.LengthWithinLimits →
      Leads p lib ⟨coreAMD64CheckBlockBase + 493#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 185#64, u, g, heap, fs⟩ post := by
  refine counted site host stage wish u3 u14 size
    fun u g heap stage wish u3 u14 some fits ends => ?_
  have few : b.txs.val.length < 2 ^ 61 := by
    simp only [witnessScaleFactor, maxBlockWeight] at fits
    omega
  refine from_there (sizeStart site host stage wish u3 u14 few ends)
    fun u g heap ⟨now, u0, total⟩ => ?_
  obtain ⟨_, start, first, last, room, rows⟩ := site.txs
  change readLE m (r 7 + 80#64) 8 = start at first
  simp only [BitVec.add_assoc, addLiterals] at last
  have parts := size_parts (b := b) (by omega)
  have small := site.small
  obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil some
  rw [cons] at rows room last
  refine from_there (sizeLoop site host now (rows.frozen now.later) room (u0.trans first) rfl
    (now.u15.trans last) total) fun u g heap ⟨now, total⟩ => ?_
  rw [← cons, BitVec.add_assoc, ← BitVec.ofNat_add, show 80#64 = BitVec.ofNat 64 80 from rfl,
    ← BitVec.ofNat_add, ← Nat.add_assoc, ← parts] at total
  have stack := site.stack
  have ⟨⟨saved, ⟨u4, u5, df⟩, later, step, fresh⟩, ⟨u12, u13⟩, ⟨u15, first', count, wide⟩, u3, u14,
    object, stream, again⟩ := now
  have code' := saved.code .checkBlock
  have weight : (BitVec.ofNat 64 b.strippedSize <<< 2).toNat = b.strippedSize * 4 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  x_run code' 240 493
  rw [weight]
  have wish : ∀ v, Wish r (put u 0 v) := fun v => by constructor <;> simpa only [↓readPut]
  refine leads_branch (fun large => ?_) fun fits' => ?_
  · exact size _ _ heap ⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step, fresh⟩ (wish _)
      (by x_fact) fun ok => absurd large
        (Nat.not_lt.mpr (by simpa [witnessScaleFactor, maxBlockWeight] using ok.2.2))
  · exact next _ _ heap ⟨⟨saved, ⟨by x_fact, by x_fact, by x_fact⟩, later, step, fresh⟩, wish _,
      ⟨by x_fact, first', count, wide⟩, by x_fact, by x_fact, object, stream, again⟩
      ⟨some, fits, Nat.le_of_not_lt fits'⟩

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
