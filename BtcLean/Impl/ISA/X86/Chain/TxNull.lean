import BtcLean.Impl.ISA.RV64.Chain.TxNull
import BtcLean.Impl.ISA.X86.Chain.TxRejected
import BtcLean.Impl.ISA.X86.Chain.TxScan
import BtcLean.Impl.ISA.X86.Chain.TxSizes

/-!
  # The last checks of CheckTransaction in Core on x86-64

  The script of a coinbase has 2 to 100 bytes. The inputs of other transactions do not
  spend the null outpoint.

  Checked claims:
  * `txNulls`: the loop comes to the rejection exactly if an input spends the null outpoint.
  * `txCoinbase`: the code before it separates the coinbase and tests the size of its script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt Rows TxFault TxAt Later null_iff coinbase_iff hash_rounds
  more_rows next_room next_rows some_rows fixed_copy)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {g : Flags}

/-- The end of the last checks. The next code is the deletion of the set or a rejection. -/
def TxNullDone (ok : Prop) (fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps txLoopKept t.regs u ∧
    (t.pc = coreAMD64CheckTransactionBase + 1522#64 ∧ ok ∨
      ∃ c : TxFault, (c = .script ∨ c = .null) ∧ t.pc = faultBase c ∧ ¬ok)

/-- One round of the loop over the inputs. -/
def TxNullRound (b last fs : Word) (null : Prop) (u : Nat → Word) (heap : Memory) (t : State) :
    Prop :=
  t.mem = heap ∧ t.fsBase = fs ∧ Keeps (7 :: txLoopKept) t.regs u ∧
    (t.pc = faultBase .null ∧ null ∨
      t.pc = (if b + 104#64 = last then coreAMD64CheckTransactionBase + 1522#64
        else coreAMD64CheckTransactionBase + 1904#64) ∧ ¬null ∧
        t.regs 1 = b + 104#64 ∧ t.regs 6 = b + 104#64 + 32#64)

set_option maxRecDepth 65536 in
/-- The end of a round for an input that is not null. -/
theorem txNullNext {b last : Word} {null : Prop} {u q : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockAMD64.image heap) (kept : Keeps (7 :: txLoopKept) q u)
    (other : ¬null) (q7 : q 7 = last) (q6 : q 6 = b + 32#64) (q1 : q 1 = b) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1993#64, q, g, heap, fs⟩
      (TxNullRound b last fs null u heap) := by
  have code' := code .checkTransaction
  replace kept (v w : Word) : Keeps (7 :: txLoopKept) (put (put q 6 v) 1 w) u := by
    clear q7 q6 q1
    x_keeps
  x_run code' 1522 1904
  refine leads_branch (fun yes => ?_) fun no => ?_
  · x_run code' 1522
    refine .done ⟨rfl, rfl, kept _ _, .inr ⟨?_, other, by x_fact, by x_fact⟩⟩
    rw [ite_eq_left yes]
    rfl
  · refine .done ⟨rfl, rfl, kept _ _, .inr ⟨?_, other, by x_fact, by x_fact⟩⟩
    rw [ite_eq_right no]
    rfl

set_option maxRecDepth 65536 in
/-- One round of the loop over the inputs. -/
theorem txNull {x : TxIn} {b last : Word} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockAMD64.image heap) (row : InputAt (user p) b x heap) (u7 : u 7 = last)
    (u1 : u 1 = b) (u6 : u 6 = b + 32#64) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1904#64, u, g, heap, fs⟩
      (TxNullRound b last fs (x.prevout = .null) u heap) := by
  have code' := code .checkTransaction
  obtain ⟨shown, fixed⟩ := row.record.user
  rw [← null_iff row]
  x_run code' 1979
  rw [hash_rounds]
  refine leads_branch (fun yes => absurd yes (by decide)) fun _ => ?_
  x_run code' 1979
  refine (txScanEach (b := b) code shown (by x_fact) (by x_fact) (by x_fact)).bind ?_
  rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
  dsimp only at same tls keeps h
  subst same
  replace tls := tls.symm
  subst tls
  have q7 : q 7 = last := by x_fact
  have q6 : q 6 = b + 32#64 := by x_fact
  have q1 : q 1 = b := by x_fact
  have kept : Keeps (7 :: txLoopKept) q u := by
    clear q7 q6 q1 u7 u1 u6
    x_keeps
  have still (v : Word) : Keeps (7 :: txLoopKept) (put q 2 v) u := by
    clear q7 q6 q1 u7 u1 u6
    x_keeps
  clear keeps
  rcases h with ⟨rfl, some⟩ | ⟨rfl, zero, q0⟩
  · exact txNullNext code kept (fun null => some null.1) q7 q6 q1
  · x_run code'
    x_run code'
    x_run code'
    x_run code' 1993 2342
    simp only [ones_four]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · exact .done ⟨rfl, rfl, still _, .inl ⟨rfl, zero, yes⟩⟩
    · exact txNullNext code (still _) (fun null => no null.2) q7 q6 q1

/-- The loop over the inputs. -/
theorem txNulls {x : TxIn} {xs : List TxIn} {b last : Word} {u : Nat → Word} {g : Flags}
    {heap : Memory} (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63) (u7 : u 7 = last) (u1 : u 1 = b)
    (u6 : u 6 = b + 32#64) (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1904#64, u, g, heap, fs⟩
      (TxNullDone (∀ y ∈ x :: xs, y.prevout ≠ .null) fs u heap) := by
  refine (txNull code rows.1 u7 u1 u6).bind ?_
  rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
  dsimp only at same tls keeps h
  subst same
  replace tls := tls.symm
  subst tls
  have tail : Keeps txLoopKept q u := fun n mem => keeps n (.tail _ mem)
  rcases h with ⟨rfl, null⟩ | ⟨rfl, other, q1, q6⟩
  · exact .done ⟨rfl, rfl, tail, .inr ⟨.null, .inr rfl, rfl, fun all => all x (.head _) null⟩⟩
  cases xs with
  | nil =>
    rw [ite_eq_left (show b + 104#64 = last from end_.symm)]
    exact .done ⟨rfl, rfl, tail, .inl ⟨rfl, by simpa using other⟩⟩
  | cons y xs =>
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq.symm)]
    refine (txNulls code rows.2 (next_room room) ((keeps 7 (by decide)).trans u7) q1 q6
      (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨same, tls, kept, h⟩
      refine ⟨same, tls, fun n mem => (kept n mem).trans (tail n mem), ?_⟩
      rw [show (∀ z ∈ x :: y :: xs, z.prevout ≠ .null) ↔ ∀ z ∈ y :: xs, z.prevout ≠ .null by
        rw [List.forall_mem_cons, and_iff_right other]]
      exact h
termination_by xs.length

/-- The test of a size of more than 28 bytes. The field holds the size plus 29. -/
theorem coinbase_long {v : BitVec 32} {n : Nat} (small : n < 2 ^ 31)
    (size : (v.setWidth 64 + 18446744073709551587#64).setWidth 32 = BitVec.ofNat 32 n) :
    (v - 31#32).toNat ≤ 98 ↔ 2 ≤ n ∧ n ≤ 100 := by
  have value : (v - 31#32) + 2#32 = BitVec.ofNat 32 n := by
    rw [← size]
    bv_omega
  generalize v - 31#32 = z at value ⊢
  have sum := congrArg BitVec.toNat value
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at sum
  have := z.isLt
  omega

set_option maxRecDepth 65536 in
/-- The start of the loop. -/
theorem txNullAll {xs : List TxIn} {b last : Word} {u : Nat → Word} {heap : Memory}
    (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (InputAt (user p)) 104 b xs heap)
    (room : b.toNat + 104 * xs.length < 2 ^ 63) (some : xs ≠ []) (u7 : u 7 = last)
    (u1 : u 1 = b) (end_ : last = b + BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1885#64, u, g, heap, fs⟩
      (TxNullDone (∀ y ∈ xs, y.prevout ≠ .null) fs u heap) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil some
  have code' := code .checkTransaction
  have kept (v : Word) : Keeps txLoopKept (put u 6 v) u := by
    clear u7 u1
    x_keeps
  x_run code' 1904
  refine leads_branch (fun yes => absurd (end_.symm.trans yes) (some_rows (by decide) room))
    fun _ => ?_
  x_run code' 1904
  refine (txNulls (u := put u 6 (b + 32#64)) code rows room (by x_fact) (by x_fact)
    (by x_fact) end_).mono ?_
  rintro t ⟨same, tls, keeps, h⟩
  exact ⟨same, tls, fun n mem => (keeps n mem).trans (kept _ n mem), h⟩

set_option maxRecDepth 65536 in
/-- The coinbase test and the test of the script of a coinbase. The other transactions go
on to the loop. -/
theorem txCoinbase {tx : Tx} {r u : Nat → Word} {m heap : Memory}
    (code : Linked p CoreBlockAMD64.image heap) (object : TxAt (user p) (r 7) tx m)
    (later : Later (user p) m heap) (some : tx.body.inputs.val ≠ []) (u5 : u 5 = r 7) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 1861#64, u, g, heap, fs⟩
      (TxNullDone (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
        else tx.AllInputOutpointsNeNull) fs u heap) := by
  obtain ⟨header, start, first, last, room, rows⟩ := object.inputs
  have both := fixed_copy later header.fixed
  obtain ⟨shown, fixed⟩ := header.user
  have code' := code .checkTransaction
  replace rows := rows.frozen later
  have shape := coinbase_iff tx
  have null : tx.AllInputOutpointsNeNull ↔ ∀ y ∈ tx.body.inputs.val, y.prevout ≠ .null := by
    simp [Tx.AllInputOutpointsNeNull, TxBody.spends]
  have bounds (x : TxIn) (one : tx.body.inputs.val = [x]) :
      tx.FirstScriptSigSizeWithinCoinbaseBounds ↔ 2 ≤ x.scriptSig.code.val.length ∧
        x.scriptSig.code.val.length ≤ 100 := by
    unfold Tx.FirstScriptSigSizeWithinCoinbaseBounds
    rw [one]
    rfl
  generalize tx.body.inputs.val = xs at *
  have rest (q : Nat → Word) (g : Flags) (kept : Keeps txLoopKept q u) (no : ¬tx.Coinbase)
      (q7 : q 7 = start + BitVec.ofNat 64 (104 * xs.length)) (q1 : q 1 = start) :
      Leads p lib ⟨coreAMD64CheckTransactionBase + 1885#64, q, g, heap, fs⟩
        (TxNullDone (if tx.Coinbase then tx.FirstScriptSigSizeWithinCoinbaseBounds
          else tx.AllInputOutpointsNeNull) fs u heap) := by
    rw [ite_eq_right no, null]
    refine (txNullAll code rows room some q7 q1 rfl).mono ?_
    rintro t ⟨same, tls, keeps, h⟩
    exact ⟨same, tls, fun n mem => (keeps n mem).trans (kept n mem), h⟩
  x_run code' 2011 1885
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := one_record room yes
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record.user
    x_run code' 2059
    refine (txScanFirst (b := start) code shown' (by x_fact) (by x_fact)).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨same, tls, keeps, h⟩
    dsimp only at same tls keeps h
    subst same tls
    have q7 : q 7 = start + BitVec.ofNat 64 (104 * [x].length) := by x_fact
    have q1 : q 1 = start := by x_fact
    have kept : Keeps txLoopKept q u := by
      clear q7 q1 u5
      x_keeps
    have still (v : Word) : Keeps txLoopKept (put q 0 v) u := by
      clear q7 q1 u5
      x_keeps
    clear keeps
    rcases h with ⟨rfl, some⟩ | ⟨rfl, zero, q0⟩
    · refine rest _ _ kept ?_ q7 q1
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact some ((null_iff row).mpr isNull).1
    x_run code' 1885 2083
    simp only [ones_four]
    refine leads_branch (fun yes => ?_) fun no => ?_
    · have isNull := (null_iff row).mp ⟨zero, yes⟩
      rw [ite_eq_left (shape.mpr ⟨x, rfl, isNull⟩), bounds x rfl]
      obtain ⟨v, stored, size⟩ := size_field row.script
      have small := row.script.small
      generalize x.scriptSig.code.val.length = n at *
      simp only [BitVec.add_assoc, addLiterals] at stored
      x_run code' 1522 2107
      refine leads_branch (fun yes => ?_) fun no => ?_
      · have short : v = BitVec.ofNat 32 n ∧ n ≤ 28 :=
          size.resolve_right fun long => absurd yes (by omega)
        rw [short.1]
        have low : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
        x_run code' 1522 2107
        rw [low]
        refine leads_branch (fun more => ?_) fun less => ?_
        · exact .done ⟨rfl, rfl, still _, .inl ⟨rfl, by omega⟩⟩
        · x_run code' 2107
          exact .done ⟨rfl, rfl, still _, .inr ⟨.script, .inl rfl, rfl, by omega⟩⟩
      · have long := (size.resolve_left fun short => no (by
          rw [short.1, BitVec.toNat_ofNat]; omega)).2
        x_run code' 1522 2107
        refine leads_branch (fun yes => ?_) fun no => ?_
        · exact .done ⟨rfl, rfl, still _, .inl ⟨rfl, (coinbase_long small long).mp yes⟩⟩
        · exact .done ⟨rfl, rfl, still _, .inr ⟨.script, .inl rfl, rfl,
            fun fits => no ((coinbase_long small long).mpr fits)⟩⟩
    · refine rest _ _ kept ?_ q7 q1
      rw [shape]
      rintro ⟨y, one, isNull⟩
      cases one
      exact no ((null_iff row).mpr isNull).2
  · refine rest _ _ ?_ ?_ (by x_fact) (by x_fact)
    · clear u5
      x_keeps
    · rw [shape]
      rintro ⟨x, rfl, _⟩
      exact no (by simp)

end BtcLean.Impl.ISA.X86.Chain
