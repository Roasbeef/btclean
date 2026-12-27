import BtcLean.Impl.ISA.Spend.SigningMode
import BtcLean.Impl.ISA.Spend.SigningRows
import BtcLean.Impl.ISA.X86.LegacyLoops
import BtcLean.Impl.ISA.X86.LegacyModes

/-!
  # All edits of calcSignatureHash on x86-64

  The hash type selects the edits of the transaction copy.

  Checked claims:
  * From the first loop the routine reaches the allocation of its result with
    the records and the header that the hash type asks for.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap : Word}
  {version time : BitVec 32} {method : UInt8} {depth index cost : Nat} {I : Word → Prop}
  {start mem : Memory} {c : Copy} {s : State}

/-- What holds at the allocation of the result. The edits started in the
memory `heap`. -/
structure Edited (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start mem heap : Memory) (cost : Nat) (c : Copy) (ptr len cap link tx : Word) (index : Nat)
    (method : UInt8) (version time : BitVec 32) (m : Memory) : Prop where
  /-- The header of the copy and its blocks. -/
  working : ∃ capIn, Working p H sp g depth I start mem
    (work (if anyoneCanPay method.toUInt32 then c.ins + word (8 * index) else c.ins) c.outs
        (if anyoneCanPay method.toUInt32 then 1 else word c.numIn) capIn
        (word (keptOutputs c index method)) (word c.numOut) version time ++
      script ptr len cap link tx (kindOf method) index) cost c m
  /-- The records. -/
  rows : Rows c heap index ptr len (isSingle method.toUInt32 && !isNone method.toUInt32)
    (isNone method.toUInt32 || isSingle method.toUInt32) m

/-- The routine makes all edits. -/
theorem edits (w : Working p H sp g depth I start mem
      (work c.ins c.outs (word c.numIn) (word c.numIn) (word c.numOut) (word c.numOut) version
        time ++ script ptr len cap link tx (kindOf method) index) cost c s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (flag : Opcodes p I start) (deep : 8 ≤ depth) (valid : index < c.numIn)
    (regular : ¬(isSingle method.toUInt32 = true ∧ c.numOut ≤ index))
    (enough : len.toNat ≤ cap.toNat ∧ cap.toNat < 2 ^ 63) (run : Runs (here + 300) sp g s)
    (r0 : s.regs 0 = 0)
    (r2 : s.regs 2 = word c.numIn) (r6 : s.regs 6 = len) (r8 : s.regs 8 = ptr)
    (r9 : s.regs 9 = cap) (r10 : s.regs 10 = word index) :
    CheckedArrives p s fun u => Runs (here + 593) sp g u ∧
      Edited p H sp g depth I start mem s.mem cost c ptr len cap link tx index method version time
        u.mem := by
  have room := w.room
  have few : c.numIn < 2 ^ 58 := by have := room.fitsIn; omega
  have few' : c.numOut < 2 ^ 60 := by have := room.fitsOut; omega
  refine arrives_bind (scripts w code user flag deep few (by omega) (by field_mem) (by field_mem)
    run r0 r2 r6 r8 r9 r10) fun t ⟨run, t10, mem_⟩ => ?_
  have rows : Rows c s.mem index ptr len false false t.mem := by
    rw [mem_]
    exact .scripts room enough
  replace w := w.wrote (r := (c.inRow, 96 * c.numIn)) (out := t.mem) (by simp [Copy.rows]) (by
    rw [mem_]
    exact scriptEdit_local.array room.fitsIn le_rfl)
  clear mem_
  -- The last step is the same in all cases.
  have last {n : Nat} {blanked cleared : Bool} (v : State) (run : Runs (here + 521) sp g v)
      (v10 : v.regs 10 = word index) (w : Working p H sp g depth I start mem
        (work c.ins c.outs (word c.numIn) (word c.numIn) (word n) (word c.numOut) version
          time ++ script ptr len cap link tx (kindOf method) index) cost c v.mem)
      (rows : Rows c s.mem index ptr len blanked cleared v.mem)
      (count : n = keptOutputs c index method)
      (blank : blanked = (isSingle method.toUInt32 && !isNone method.toUInt32))
      (clear : cleared = (isNone method.toUInt32 || isSingle method.toUInt32)) :
      CheckedArrives p v fun u => Runs (here + 593) sp g u ∧
        Edited p H sp g depth I start mem s.mem cost c ptr len cap link tx index method version time
          u.mem := by
    subst count blank clear
    refine arrives_mono (isolate w.kept.rebase code user deep run v10 valid (by omega))
      fun u ⟨run, capIn, k⟩ => ⟨run, ⟨capIn, w.next k⟩, rows.still fun _ one =>
        k.same (.owned (w.objects.owned _ (blocks_rows one)))⟩
  refine arrives_bind (split (method := method) w.kept code user deep (by field_mem) run)
    fun v ⟨run, v10, mem_⟩ => ?_
  rw [t10] at v10
  rw [← mem_] at w rows
  by_cases none : isNone method.toUInt32 = true
  · have single := none_single method none
    rw [ite_eq_left none] at run
    refine arrives_bind (dropOutputs w.kept.rebase code user run) fun x ⟨run, x0, x1, x10, k⟩ => ?_
    have same := rows.still fun _ one => k.same (.owned (w.objects.owned _ (blocks_rows one)))
    replace w := w.next k
    refine arrives_bind (sequences true w code user flag deep few (by omega) (by field_mem)
      (by field_mem) run x0 x1 (x10.trans v10)) fun y ⟨run, y10, mem_⟩ => ?_
    refine last y run y10 (w.wrote (r := (c.inRow, 96 * c.numIn)) (by simp [Copy.rows]) ?_)
      (mem_ ▸ same.sequences room) (by rw [keptOutputs, ite_eq_left none])
      (by rw [none, single]; rfl)
      (by rw [none]; rfl)
    rw [mem_]
    exact sequenceEdit_local.array room.fitsIn le_rfl
  rw [ite_eq_right none] at run
  by_cases single : isSingle method.toUInt32 = true
  · have inside : index < c.numOut := Nat.lt_of_not_ge fun h => regular ⟨single, h⟩
    rw [ite_eq_left single] at run
    refine arrives_bind (keepOutputs w.kept.rebase code user run v10 inside (by omega))
      fun x ⟨run, x0, x10, k⟩ => ?_
    have same := rows.still fun _ one => k.same (.owned (w.objects.owned _ (blocks_rows one)))
    replace w := w.next k
    refine arrives_bind (blanks w code user flag deep few' inside (by field_mem) (by field_mem)
      (by field_mem) run x0 x10) fun y ⟨run, y0, y1, y10, mem_⟩ => ?_
    have same : Rows c s.mem index ptr len true false y.mem := mem_ ▸ same.blanks room inside.le
    replace w := w.wrote (r := (c.outRow, 32 * c.numOut)) (out := y.mem) (by simp [Copy.rows]) (by
      rw [mem_]
      exact blankEdit_local.array room.fitsOut inside.le)
    refine arrives_bind (sequences false w code user flag deep few (by omega) (by field_mem)
      (by field_mem) run y0 y1 y10) fun z ⟨run, z10, mem_⟩ => ?_
    refine last z run z10 (w.wrote (r := (c.inRow, 96 * c.numIn)) (by simp [Copy.rows]) ?_)
      (mem_ ▸ same.sequences room)
      (by rw [keptOutputs, ite_eq_right none, ite_eq_left single])
      (by rw [single, Bool.eq_false_of_not_eq_true none]; rfl) (by rw [single, Bool.or_true])
    rw [mem_]
    exact sequenceEdit_local.array room.fitsIn le_rfl
  rw [ite_eq_right single] at run
  exact last v run v10 w rows (by rw [keptOutputs, ite_eq_right none, ite_eq_right single])
    (by rw [Bool.eq_false_of_not_eq_true single]; rfl)
    (by rw [Bool.eq_false_of_not_eq_true none, Bool.eq_false_of_not_eq_true single]; rfl)

end BtcLean.Impl.ISA.X86.Legacy
