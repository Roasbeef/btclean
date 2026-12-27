import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireIntegers
import BtcLean.Impl.ISA.RV64.WireStand

/-!
  # The width of an integer in encoding/binary on RV64

  binary.Write asks intDataSize for the number of bytes. The function compares
  the hash in the type descriptor with constants, two of them from read-only
  memory. It has no frame and spills its arguments into the frame of its caller.

  Checked claims:
  * Every run with a uint32, an int32 or an int64 returns the width of the type
    and changes only the spill slots.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (readText)
open BtcLean.Impl.ISA.RV64.Method (Layout Runs)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {n : Integer}
  {msg : List UInt8} {s : State}

namespace Size

/-- The linked address of the routine. -/
abbrev here : Word := btcdRV64BinaryDataSizeBase

/-- The routine has two argument slots and no frame. -/
abbrev layout : Layout := ⟨0, 16⟩

/-- The routine stores its arguments. -/
theorem enter (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryDataSize)) (run : Runs here S.sp S.g s)
    (type : s.regs 10 = (Integer.type n).1) :
    CheckedArrives p s fun u => Runs (here + 8) S.sp S.g u ∧ u.regs 10 = (Integer.type n).1 ∧
      u.regs 1 = s.regs 1 ∧ Held p H layout S s.mem [] u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  wire_lose code k text 8 8
  rv_step text run []
  wire_lose code k text 16 8
  rv_step text 8 run [type]
  rw [ite_eq_right (by cases n <;> decide)]
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, type, rfl, k⟩

/-- The state between two comparisons at the offset `off`. The register T0 holds
the hash of the type. -/
def Look (S : Spot) (type hash back off : Word) (m : Memory) (u : State) : Prop :=
  Runs (here + off) S.sp S.g u ∧ u.regs 5 = hash ∧ u.regs 10 = type ∧ u.regs 1 = back ∧ u.mem = m

variable {type hash back off goal : Word} {m : Memory} {post : State → Prop}

/-- The routine loads the hash of the type. -/
theorem load (text : Text.Mapped here btcdRV64BinaryDataSize s.mem)
    (ex : TextAccess p here btcdRV64BinaryDataSize.size)
    (value : readLE s.mem (type + 16) 4 = hash) (read : DataAccess p.readable (type + 16) 4)
    (run : Runs (here + 8) S.sp S.g s) (r10 : s.regs 10 = type) (link : s.regs 1 = back) :
    CheckedArrives p s (Look S type hash back 12 s.mem) := by
  refine from_pc run.pc ?_
  rv_step text 12 run [r10, value]
  exact ⟨read, _, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, r10, link, rfl⟩

/-- One comparison, then the rest. -/
theorem Look.next (_ : Look S type hash back off m s)
    (step : CheckedArrives p s (Look S type hash back goal m))
    (rest : ∀ t, Look S type hash back goal m t → CheckedArrives p t post) :
    CheckedArrives p s post :=
  Method.arrives_bind step rest

/-- `hop text look at` follows the comparison after `look` and goes on at the
offset `at`. With `via` it passes the earlier offsets on the way. -/
local macro "hop " text:ident look:ident via:num* " to " stop:num : tactic => do
  let steps ← via.mapM fun mid => `(tactic| (
    rv_step $text:ident $mid:num run [r5, r10]
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip))
  let steps := #[← `(tactic| skip)] ++ steps
  `(tactic| (
    refine Look.next (goal := $stop) $look ?_ fun _ $look => ?_
    · obtain ⟨run, r5, r10, r1, same⟩ := $look
      rw [← same] at $text:ident
      refine from_pc run.pc ?_
      ($[$steps]*)
      rv_step $text:ident $stop:num run [r5, r10]
      first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip
      exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r10, r1, same⟩))

/-- The case of the type returns the width. -/
theorem leave (text : Text.Mapped here btcdRV64BinaryDataSize s.mem)
    (ex : TextAccess p here btcdRV64BinaryDataSize.size) (even : back &&& ~~~1 = back)
    (run : Runs (Integer.sized n) S.sp S.g s) (link : s.regs 1 = back) :
    CheckedArrives p s fun u => Runs back S.sp S.g u ∧ u.regs 10 = word n.width ∧
      u.regs 11 = 0 ∧ u.mem = s.mem := by
  refine from_pc run.pc ?_
  cases n
  · change CheckedArrives p ⟨here + 1074, _, _⟩ _
    rv_step text run [link]
    exact ⟨⟨even, run.stack, run.thread⟩, trivial⟩
  · change CheckedArrives p ⟨here + 1074, _, _⟩ _
    rv_step text run [link]
    exact ⟨⟨even, run.stack, run.thread⟩, trivial⟩
  change CheckedArrives p ⟨here + 1110, _, _⟩ _
  rv_step text run [link]
  exact ⟨⟨even, run.stack, run.thread⟩, trivial⟩

/-- `pick text look at` follows the comparison of the type itself, which ends at
the case. -/
local macro "pick " text:ident look:ident stop:num : tactic =>
  `(tactic| (
    obtain ⟨run, r5, r10, r1, same⟩ := $look
    rw [← same] at $text:ident
    refine from_pc run.pc ?_
    rv_step $text:ident $stop:num run [r5, r10]
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)] | skip
    exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r1, same⟩))

/-- The comparisons lead to the case of a uint32. -/
theorem unsigned (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryDataSize))
    (loaded : Integer.Loaded .uint32 p S.I S.start) (run : Runs (here + 8) S.sp S.g s)
    (r10 : s.regs 10 = btcdRV64Uint32TypeBase) (link : s.regs 1 = back) :
    CheckedArrives p s fun u => Runs (here + 1074) S.sp S.g u ∧ u.regs 1 = back ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .uint32
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run r10
    link) fun _ look => ?_
  hop text look to 24
  hop text look to 36
  hop text look to 48
  hop text look to 108
  hop text look to 120
  pick text look 1074

/-- The comparisons lead to the case of an int64. -/
theorem amount (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryDataSize))
    (loaded : Integer.Loaded .int64 p S.I S.start) (run : Runs (here + 8) S.sp S.g s)
    (r10 : s.regs 10 = btcdRV64Int64TypeBase) (link : s.regs 1 = back) :
    CheckedArrives p s fun u => Runs (here + 1110) S.sp S.g u ∧ u.regs 1 = back ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .int64
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run r10
    link) fun _ look => ?_
  hop text look to 24
  hop text look to 278
  hop text look to 290
  hop text look 302 344 to 348
  pick text look 1110

/-- The comparisons lead to the case of an int32. Two of them take their bounds
from memory. -/
theorem signed (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryDataSize))
    (loaded : Integer.Loaded .int32 p S.I S.start) (run : Runs (here + 8) S.sp S.g s)
    (r10 : s.regs 10 = btcdRV64Int32TypeBase) (link : s.regs 1 = back) :
    CheckedArrives p s fun u => Runs (here + 1074) S.sp S.g u ∧ u.regs 1 = back ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := h.now code
  have lowRun := loaded.bounds (btcdRV64BinaryLowHashBase, btcdRV64BinaryLowHash)
    (by simp [Integer.bounds])
  have highRun := loaded.bounds (btcdRV64BinaryHighHashBase, btcdRV64BinaryHighHash)
    (by simp [Integer.bounds])
  have low : readLE s.mem btcdRV64BinaryLowHashBase 8 = 0x92bb725d :=
    (readText (by decide +kernel) (lowRun.now h.kept.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  have high : readLE s.mem btcdRV64BinaryHighHashBase 8 = 0x92f0f757 :=
    (readText (by decide +kernel) (highRun.now h.kept.frame) 0 8 (by decide +kernel)).trans
      (by decide +kernel)
  dsimp only at text ex
  refine Method.arrives_bind (load text ex (Integer.hash_eq .int32
    (loaded.type.now h.kept.frame)) ⟨by decide, loaded.type.1.field 16 4 (by decide)⟩ run r10
    link) fun _ look => ?_
  hop text look to 534
  hop text look to 548
  refine Look.next (goal := 720) look ?_ fun _ look => ?_
  · obtain ⟨run, r5, r10, r1, same⟩ := look
    rw [← same] at text low
    refine from_pc run.pc ?_
    rv_step text 720 run [r5, r10]
    have at_ : here + 4605328#64 = btcdRV64BinaryLowHashBase := by decide
    rw [at_, low, ite_eq_left (by decide)]
    exact ⟨⟨by decide, lowRun.1.field 0 8 (by decide)⟩, _, .refl, ⟨rfl, run.stack, run.thread⟩,
      r5, r10, r1, same⟩
  refine Look.next (goal := 780) look ?_ fun _ look => ?_
  · obtain ⟨run, r5, r10, r1, same⟩ := look
    rw [← same] at text high
    refine from_pc run.pc ?_
    rv_step text 734 run [r5, r10]
    rw [ite_eq_right (by decide)]
    rv_step text 742 run [r5, r10]
    have at_ : here + (734#64 + (4608000 + -1646)) = btcdRV64BinaryHighHashBase := by decide
    rw [at_, high]
    refine ⟨⟨by decide, highRun.1.field 0 8 (by decide)⟩, ?_⟩
    rv_step text 776 run [r5, r10]
    rw [ite_eq_left (by decide)]
    rv_step text 780 run [r5, r10]
    rw [ite_eq_right (by decide)]
    exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, r5, r10, r1, same⟩
  pick text look 1074

/-- The comparisons lead to the case of the type. -/
theorem select (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (here, btcdRV64BinaryDataSize))
    (loaded : Integer.Loaded n p S.I S.start) (run : Runs (here + 8) S.sp S.g s)
    (r10 : s.regs 10 = (Integer.type n).1) (link : s.regs 1 = back) :
    CheckedArrives p s fun u => Runs (Integer.sized n) S.sp S.g u ∧ u.regs 1 = back ∧
      u.mem = s.mem := by
  cases n
  · exact unsigned h code loaded run r10 link
  · exact signed h code loaded run r10 link
  exact amount h code loaded run r10 link

end Size

/-- Every run with one of the integers returns its width. It uses the first two
spill slots of the caller. -/
theorem size_run (line : Line p H S 24 msg s.mem) (run : Runs Size.here S.sp S.g s)
    (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (code : Linked p S.I S.start (Size.here, btcdRV64BinaryDataSize))
    (tables : Integer.Loaded n p S.I S.start) (type : s.regs 10 = (Integer.type n).1) :
    Served p lib (fun t => Runs (s.regs 1) S.sp S.g t ∧ t.regs 10 = word n.width ∧
      t.regs 11 = 0 ∧ GoEffect p writerAssert H S.sp [(S.sp + 8, 16)] 0 s.mem t.mem) s := by
  refine Served.block (Size.enter line.held code run type) fun t ⟨run, t10, t1, k⟩ => ?_
  refine Served.block (Size.select ⟨k.kept.rebase, fun _ _ => rfl⟩ code tables run t10 t1)
    fun u ⟨run, u1, same⟩ => ?_
  refine Served.block (Size.leave (same ▸ k.now code) code.1 even run u1)
    fun v ⟨run, v10, v11, vm⟩ => .done ⟨run, v10, v11, ?_⟩
  rw [vm, same]
  obtain ⟨_, step, _⟩ := line.stores (k := 0) (n := 16) k.writes
  refine ⟨step.grown, fun x used away => step.kept x used fun r mem => ?_, step.tables, step.cached⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact Nat.zero_le _
  obtain rfl := List.mem_singleton.mp mem
  exact away _ (.head _)

end BtcLean.Impl.ISA.RV64.Wire
