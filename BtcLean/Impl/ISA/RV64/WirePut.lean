import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.RV64.WireAsks
import BtcLean.Impl.ISA.RV64.WireFill
import BtcLean.Impl.ISA.RV64.WireIntegers
import BtcLean.Impl.ISA.X86.WireNumber

/-!
  # The little-endian PutUint32 and PutUint64 on RV64

  Each method stores one word into a slice of four or eight bytes, byte by byte.

  Checked claims:
  * Every run stores the bytes of the word in little-endian order and returns.
    The slice may have any alignment.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Method (Runs Enters Layout)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Integer)

set_option maxRecDepth 32768

/-- The bytes of an integer, one by one. -/
theorem integer_bytes (n : Integer) (v : Word) : n.encode v =
    (List.range n.width).map fun i => UInt8.ofBitVec ((v >>> (8 * i)).truncate 8) := by
  refine List.ext_getElem (by simp [n.encode_length]) fun i hi _ => ?_
  have wide : n.width ≤ 8 := by cases n <;> decide
  have same := X86.Wire.number_bytes (v := v) (w := v.setWidth (8 * n.width)) wide
    (fun j lt => by simp [lt]) i hi
  simp only [List.getElem_map, List.getElem_range]
  exact (congrArg UInt8.ofBitVec same).symm

namespace Put

/-- The frame of the methods. The spill slots hold the receiver and the pointer. -/
abbrev layout : Layout := ⟨8, 16⟩

variable {p : Permissions} {H : GoHeap} {S : Spot} {b v link : Word} {os : List (Word × Nat)}
  {first : Memory} {cost : Nat} {msg : List UInt8} {s : State}

/-- PutUint32 checks its arguments. -/
theorem enter (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (btcdRV64PutUint32Base, btcdRV64PutUint32))
    (run : Runs btcdRV64PutUint32Base (S.sp + word 8) S.g s) (back : s.regs 1 = link)
    (receiver : s.regs 10 ≠ 0) (len : s.regs 12 = 4) :
    CheckedArrives p s fun u => Runs (btcdRV64PutUint32Base + 58) S.sp S.g u ∧
      u.regs 11 = s.regs 11 ∧ u.regs 14 = s.regs 14 ∧
      Held p H layout S s.mem [(0, 8, link)] u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 8 8 back
  rv_step text run []
  wire_lose code k text 24 8
  rv_step text run []
  rw [ite_eq_right (by simpa using receiver)]
  rv_step text run [len]
  rw [ite_eq_right (by decide)]
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, rfl, rfl, k⟩

/-- PutUint64 checks its arguments. -/
theorem enter64 (h : Held p H layout S s.mem [] s.mem)
    (code : Linked p S.I S.start (btcdRV64PutUint64Base, btcdRV64PutUint64))
    (run : Runs btcdRV64PutUint64Base (S.sp + word 8) S.g s) (back : s.regs 1 = link)
    (receiver : s.regs 10 ≠ 0) (len : s.regs 12 = 8) :
    CheckedArrives p s fun u => Runs (btcdRV64PutUint64Base + 56) S.sp S.g u ∧
      u.regs 11 = s.regs 11 ∧ u.regs 14 = s.regs 14 ∧
      Held p H layout S s.mem [(0, 8, link)] u.mem := by
  have ex := code.1
  have k := h
  have text := k.now code
  dsimp only at text ex
  refine from_pc run.pc ?_
  wire_open code k text run 8 8 back
  rv_step text run []
  wire_lose code k text 24 8
  rv_step text run []
  rw [ite_eq_right (by simpa using receiver)]
  rv_step text run [len]
  rw [ite_eq_right (by decide)]
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, rfl, rfl, k⟩

/-- `put_byte code k text stored v i` continues after the store of the byte `i`
of the word `v`. -/
local macro "put_byte " code:ident k:ident text:ident stored:ident v:ident i:num : tactic =>
  `(tactic| (
    refine Stand.fill $k $code (by assumption) $stored
      (UInt8.ofBitVec ((BitVec.ushiftRight $v (8 * $i)).truncate 8)) (by dsimp only; bv_decide)
      (by simp [word]) (by simp) (by decide) fun _ $k $text $stored => ?_))

/-- PutUint32 stores the bytes and returns. -/
theorem store (h : Stand p H layout S os link first [(0, 8, link)] cost msg s.mem)
    (code : Linked p S.I S.start (btcdRV64PutUint32Base, btcdRV64PutUint32))
    (even : link &&& ~~~1 = link) (run : Runs (btcdRV64PutUint32Base + 58) S.sp S.g s)
    (own : (s.regs 11, 4) ∈ os) (value : (s.regs 14).setWidth 32 = v.setWidth 32) :
    CheckedArrives p s fun u => Runs link (S.sp + word 8) S.g u ∧
      Stored (s.regs 11) ((List.range 4).map fun i =>
        UInt8.ofBitVec ((v >>> (8 * i)).truncate 8)) u.mem ∧
      Stand p H layout S os link first [(0, 8, link)] cost msg u.mem := by
  have ex := code.1
  have k := h
  have text := k.held.now code
  have stored := X86.Wire.stored_nil (buf := s.regs 11) (m := s.mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  put_byte code k text stored v 0
  rv_step text run []
  put_byte code k text stored v 1
  rv_step text run []
  put_byte code k text stored v 2
  rv_step text run []
  put_byte code k text stored v 3
  have ⟨back, read⟩ := k.held.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, stored, k⟩

/-- PutUint64 stores the bytes and returns. -/
theorem store64 (h : Stand p H layout S os link first [(0, 8, link)] cost msg s.mem)
    (code : Linked p S.I S.start (btcdRV64PutUint64Base, btcdRV64PutUint64))
    (even : link &&& ~~~1 = link) (run : Runs (btcdRV64PutUint64Base + 56) S.sp S.g s)
    (own : (s.regs 11, 8) ∈ os) (value : s.regs 14 = v) :
    CheckedArrives p s fun u => Runs link (S.sp + word 8) S.g u ∧
      Stored (s.regs 11) ((List.range 8).map fun i =>
        UInt8.ofBitVec ((v >>> (8 * i)).truncate 8)) u.mem ∧
      Stand p H layout S os link first [(0, 8, link)] cost msg u.mem := by
  have ex := code.1
  have k := h
  have text := k.held.now code
  have stored := X86.Wire.stored_nil (buf := s.regs 11) (m := s.mem)
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run []
  put_byte code k text stored v 0
  rv_step text run []
  put_byte code k text stored v 1
  rv_step text run []
  put_byte code k text stored v 2
  rv_step text run []
  put_byte code k text stored v 3
  rv_step text run []
  put_byte code k text stored v 4
  rv_step text run []
  put_byte code k text stored v 5
  rv_step text run []
  put_byte code k text stored v 6
  rv_step text run []
  put_byte code k text stored v 7
  have ⟨back, read⟩ := k.held.kept.saved (link := link) (by field_mem)
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, stored, k⟩

end Put

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Spot} {n : Integer} {b v : Word}
  {msg : List UInt8} {s : State}

/-- Every run of the method for one of the integers stores its bytes and returns. -/
theorem put_run (line : Line p H S 24 msg s.mem) (run : Runs (Integer.put n).1 S.sp S.g s)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (code : Linked p S.I S.start (Integer.put n))
    (deep : 8 ≤ S.depth) (own : GoOwned p H (S.area 24) S.I b n.width s.mem)
    (clear : ∀ r ∈ S.port.parts s.mem, DisjointRead b n.width r.1 r.2) (receiver : s.regs 10 ≠ 0)
    (ptr : s.regs 11 = b) (len : s.regs 12 = word n.width)
    (value : (s.regs 14).setWidth (8 * n.width) = v.setWidth (8 * n.width)) :
    Served p lib (Filled p H S 16 b (n.encode v) msg s) s := by
  have low : Line p H (S.push 8) 32 msg s.mem := line.push deep rfl (by decide)
  have mine : GoOwned p H ((S.push 8).area 32) S.I b n.width s.mem :=
    own.callee line.frame (by change 8 + (S.depth - 8) ≤ S.depth; omega)
      (show 32 ≤ 8 + 24 by decide)
  have run : Runs (Integer.put n).1 ((S.push 8).sp + word 8) (S.push 8).g s :=
    ⟨run.pc, run.stack.trans (S.pop 8), run.thread⟩
  have start {m : Memory} (k : Held p H Put.layout (S.push 8) s.mem [(0, 8, s.regs 1)] m) :
      Stand p H Put.layout (S.push 8) [(b, n.width)] (s.regs 1) s.mem [(0, 8, s.regs 1)] 0 msg m :=
    .own low k (by field_mem) (List.forall_mem_singleton.mpr mine)
      (List.forall_mem_singleton.mpr clear)
  have size : (n.encode v).length = n.width := n.encode_length v
  have done {t : State} (back : Runs (s.regs 1) ((S.push 8).sp + word 8) S.g t)
      (stored : Stored b (n.encode v) t.mem)
      (h : Stand p H Put.layout (S.push 8) [(b, n.width)] (s.regs 1) s.mem [(0, 8, s.regs 1)] 0 msg
        t.mem) : Filled p H S 16 b (n.encode v) msg s t :=
    h.filled line deep ⟨back.pc, back.stack.trans (S.pop 8).symm, back.thread⟩ stored size
  cases n
  · refine Served.block (Put.enter (S := S.push 8) low.held code run rfl receiver len)
      fun t ⟨run, t11, t14, k⟩ => ?_
    exact Served.block (Put.store (v := v) (start k) code even run (by rw [t11, ptr]; exact .head _)
      (by rw [t14]; exact value)) fun u ⟨back, stored, h⟩ => .done (done back
        (by rw [integer_bytes, ← ptr, ← t11]; exact stored) h)
  · refine Served.block (Put.enter (S := S.push 8) low.held code run rfl receiver len)
      fun t ⟨run, t11, t14, k⟩ => ?_
    exact Served.block (Put.store (v := v) (start k) code even run (by rw [t11, ptr]; exact .head _)
      (by rw [t14]; exact value)) fun u ⟨back, stored, h⟩ => .done (done back
        (by rw [integer_bytes, ← ptr, ← t11]; exact stored) h)
  refine Served.block (Put.enter64 (S := S.push 8) low.held code run rfl receiver len)
    fun t ⟨run, t11, t14, k⟩ => ?_
  exact Served.block (Put.store64 (v := v) (start k) code even run (by rw [t11, ptr]; exact .head _)
    (by rw [t14]; simpa [Wire.Integer.width] using value)) fun u ⟨back, stored, h⟩ =>
      .done (done back
      (by rw [integer_bytes, ← ptr, ← t11]; exact stored) h)

end BtcLean.Impl.ISA.RV64.Wire
