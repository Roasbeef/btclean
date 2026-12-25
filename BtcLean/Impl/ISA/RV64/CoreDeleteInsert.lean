import BtcLean.Impl.ISA.RV64.CoreDeleteAppend
import BtcLean.Impl.ISA.RV64.CoreDeleteCopy
import BtcLean.Impl.ISA.RV64.CoreDeleteGrow

/-!
  # Keeping an opcode in FindAndDelete on RV64

  Checked claims:
  * The opcode is appended to the new script in all four cases: inline or
    in a block, with or without a request.
  * The registers of the scan survive.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {sp cell back script pattern last data src cur : Word}
  {mine news : List (Word × Nat)} {k cap total steps found : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {out new : List UInt8}

/-- The registers survive a call. -/
theorem PieceWaits.call {r t : Nat → Word} {n : Nat}
    (h : PieceWaits g r sp script pattern last src found n) (top : t 2 = r 2)
    (kept : ∀ j ∈ saved, t j = r j) : PieceWaits g t sp script pattern last src found n :=
  ⟨h.live.call top kept, (kept 8 (by simp [saved])).trans h.first,
    (kept 27 (by simp [saved])).trans h.cur⟩

/-- The scan after an opcode was kept. -/
def Appended (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine : List (Word × Nat)) (k total : Nat) (g : Nat → Word)
    (sp cell back script pattern last cur : Word) (found : Nat) (out : List UInt8) (v : State) :
    Prop :=
  ∃ d c news steps, v.pc = delete + 198 ∧ DeleteLive g v.regs sp script pattern last found ∧
    v.regs 22 = word (sizeField c out.length) ∧ GrowthLeft total c steps ∧
    DeleteMemory H S base start mine news (k + steps) g sp cell back cur d c out v.mem

/-- The empty shift and the copy after it. -/
private theorem pieceLand (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + steps) g sp cell back cur data cap out u.mem)
    (left : GrowthLeft total cap steps)
    (call : PieceCall g sp script pattern last src (data + word out.length) found new.length u)
    (fits : ScriptFits cap (out.length + new.length)) (bound : out.length < 2 ^ 29)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g sp cell back script pattern last cur found
      (out ++ new) v → Served p lib post v) : Served p lib post u := by
  refine slide ses frame (by decide) call.call (by decide) h.frame.work h.frame.trail
    (deleteScratch sp) call.zero fun v site keep _ _ _ => ?_
  have keep : Changes (spots sp [(18446744073709547520#64, 4096)]) u.mem v.mem := keep
  have mem := h.stores frame keep (by decide) (by decide) (by decide)
  obtain ⟨waits, place, many, count⟩ := call.regs
  have regs : PieceRegs g v.regs sp script pattern last src (data + word out.length) found
      new.length := ⟨waits.call (site.top.trans waits.live.top.symm) site.kept,
    (site.kept 9 (by simp [saved])).trans place, (site.kept 18 (by simp [saved])).trans many,
    (site.kept 25 (by simp [saved])).trans count⟩
  have few := kept.small
  have small : sizeField cap out.length + new.length < 2 ^ 31 := by
    unfold sizeField
    split <;> omega
  have size : sizeField cap out.length + new.length =
      sizeField cap (out ++ new).length := by
    rw [List.length_append]
    unfold sizeField
    split <;> omega
  have field := mem.object.field
  rw [BitVec.add_assoc] at field
  have ready := mem.place ses frame fits kept
  have code := ses.code mem.frame.work
  have room := frame.room ses
  obtain ⟨pc, r, m⟩ := v
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pc, r22, r14, same, count⟩ := pieceCount code room regs field small
  have live := regs.waits.live.same fun j mem => same j (by simp at mem ⊢; omega)
  by_cases none : new.length = 0
  · rw [ite_eq_left none] at pc
    refine .code path (next t ⟨data, cap, news, steps, pc, live, by rw [r22, size], left, ?_⟩)
    exact mem.append frame fits small ready kept.frame count (by rw [none]; exact .start)
  rw [ite_eq_right none] at pc
  have code2 := Linked.trace code path
  have field2 : readLE t.mem (sp + 100#64) 4 =
      word (sizeField cap out.length + new.length) := by
    rw [count, X86.StackReads.four, X86.Counts.low (by omega)]
  obtain ⟨pc2, r2, m2⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc, copied, size2, same2⟩ := pieceLoop code2 room live.top
    ((same 8 (by simp)).trans regs.waits.first) ((same 9 (by simp)).trans regs.place)
    (r14 (by omega)) (by omega) (by omega) ready.read ready.write ready.apart.reads
    ready.gap.reads field2 small
  exact .code (path.trans path2) (next w ⟨data, cap, news, steps, pc,
    live.same fun j mem => same2 j (by simp at mem ⊢; omega), by rw [size2, size], left,
    mem.append frame fits small ready kept.frame count copied⟩)

/-- One kept token is appended to the new script. -/
theorem deleteInsert (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + steps) g sp cell back cur data cap out u.mem)
    (left : GrowthLeft total cap steps) (fit : out.length + new.length ≤ total)
    (limit : slack total ≤ heapLimit) (pc : u.pc = insertHead cap)
    (waits : PieceWaits g u.regs sp script pattern last src found new.length)
    (size : u.regs 22 = word (sizeField cap out.length)) (stop : cur = src + word new.length)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Appended H S base start mine k total g sp cell back script pattern last cur found
      (out ++ new) v → Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  have code := ses.code h.frame.work
  have lim : heapLimit = 49152 := rfl
  have most : total ≤ 32768 := by unfold slack at limit; omega
  have all : slack (out.length + new.length) ≤ heapLimit := by unfold slack at limit ⊢; omega
  have big : slack (out.length + new.length) < 2 ^ 30 := by omega
  have grown : ScriptFits (slack (out.length + new.length)) (out.length + new.length) ∨
      out.length + new.length ≤ 28 := by unfold ScriptFits slack; omega
  have iter := h.frame.iter
  obtain ⟨pc0, r, m⟩ := u
  dsimp only at *
  rcases h.object.form with ⟨short, rfl, rfl, -⟩ | ⟨some, block⟩
  · obtain rfl : pc0 = delete + 114 := pc
    rw [sizeField, ite_eq_left rfl] at size
    obtain ⟨t, path, ⟨fits, call, rfl⟩ |
      ⟨full, call, waits, r22, r18, r25, count, mem⟩⟩ :=
      pieceInline code room waits size (iter.trans stop) h.frame.args short (by omega)
    · exact .code path (pieceLand ses frame h left call (.inl ⟨rfl, fits⟩) (by omega) kept next)
    obtain ⟨rest, rfl⟩ := left.some (by omega)
    have keep : Changes (spots sp [(16, 4)]) m t.mem := by
      rw [mem]
      exact X86.StackReads.spot .refl _ (by decide)
    have wants : readLE t.mem (sp + 16#64) 4 = word (slack (out.length + new.length)) := by
      rw [mem, X86.StackReads.four, X86.Counts.low (by omega)]
    refine .code path (DeleteMemory.first (k := k + rest) (site2 := delete + 518)
      (Q := fun a z => PieceCall g sp script pattern last src (a + word out.length) found
        new.length z) ses frame (h.stores frame keep (by decide) (by decide) (by decide)) call
      (by decide) (by decide) count (by unfold slack; omega) all
      (fun v site nonzero temps code => ?_) fun a z call mem =>
        pieceLand ses frame mem (left.next (by omega)) call (by rcases grown with h | h <;>
          first | exact h | omega) (by omega) kept next)
    obtain ⟨pcv, rv, mv⟩ := v
    obtain ⟨rfl, top, same⟩ := site
    dsimp only at *
    obtain ⟨t2, path2, call2, waits2, s22, s9, s18, s25, dst, src2, many, mem2⟩ :=
      pieceFirst code room (waits.call (top.trans waits.live.top.symm) same)
        ((same 22 (by simp [saved])).trans r22) rfl nonzero
        ((temps 16 4 (by decide)).trans wants) short big
    refine ⟨t2, path2, call2, dst, src2, many, ?_, fun w site temps2 code2 => ?_⟩
    · rw [mem2]
      exact .trans (X86.StackReads.spot .refl _ (by decide))
        (X86.StackReads.spot .refl _ (by decide))
    obtain ⟨pcw, rw_, mw⟩ := w
    obtain ⟨rfl, top2, same2⟩ := site
    dsimp only at *
    have low := X86.Counts.low (n := slack (out.length + new.length)) (by omega)
    exact pieceMoved code2 room (waits2.call (top2.trans waits2.live.top.symm) same2)
      ((same2 22 (by simp [saved])).trans s22) ((same2 9 (by simp [saved])).trans s9)
      ((same2 18 (by simp [saved])).trans (s18.trans ((same 18 (by simp [saved])).trans r18)))
      ((same2 25 (by simp [saved])).trans (s25.trans ((same 25 (by simp [saved])).trans r25)))
      ((temps2 24 4 (by decide)).trans (by rw [mem2]; rv_norm [low]))
      ((temps2 16 8 (by decide)).trans (by rw [mem2]; rv_norm [low])) short big
  · have none : cap ≠ 0 := by omega
    obtain rfl : pc0 = delete + 316 := pc.trans (ite_eq_right none)
    rw [sizeField, ite_eq_right none] at size
    have cap80 := block.room
    rw [BitVec.add_assoc] at cap80
    obtain ⟨t, path, ⟨fits, call, rfl⟩ |
      ⟨full, call, waits, r22, r9, r18, r25, ptr, count, mem⟩⟩ :=
      pieceBlock code room waits size block.ptr cap80 some block.small (by omega)
        (by omega)
    · exact .code path (pieceLand ses frame h left call (.inr ⟨some, fits⟩) (by omega) kept next)
    obtain ⟨rest, rfl⟩ := left.some (by omega)
    have keep : Changes (spots sp [(16, 8)]) m t.mem := by
      rw [mem]
      exact X86.StackReads.spot .refl _ (by decide)
    have length : readLE t.mem (sp + 16#64) 8 = word out.length := by
      rw [mem, X86.StackReads.eight]
    refine .code path (DeleteMemory.larger (k := k + rest)
      (Q := fun a z => PieceCall g sp script pattern last src (a + word out.length) found
        new.length z) ses frame (h.stores frame keep (by decide) (by decide) (by decide)) some call
      (by decide) ptr count (by unfold slack; omega) all (by unfold slack; omega)
      (fun v site nonzero temps code => ?_) fun a z call mem =>
        pieceLand ses frame mem (left.next (by omega)) call (by rcases grown with h | h <;>
          first | exact h | omega) (by omega) kept next)
    obtain ⟨pcv, rv, mv⟩ := v
    obtain ⟨rfl, top, same⟩ := site
    dsimp only at *
    exact pieceNext code room (waits.call (top.trans waits.live.top.symm) same) rfl nonzero
      ((same 9 (by simp [saved])).trans r9) ((same 18 (by simp [saved])).trans r18)
      ((same 25 (by simp [saved])).trans r25) ((temps 16 8 (by decide)).trans length)

end BtcLean.Impl.ISA.RV64.CoreSpend
