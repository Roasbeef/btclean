import BtcLean.Impl.ISA.RV64.CoreDeleteAppend
import BtcLean.Impl.ISA.RV64.CoreDeleteGrow
import BtcLean.Impl.ISA.RV64.CoreDeleteTailCopy

/-!
  # Keeping the rest of the script on RV64

  Checked claims:
  * After a match the bytes that the scan did not read are appended to the
    result in all four cases: inline or in a block, with or without a
    request.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {sp cell back script data src cur : Word}
  {mine news : List (Word × Nat)} {k cap total steps found : Nat} {g : Nat → Word} {u : State}
  {post : State → Prop} {out new : List UInt8}

/-- The complete result, before it replaces the script. -/
def Tailed (H : Heap (Data p)) (S : Word × Nat) (base start : Memory) (mine : List (Word × Nat))
    (k : Nat) (g : Nat → Word) (sp cell back script cur : Word) (found : Nat)
    (bytes : List UInt8) (v : State) : Prop :=
  ∃ d c news steps, v.pc = delete + 624 ∧ v.regs 2 = sp ∧ v.regs 19 = word found ∧
    v.regs 24 = script ∧ v.regs 3 = g 3 ∧ v.regs 4 = g 4 ∧
    v.regs 18 = word (sizeField c bytes.length) ∧
    DeleteMemory H S base start mine news (k + steps) g sp cell back cur d c bytes v.mem

/-- The empty shift and the copy after it. -/
private theorem tailLand (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + steps) g sp cell back cur data cap out u.mem)
    (call : TailCall g sp script src (data + word out.length) found new.length u)
    (fits : ScriptFits cap (out.length + new.length)) (bound : out.length < 2 ^ 29)
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp cell back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  refine slide ses frame (by decide) call.call (by decide) h.frame.work h.frame.trail
    (deleteScratch sp) call.zero fun v site keep _ _ _ => ?_
  have keep : Changes (spots sp [(18446744073709547520#64, 4096)]) u.mem v.mem := keep
  have mem := h.stores frame keep (by decide) (by decide) (by decide)
  have waits := call.waits.call (site.top.trans call.waits.top.symm) site.kept
  have place := (site.kept 20 (by simp [saved])).trans call.place
  have few := kept.small
  have small : sizeField cap out.length + new.length < 2 ^ 31 := by
    unfold sizeField
    split <;> omega
  have size : sizeField cap out.length + new.length = sizeField cap (out ++ new).length := by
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
  obtain ⟨t, path, pc, r18, r9, same, count⟩ := tailCount code room waits place field small
  have s2 := (same 2 (by simp)).trans top
  have s19 := (same 19 (by simp)).trans waits.found
  have s24 := (same 24 (by simp)).trans waits.script
  have s3 := (same 3 (by simp)).trans waits.global
  have s4 := (same 4 (by simp)).trans waits.thread
  by_cases none : new.length = 0
  · rw [ite_eq_left none] at pc
    refine .code path (next t ⟨data, cap, news, steps, pc, s2, s19, s24, s3, s4,
      by rw [r18, size], ?_⟩)
    exact mem.append frame fits small ready kept.frame count (by rw [none]; exact .start)
  rw [ite_eq_right none] at pc
  have code2 := Linked.trace code path
  have field2 : readLE t.mem (sp + 100#64) 4 =
      word (sizeField cap out.length + new.length) := by
    rw [count, X86.StackReads.four, X86.Counts.low (by omega)]
  obtain ⟨pc2, r2, m2⟩ := t
  dsimp only at *
  subst pc
  obtain ⟨w, path2, pc, copied, size2, same2⟩ := tailLoop code2 room s2
    ((same 8 (by simp)).trans waits.first) ((same 20 (by simp)).trans place)
    (r9 (by omega)) (by omega) (by omega) ready.read ready.write ready.apart.reads
    ready.gap.reads field2 small
  exact .code (path.trans path2) (next w ⟨data, cap, news, steps, pc,
    (same2 2 (by simp)).trans s2, (same2 19 (by simp)).trans s19, (same2 24 (by simp)).trans s24,
    (same2 3 (by simp)).trans s3, (same2 4 (by simp)).trans s4, by rw [size2, size],
    mem.append frame fits small ready kept.frame count copied⟩)

/-- The unread rest is appended to the new script. -/
theorem deleteRest (ses : Session p H lib S base cell) (frame : StackFrame S 4096 224 sp)
    (h : DeleteMemory H S base start mine news (k + steps) g sp cell back cur data cap out u.mem)
    (left : GrowthLeft total cap steps) (fit : out.length + new.length ≤ total)
    (limit : slack total ≤ heapLimit) (pc : u.pc = delete + 536)
    (waits : TailWaits g u.regs sp script src found new.length)
    (some : 0 < found) (few : found < 2 ^ 31)
    (size : u.regs 22 = word (sizeField cap out.length))
    (kept : DeleteKept H S start mine sp src new)
    (next : ∀ v, Tailed H S base start mine k g sp cell back script cur found (out ++ new) v →
      Served p lib post v) : Served p lib post u := by
  have room := frame.room ses
  have code := ses.code h.frame.work
  have lim : heapLimit = 32768 := rfl
  have most : total ≤ 32768 := by unfold slack at limit; omega
  have all : slack (out.length + new.length) ≤ heapLimit := by unfold slack at limit ⊢; omega
  have big : slack (out.length + new.length) < 2 ^ 30 := by omega
  have grown : ScriptFits (slack (out.length + new.length)) (out.length + new.length) ∨
      out.length + new.length ≤ 28 := by unfold ScriptFits slack; omega
  obtain ⟨pc0, r, m⟩ := u
  dsimp only at *
  subst pc
  rcases h.object.form with ⟨short, rfl, rfl, -⟩ | ⟨some_, block⟩
  · rw [sizeField, ite_eq_left rfl] at size
    obtain ⟨t, path, ⟨fits, call, rfl⟩ | ⟨full, call, waits, r22, r21, count, rfl⟩⟩ :=
      tailInline code waits size some few short (by omega)
    · exact .code path (tailLand ses frame h call (.inl ⟨rfl, fits⟩) (by omega) kept next)
    obtain ⟨rest, rfl⟩ := left.some (by omega)
    refine .code path (DeleteMemory.first (k := k + rest) (site2 := delete + 1034)
      (Q := fun a z => TailCall g sp script src (a + word out.length) found new.length z) ses
      frame h call (by decide) (by decide) count (by unfold slack; omega) all
      (fun v site nonzero _ code => ?_) fun a z call mem =>
        tailLand ses frame mem call (by rcases grown with h | h <;>
          first | exact h | omega) (by omega) kept next)
    obtain ⟨pcv, rv, mv⟩ := v
    obtain ⟨rfl, top, same⟩ := site
    dsimp only at *
    obtain ⟨t2, path2, call2, waits2, s22, s20, s25, s21, dst, src2, many, mem2⟩ :=
      tailFirst code (waits.call (top.trans waits.top.symm) same)
        ((same 22 (by simp [saved])).trans r22) rfl nonzero short
    refine ⟨t2, path2, call2, dst, src2, many, mem2 ▸ .refl, fun w site _ code2 => ?_⟩
    obtain ⟨pcw, rw_, mw⟩ := w
    obtain ⟨rfl, top2, same2⟩ := site
    dsimp only at *
    exact tailMoved code2 room (waits2.call (top2.trans waits2.top.symm) same2)
      ((same2 22 (by simp [saved])).trans s22) ((same2 20 (by simp [saved])).trans s20)
      ((same2 25 (by simp [saved])).trans s25)
      ((same2 21 (by simp [saved])).trans (s21.trans ((same 21 (by simp [saved])).trans r21)))
      short
  · have none : cap ≠ 0 := by omega
    rw [sizeField, ite_eq_right none] at size
    have cap80 := block.room
    rw [BitVec.add_assoc] at cap80
    obtain ⟨t, path, ⟨fits, call, rfl⟩ | ⟨full, call, waits, r22, r21, ptr, count, rfl⟩⟩ :=
      tailBlock code room waits size some few block.ptr cap80 block.small (by omega) (by omega)
        some_
    · exact .code path (tailLand ses frame h call (.inr ⟨some_, fits⟩) (by omega) kept next)
    obtain ⟨rest, rfl⟩ := left.some (by omega)
    refine .code path (DeleteMemory.larger (k := k + rest)
      (Q := fun a z => TailCall g sp script src (a + word out.length) found new.length z) ses
      frame h some_ call (by decide) ptr count (by unfold slack; omega) all
      (by unfold slack; omega) (fun v site nonzero _ code => ?_) fun a z call mem =>
        tailLand ses frame mem call (by rcases grown with h | h <;>
          first | exact h | omega) (by omega) kept next)
    obtain ⟨pcv, rv, mv⟩ := v
    obtain ⟨rfl, top, same⟩ := site
    dsimp only at *
    exact tailNext code room (waits.call (top.trans waits.top.symm) same) rfl nonzero
      ((same 22 (by simp [saved])).trans r22) ((same 21 (by simp [saved])).trans r21)

end BtcLean.Impl.ISA.RV64.CoreSpend
