import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.PieceCopy

/-!
  # What an opcode of btcd leaves alone

  The proof of an opcode carries a set of inputs, and it shows that no step
  changes them. The loop asks for more: every byte that the runtime cannot
  reclaim must keep its value, except for the stack area and the cells of the
  opcode. The largest set of inputs gives exactly that.

  Checked claims:
  * All these bytes can be inputs of the opcode.
  * If they keep their values, then the change meets the bound of the loop.
  * The engine without the two counters belongs to them, and so do the rows of
    the main stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState)

/-- The bytes that a runtime call leaves alone, without the stack area and
without the listed ranges. -/
def Spared (H : GoHeap) (a : StackArea) (rs : List (Word × Nat)) (m : Memory) (x : Word) : Prop :=
  H.Safe a.sp m x ∧ a.Off x ∧ Outside rs x

/-- The depth of the main stack and the number of counted opcodes. -/
def counters (vm : Word) : List (Word × Nat) := [(vm + 296, 8), (vm + 376, 8)]

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds : Word} {I : Word → Prop}
  {ctx : Context} {pl : Place} {room cost off n : Nat} {st : ExecState} {m heap : Memory}
  {rs : List (Word × Nat)}

/-- The inputs of the loop belong to the larger set. -/
theorem spared_input (f : GoFrame p H a g I m m) (out : ∀ x, I x → Outside rs x) :
    ∀ x, I x → Spared H a rs m x := fun x mem => ⟨f.safe x mem, f.off x mem, out x mem⟩

/-- All these bytes as inputs. -/
theorem spared_frame (f : GoFrame p H a g I m m) (out : ∀ x, I x → Outside rs x) :
    GoFrame p H a g (Spared H a rs m) m m :=
  { f with
    guard := ⟨f.guard.1, f.guard.2.1, f.guard.2.2.mono (spared_input f out)⟩
    off := fun _ mem => mem.2.1
    same := fun _ _ => rfl
    safe := fun _ mem => mem.1 }

/-- If these bytes and the return address keep their values, then the opcode has
changed only its argument slots, the listed ranges and free heap memory. -/
theorem spared_spent (held : StackArea.Held p H a) (top : a.top = 48)
    (same : ∀ x, Spared H a rs m x → heap x = m x)
    (link : readLE heap a.sp 8 = readLE m a.sp 8) (grown : H.Grown cost m heap) :
    GoSpent H a.sp (slots a.sp :: rs) cost m heap := by
  refine ⟨grown, fun x safe away => ?_⟩
  have rest : Outside rs x := fun r mem => away r (.tail _ mem)
  by_cases off : a.Off x
  · exact same x ⟨safe, off, rest⟩
  have low := held.deep
  have span := (held.base held.write).1
  have place := x.isLt
  have slot := away _ (.head _)
  have near : (x - a.sp).toNat < 8 := by
    unfold StackArea.Off at off
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega)] at off
    dsimp only [slots] at slot
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at slot
    rw [BitVec.toNat_sub]
    rcases safe.high with small | big <;> omega
  have place : x = a.sp + word (x - a.sp).toNat := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [place, ← readLE_byte heap a.sp (w := 8) le_rfl near,
    ← readLE_byte m a.sp (w := 8) le_rfl near, link]

/-- A property of all parts of the engine is a property of the engine. -/
theorem Holds.whole (h : Holds p H a I ctx pl conds room st m) {P : Word → Prop}
    (inputs : ∀ x, I x → P x)
    (owned : ∀ r ∈ openWords pl.vm, Span P r.1 r.2)
    (still : ∀ r ∈ stillWords pl.vm, Span P r.1 r.2) : Span P pl.vm 440 := by
  refine ⟨h.engine.read.1, fun i lt => ?_⟩
  have part (o k : Nat) (span : Span P (pl.vm + word o) k) (low : o ≤ i) (high : i < o + k) :
      P (pl.vm + BitVec.ofNat 64 i) := by
    have := span.2 (i - o) (by omega)
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' low] at this
  have fixed (r : Word × Nat) (mem : r ∈ fixedWords pl.vm) : Span P r.1 r.2 :=
    (h.engine.fixed r mem).mono inputs
  by_cases i < 128
  · exact part 0 128 (by simpa [word] using fixed (pl.vm, 128) (by simp [fixedWords]))
      (by omega) (by omega)
  by_cases i < 168
  · exact part 128 40 (still (pl.vm + 128, 40) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 176
  · exact part 168 8 (owned (pl.vm + 168, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 288
  · exact part 176 112 (still (pl.vm + 176, 112) (by simp [stillWords])) (by omega) (by omega)
  by_cases i < 296
  · exact part 288 8 (fixed (pl.vm + 288, 8) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 304
  · exact part 296 8 (owned (pl.vm + 296, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 328
  · exact part 304 24 (fixed (pl.vm + 304, 24) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 336
  · exact part 328 8 (owned (pl.vm + 328, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 352
  · exact part 336 16 (fixed (pl.vm + 336, 16) (by simp [fixedWords])) (by omega) (by omega)
  by_cases i < 376
  · exact part 352 24 (owned (pl.vm + 352, 24) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 384
  · exact part 376 8 (owned (pl.vm + 376, 8) (by simp [openWords])) (by omega) (by omega)
  by_cases i < 432
  · exact part 384 48 (still (pl.vm + 384, 48) (by simp [stillWords])) (by omega) (by omega)
  exact part 432 8 (fixed (pl.vm + 432, 8) (by simp [fixedWords])) (by omega) (by omega)

/-- An open word of the engine is a cell. -/
private theorem open_cell {version : BtcLean.Script.SigVersion} {r : Word × Nat}
    (mem : r ∈ openWords pl.vm) : r ∈ cells pl conds room version :=
  List.mem_append_left _ (List.mem_append_left _ mem)

/-- The engine lies outside the stack area. -/
theorem Holds.engine_off (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m) :
    Span a.Off pl.vm 440 :=
  h.whole f.off (fun r mem => (h.owned r (open_cell mem)).off) fun r mem => (h.still r mem).off

/-- A runtime call leaves the engine alone. -/
theorem Holds.engine_safe (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m) :
    Span (H.Safe a.sp m) pl.vm 440 :=
  h.whole f.safe (fun r mem => (h.owned r (open_cell mem)).safe) fun r mem => (h.still r mem).safe

/-- The rest of the engine belongs to the larger set of inputs. -/
theorem Holds.engine_spared (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I m m) (fits : off + n ≤ 440)
    (apart : off + n ≤ 296 ∨ 304 ≤ off ∧ off + n ≤ 376 ∨ 384 ≤ off) :
    Span (Spared H a (counters pl.vm) m) (pl.vm + word off) n := by
  have safe := (h.engine_safe f).field off n fits
  have away := (h.engine_off f).field off n fits
  refine ⟨safe.1, fun i lt => ⟨safe.2 i lt, away.2 i lt, fun r mem => ?_⟩⟩
  have one : DisjointRead (pl.vm + BitVec.ofNat 64 296) 8 (pl.vm + BitVec.ofNat 64 off) n :=
    Segwit.gap_disjoint (by omega) (by omega) (by omega)
  have two : DisjointRead (pl.vm + BitVec.ofNat 64 376) 8 (pl.vm + BitVec.ofNat 64 off) n :=
    Segwit.gap_disjoint (by omega) (by omega) (by omega)
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact one i lt
  exact two i lt

/-- The rows of the main stack lie outside the engine. -/
theorem Holds.rows_engine (h : Holds p H a I ctx pl conds room st m) :
    DisjointRead pl.main (24 * 1003) pl.vm 440 := by
  have own := h.owned (pl.main, 24 * 1003) (List.mem_of_getElem? (i := 5) rfl)
  refine (h.whole (P := fun x => 24 * 1003 ≤ (x - pl.main).toNat) own.apart (fun r mem => ?_)
    fun r mem => ⟨(h.still r mem).read.1, ?_⟩).2
  · obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
    have lt5 : i < 5 := lt
    have at_ : (cells pl conds room ctx.sigVersion)[i]? = some r := by
      rw [cells, List.append_assoc, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, eq]
    obtain ⟨lt1, eq1⟩ := List.getElem?_eq_some_iff.mp at_
    have := h.cell_apart (i := 5) (k := i) (by simp [cells, openWords]) lt1 (by omega)
    rw [eq1] at this
    exact ⟨(h.owned r (open_cell mem)).read.1, this.reads⟩
  exact (h.clear r mem (pl.main, 24 * 1003) (List.mem_of_getElem? (i := 5) rfl)).symm.reads

/-- The rows of the main stack belong to it too. -/
theorem Holds.rows_spared (h : Holds p H a I ctx pl conds room st m) :
    Span (Spared H a (counters pl.vm) m) pl.main (24 * 1003) := by
  have own := h.owned (pl.main, 24 * 1003) (List.mem_of_getElem? (i := 5) rfl)
  have clear (i : Nat) (lt : i < (cells pl conds room ctx.sigVersion).length) (ne : i ≠ 5) :=
    h.cell_apart (i := i) (k := 5) lt (by simp [cells, openWords]) ne
  refine ⟨own.read.1, fun i lt => ⟨own.safe.2 i lt, own.off.2 i lt, fun r mem => ?_⟩⟩
  simp only [counters, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (clear 1 (by simp [cells, openWords]) (by decide)).reads i lt
  exact (clear 4 (by simp [cells, openWords]) (by decide)).reads i lt

end BtcLean.Impl.ISA.Loop
