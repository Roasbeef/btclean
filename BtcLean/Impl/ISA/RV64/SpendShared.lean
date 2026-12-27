import BtcLean.Impl.ISA.RV64.OpCheckSigCloses
import BtcLean.Impl.ISA.RV64.ScriptHashShared
import BtcLean.Impl.ISA.RV64.SpendRuntime
import BtcLean.Impl.ISA.RV64.SpendWorld

/-!
  # The runtime calls around a signature check in the concrete state on RV64

  Checked claims:
  * At every state with the four objects of NewEngine in use, the memory
    around OP_CHECKSIG is as the opcode needs it.
  * When the opcode has returned, the runtime can answer the calls of the final
    stack check, and it keeps the item that the opcode has pushed.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute (base dispatchBase dropBase DropLive RejectLive)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (checkArea checkArea_place)

variable {q b x vm pair main ra g : Word} {n k room d spent : Nat} {m heap start : Memory}
  {c : OpCheckSig.Call} {bit : Bool} {s t : State}

/-- The four objects of NewEngine lie in the arena and are in use. -/
structure Held (vm pair main : Word) (room : Nat) (m : Memory) : Prop where
  /-- The engine. -/
  engineIn : Within vm 440
  /-- The pair of script slices. -/
  pairIn : Within pair 48
  /-- The main stack. -/
  itemsIn : Within main (24 * 1003)
  /-- They are in use, together with the inputs. -/
  stage : Stage (withObject (roots Live vm pair) main (24 * 1003)) room m

/-- The stack above the runtime is in use. -/
theorem stack_busy (lo : 0x10800100 ≤ b.toNat) (fits : b.toNat + n ≤ 2 ^ 64) :
    Span (Busy m) b n := by
  refine ⟨fits, fun i hi => ?_⟩
  have at_ := Pinned.place fits hi
  refine ⟨.inr ?_, fun mine => ?_⟩
  · change 0x10000100 + 8 * 0x100000 ≤ (b + BitVec.ofNat 64 i).toNat
    omega
  have := record_cells mine
  omega

/-- Records do not lie in writable memory. -/
private theorem record_apart (mine : arena.strict.records x) (lo : 0x10000100 ≤ b.toNat)
    (fits : b.toNat + n ≤ 2 ^ 64) : n ≤ (x - b).toNat := by
  have := record_cells mine
  have := x.isLt
  rw [BitVec.toNat_sub]
  omega

/-- A store above the records keeps all objects. -/
theorem Stage.stored {K : Word → Prop} (h : Stage K room m) (lo : 0x10000100 ≤ b.toNat)
    (fits : b.toNat + 8 ≤ 2 ^ 64) (v : Word) : Stage K room (storeLE 8 m b v) :=
  h.same fun _ mine => ScriptHash.byte_of_read
    ((ScriptHash.at_byte (record_apart mine lo fits)).read_store _ _)

section

variable (h : Held vm pair main room m)

include h

private theorem engine_busy : Span (Busy m) vm 440 :=
  ⟨by have := h.engineIn; unfold Within at this; omega,
    fun i hi => h.stage.busy _ (.inl (.inl (.inr ⟨i, hi, rfl⟩)))⟩

private theorem pair_busy : Span (Busy m) pair 48 :=
  ⟨by have := h.pairIn; unfold Within at this; omega,
    fun i hi => h.stage.busy _ (.inl (.inr ⟨i, hi, rfl⟩))⟩

private theorem items_busy : Span (Busy m) main (24 * 1003) :=
  ⟨by have := h.itemsIn; unfold Within at this; omega,
    fun i hi => h.stage.busy _ (.inr ⟨i, hi, rfl⟩)⟩

/-- The runtime protects all that DropN needs. -/
theorem Held.drop : DropLive Live (Busy m) old vm main where
  original x live := h.stage.busy x (.inl (.inl (.inl live)))
  link := stack_busy (by decide) (by decide)
  stack := stack_busy (by decide) (by decide)
  engine := engine_busy h
  item := ⟨by have := (items_busy h).1; omega, fun i hi => (items_busy h).2 i (by omega)⟩

/-- It protects all that the final check needs. -/
theorem Held.reject : RejectLive Live (Busy m) old vm where
  outside _ _ live _ := live.mono fun x k => h.stage.busy x (.inl (.inl (.inl k)))
  condition := stack_busy (by decide) (by decide)
  loop := stack_busy (by decide) (by decide)
  wrapper := stack_busy (by decide) (by decide)
  engine := engine_busy h

/-- The pair is protected. -/
theorem Held.pairs : Span (Busy m) pair 48 := pair_busy h

/-- So are the slots of the main stack. -/
theorem Held.slots (small : k ≤ 1003) : Span (Busy m) main (24 * k) :=
  ⟨by have := (items_busy h).1; omega, fun i hi => (items_busy h).2 i (by omega)⟩

/-- A change of the stack depth keeps the objects. -/
theorem Held.depth (v : Word) : Held vm pair main room (storeLE 8 m (vm + 296) v) := by
  have engine := h.engineIn
  have at_ : (vm + 296).toNat = vm.toNat + 296 :=
    Pinned.place (n := 440) (by unfold Within at engine; omega) (i := 296) (by decide)
  unfold Within at engine
  exact ⟨h.engineIn, h.pairIn, h.itemsIn, h.stage.stored (by omega) (by omega) v⟩

/-- The memory around the opcode. -/
theorem Held.shared :
    OpCheckSig.Shared arena.strict (checkArea old 0x10000) Live old vm pair main m := by
  have low : ((checkArea old 0x10000).sp - word (checkArea old 0x10000).depth).toNat =
    0x200effa0 := by decide
  have sp : (checkArea old 0x10000).sp.toNat = 0x200ffad0 := by decide
  have size : (checkArea old 0x10000).depth + (checkArea old 0x10000).top = 65408 := by decide
  have spared {x : Word} (busy : Busy m x) (away : x.toNat < 0x20000000 ∨ 0x200fff20 ≤ x.toNat) :
      (checkArea old 0x10000).Spared arena.strict m x := by
    have := x.isLt
    refine ⟨?_, busy.1, busy.2, ?_⟩
    · unfold StackArea.Off
      rw [size, BitVec.toNat_sub, low]
      omega
    · rw [sp]
      change x.toNat < 0x20000000 ∨ _
      omega
  have object {b : Word} {n : Nat} (inside : Within b n) (busy : Span (Busy m) b n) :
      Span ((checkArea old 0x10000).Spared arena.strict m) b n :=
    ⟨busy.1, fun i hi => spared (busy.2 i hi) (.inl (by
      rw [Pinned.place busy.1 hi]
      unfold Within at inside
      omega))⟩
  exact {
    place := checkArea_place old 0x10000
    used := {
      area := ⟨by decide, fun i hi =>
        have busy := (stack_busy (m := m) (b := (checkArea old 0x10000).sp) (n := 1104)
          (by decide) (by decide)).2 i hi
        ⟨busy.1, busy.2, .inr (by
          rw [Pinned.place (n := 1104) (by decide) hi]
          exact Nat.le_add_right _ _)⟩⟩
      whole := fun x lo _ => .inr (le_trans (by decide) lo) }
    frames := (stack_busy (by decide) (by decide)).mono fun _ k => k.1
    upper := ⟨by decide, fun i hi => spared
      ((stack_busy (m := m) (b := dispatchBase old + 104) (n := 368) (by decide)
        (by decide)).2 i hi) (.inr (by
          rw [Pinned.place (n := 368) (by decide) hi]
          exact Nat.le_add_right_of_le (by decide)))⟩
    live := fun b n live away => by
      have each := outer_input live away
      refine ⟨each.1, fun i hi => spared (h.stage.busy _ (.inl (.inl (.inl (live.2 i hi))))) ?_⟩
      rcases each.2 i hi with ⟨low, -⟩ | high <;> omega
    engine := object h.engineIn (engine_busy h)
    pair := object h.pairIn (pair_busy h)
    items := object h.itemsIn (items_busy h) }

end

private theorem slot_place (inside : Within main (24 * 1003)) (small : d < 1003) :
    (StackPush.slot main d).toNat = main.toNat + 24 * d :=
  Pinned.place (n := 24 * 1003) (by unfold Within at inside; omega) (by omega)

/-- A push keeps all objects. -/
theorem Stage.push {K : Word → Prop} (h : Stage K room m) (engine : Within vm 440)
    (items : Within main (24 * 1003)) (small : d < 1003) (ptr len cap : Word) :
    Stage K room (StackPush.write m vm main d ptr len cap) := by
  have slot := slot_place items small
  unfold Within at engine items
  have depth : (vm + 296).toNat = vm.toNat + 296 :=
    Pinned.place (n := 440) (by omega) (i := 296) (by decide)
  have field {k : Nat} (lt : k < 24) :
      (StackPush.slot main d + BitVec.ofNat 64 k).toNat = main.toNat + 24 * d + k := by
    rw [Pinned.place (n := 24) (by omega) lt, slot]
  have zero := field (k := 0) (by decide)
  have eight := field (k := 8) (by decide)
  have sixteen := field (k := 16) (by decide)
  refine (((h.stored ?_ ?_ _).stored ?_ ?_ _).stored ?_ ?_ _).stored ?_ ?_ _ <;>
    simp only [BitVec.ofNat_eq_ofNat] at * <;> omega

/-- The steps of a routine keep all objects. -/
theorem Stage.grown {K : Word → Prop} (h : Stage K room m)
    (grown : arena.strict.Grown spent m heap) : Stage K (room - spent) heap :=
  ⟨fun x k => grown.live x (h.live x k), h.user, by
    have := grown.room
    have := h.room
    omega⟩

/-- When the opcode has returned, the runtime can answer the calls of the final
stack check. -/
theorem Held.closes (h : Held c.vm pair main room m) (small : d < 1003)
    (left : spent + 688 ≤ room) (same : t.mem = s.mem)
    (pushed : OpCheckSig.Pushed access arena.strict (checkArea old 0x10000) c main d bit spent
      (storeLE 8 m (c.vm + 296) (word d)) s) :
    OpCheckSig.Closes access Live respond start old c.vm main ra g d t := by
  obtain ⟨heap, ptr, step, eq, made⟩ := pushed.pushed
  have engine := h.engineIn
  have items := h.itemsIn
  have depth : (c.vm + 296).toNat = c.vm.toNat + 296 :=
    Pinned.place (n := 440) (by unfold Within at engine; omega) (i := 296) (by decide)
  have first := (h.stage.stored (b := c.vm + 296) (by unfold Within at engine; omega)
    (by unfold Within at engine; omega) (word d)).grown step.grown
  have stage := first.push engine items small ptr (word bit.toNat) (word bit.toNat)
  rw [← eq, ← same] at stage
  have now : Held c.vm pair main (room - spent) t.mem := ⟨engine, h.pairIn, items, stage⟩
  have slice : NewEngine.SliceAt t.mem (StackPush.slot main d) ptr (word bit.toNat)
      (word bit.toNat) := by
    rw [same, eq]
    simp (disch := decide) only [StackPush.write, NewEngine.SliceAt, DisjointRead.read_field,
      Scan.read_eight]
    trivial
  have base : readLE t.mem (StackPush.slot main d + 0) 8 = ptr := by simpa using slice.1
  have size : readLE t.mem (StackPush.slot main d + 8) 8 = word bit.toNat := slice.2.1
  have item : Span (Busy t.mem) ptr (word bit.toNat).toNat := by
    cases bit with
    | false => exact ⟨by have := ptr.isLt; change ptr.toNat + 0 ≤ _; omega,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | true =>
      obtain ⟨-, -, free, live⟩ := made
      have new : Stage (· = ptr) 0 heap :=
        ⟨fun x eq => eq ▸ live, fun x eq mine => free (arena.strict.self _ _ (eq ▸ mine)),
          Nat.zero_le _⟩
      have new := new.push engine items small ptr (word 1) (word 1)
      rw [show word 1 = word true.toNat from rfl, ← eq, ← same] at new
      refine ⟨by have := ptr.isLt; change ptr.toNat + 1 ≤ _; omega, fun j hj => ?_⟩
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact new.busy _ (BitVec.add_zero ptr)
  refine ⟨Busy t.mem, now.drop, ⟨by rw [base, size]; exact item, ?_⟩,
    box_runtime (busy_stage now.stage.room) (by omega), fun prior u via _ _ _ => ?_⟩
  · have slot := slot_place items small
    exact ⟨by unfold Within at items; omega, fun i hi => by
      have := (items_busy now).2 (24 * d + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this⟩
  have last : Held c.vm pair main (room - spent - 344) u.mem :=
    ⟨engine, h.pairIn, items, box_stage now.stage (by omega) via⟩
  exact ⟨Busy u.mem, last.reject, box_runtime (busy_stage last.stage.room) (by omega)⟩

end BtcLean.Impl.ISA.RV64.Example
