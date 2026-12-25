import BtcLean.Impl.ISA.RV64.KeyPathFill

/-!
  # The engine during a key spend on x86-64

  verifyWitnessProgram reads many fields of the engine but stores to one of
  them only, the pointer to the Taproot data. The caller may use other fields
  as inputs of its own proof. Therefore the premises on the engine ask only
  that no input lies in this one word.

  Checked claims:
  * These premises survive the steps of the function and a call.
  * The stores of the function spare the inputs, the lower fields of the
    engine and the frame.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide written)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at `vm`, as the function needs it. -/
structure Seat (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (vm : Word)
    (m : Memory) : Prop where
  /-- It can be read. -/
  read : Span p.readable vm 440
  /-- It can be written. -/
  write : Span p.writable vm 440
  /-- A runtime call leaves it alone. -/
  safe : Span (H.Safe a.sp m) vm 440
  /-- It lies outside the stack area. -/
  off : Span a.Off vm 440
  /-- The word for the Taproot data holds no input. -/
  apart : ∀ x, I x → 8 ≤ (x - (vm + 424#64)).toNat

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I J : Word → Prop} {m heap start : Memory}
  {sp g vm o b : Word} {cost d k l top : Nat}

namespace Seat

/-- The word for the Taproot data. -/
theorem slot (h : Seat p H a I vm m) : GoOwned p H a I (vm + 424#64) 8 m where
  read := h.read.field 424 8 (by decide)
  write := h.write.field 424 8 (by decide)
  safe := h.safe.field 424 8 (by decide)
  off := h.off.field 424 8 (by decide)
  apart := h.apart

/-- The engine after some steps. -/
theorem after (h : Seat p H a I vm m) (e : H.Grown cost m heap) : Seat p H a I vm heap :=
  { h with safe := h.safe.mono fun _ s => s.grown e }

/-- The engine as seen by a callee. -/
theorem callee (h : Seat p H a I vm m) (f : GoFrame p H a g J start m) (deep : k + d ≤ a.depth)
    (fits : top ≤ k + a.top) : Seat p H (a.callee k d top) I vm m :=
  { h with
    safe := h.safe.mono fun _ s => f.held.safe s (by omega)
    off := h.off.mono fun _ s => f.held.off_callee s deep fits }

/-- The engine is an input of the calls that do not change it. -/
theorem fix (h : Seat p H a I vm m) (f : GoFrame p H a g I m m) :
    GoFrame p H a g (fun x => I x ∨ Inner vm 440 x) m m := by
  have back (x : Word) : vm + word (x - vm).toNat = x := by
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact f.protect (fun x mem => back x ▸ h.off.2 _ mem) fun x mem => back x ▸ h.safe.2 _ mem

/-- A fresh allocation misses the engine. -/
theorem miss (h : Seat p H a I vm m) (free : ∀ i, i < l → ¬H.live m (b + word i)) :
    DisjointRead b l vm 440 := GoHeap.free_apart free (h.safe.mono fun _ s => s.live)

end Seat

/-- An input keeps its value. -/
theorem clearInput (seat : Seat p H ⟨sp, d, 424⟩ I vm m) (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m)
    (span : Span I b k) : Clear (written vm o) b k := by
  intro q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact fun i hi => new.apart _ (span.2 i hi)
  exact fun i hi => seat.apart _ (span.2 i hi)

/-- An input or a lower field of the engine keeps its value. -/
theorem clearWide (seat : Seat p H ⟨sp, d, 424⟩ I vm m) (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m)
    (apart : DisjointRead o 72 vm 440) (span : Span (Wide I vm) b k) :
    Clear (written vm o) b k := by
  intro q mem i hi
  rcases span.2 i hi with one | one
  · have h := clearInput seat new (b := b + word i) (k := 1)
      ⟨by have := (b + word i).isLt; omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using one⟩ q mem 0 (by decide)
    simpa using h
  have back : b + word i = vm + word (b + word i - vm).toNat := by
    rw [word, word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm vm,
      BitVec.sub_add_cancel]
  change (b + word i - vm).toNat < 424 at one
  change q.2 ≤ (b + word i - q.1).toNat
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · rw [back]
    exact apart _ (by omega)
  dsimp only
  generalize b + word i = x at one ⊢
  clear back span seat new
  bv_omega

/-- A word of the frame keeps its value. -/
theorem clearSlot (f : GoFrame p H ⟨sp, d, 424⟩ g I m m) (seat : Seat p H ⟨sp, d, 424⟩ I vm m)
    (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m) {off : Nat} (fits : off + k ≤ 424) :
    Clear (written vm o) (sp + word off) k := by
  intro q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (new.frame f fits).flip
  exact (seat.slot.frame f fits).flip

end BtcLean.Impl.ISA.X86.WitnessKeyPath
