import BtcLean.Impl.ISA.GoEarlier
import BtcLean.Impl.ISA.RV64.EngineBytes
import BtcLean.Impl.ISA.RV64.ReadyCall
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # NewEngine after the engine holds a witness program on RV64

  If the caller passes no cached hashes, then NewEngine calls fetchPrevOuts and
  newTxSigHashes before it returns. During this time the frame of NewEngine and
  the engine stay the same, except for a few words. This module describes such a
  state.

  Checked claims:
  * A callee that changes only its argument slots and the heap keeps the state.
  * A store to the words of the engine for the hashes and the spent outputs
    keeps the state and changes the model of the engine.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn)

/-- The part of its frame that NewEngine lets its callees change. -/
abbrev calleeArea : List (Nat × Nat) := [(8, 32)]

/-- The ranges that change until the return: the argument slots, and the words of
the engine for the cached hashes and the spent outputs. -/
abbrev lateRanges (sp vm : Word) : List (Word × Nat) := [(sp + word 8, 32), (vm + word 96, 32)]

/-- NewEngine is at `pc` with the stack pointer `sp`. The engine at
`vm` has the bytes of `model`. The memory `start` is an earlier one, and `cost`
bounds the heap that was taken since then. -/
structure Late (p : Permissions) (H : GoHeap) (sp g : Word) (D : Nat) (I : Word → Prop)
    (start : Memory) (vm : Word) (model : Memory) (pc : Word) (l : Fields) (cost : Nat)
    (s : State) : Prop where
  /-- The program counter and the frame. -/
  ready : ReadyIn 296 calleeArea p H sp g D I start s.mem pc l 0 s
  /-- The engine. -/
  own : GoOwned p H ⟨sp, D, 296⟩ I vm 440 s.mem
  /-- Its bytes. -/
  bytes : EngineBytes vm model s.mem
  /-- The changes since the earlier memory. -/
  total : GoEffect p writerAssert H sp (lateRanges sp vm) cost start s.mem

variable {p : Permissions} {H : GoHeap} {sp g vm w : Word} {D cost more n off : Nat}
  {I : Word → Prop} {start model : Memory} {a b : Word} {l l' : Fields} {s t : State}

namespace Late

/-- The model of the engine gives the bytes after an effect that spares the engine. -/
theorem spared {rs : List (Word × Nat)} {m heap : Memory} (bytes : EngineBytes vm model m)
    (own : GoOwned p H ⟨sp, D, 296⟩ I vm 440 m) (e : GoEffect p writerAssert H sp rs more m heap)
    (away : ∀ i, i < 440 → Outside rs (vm + word i)) : EngineBytes vm model heap := by
  intro x fits
  have at_ : word x.toNat = x := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have safe := own.safe.2 x.toNat fits
  change H.Safe sp m (vm + word x.toNat) at safe
  have far := away x.toNat fits
  rw [at_] at safe far
  exact (e.kept _ safe far).trans (bytes x fits)

/-- The state after a step that changes only the argument slots and the heap. -/
theorem moved (h : Late p H sp g D I start vm model a l cost s) (ret : s.regs 1 = b)
    (back : Back s t)
    (e : GoEffect p writerAssert H sp [(sp + word 8, n)] more s.mem t.mem) (small : n ≤ 32)
    (avoid : Avoid l [(8, n)] 296) : Late p H sp g D I start vm model b l (cost + more) t := by
  have frame := h.ready.locals.frame
  have next : ReadyIn 296 calleeArea p H sp g D I start s.mem b l (0 + more) t :=
    ⟨back.1.trans ret, back.2.1.trans h.ready.stack, back.2.2.trans h.ready.thread,
      h.ready.locals.step (os := []) (rs := [(8, n)]) e (fun _ no => by cases no) avoid
      (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨(8, 32), .head _, Nat.le_refl _, by dsimp only; omega⟩)
      fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        change 8 + n ≤ 296
        omega⟩
  refine ⟨next.restart, h.own.after e.grown, spared h.bytes h.own e fun i hi r mem => ?_,
    h.total.trans (e.mono fun r mem => ?_)⟩ <;> obtain rfl := List.mem_singleton.mp mem
  · exact frame.held.off_high (h.own.off.2 i hi) (by change 8 + n ≤ 296; omega)
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- The state after a store to one of the late words of the engine. -/
theorem wrote (h : Late p H sp g D I start vm model a l cost s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g)
    (same : t.mem = storeLE 8 s.mem (vm + word off) w) (low : 96 ≤ off) (high : off + 8 ≤ 128) :
    Late p H sp g D I start vm (storeLE 8 model (vm + word off) w) b l cost t := by
  have frame := h.ready.locals.frame
  have own := h.own
  have cell : GoOwned p H ⟨sp, D, 296⟩ I (vm + word 96) 32 s.mem :=
    ⟨own.read.field 96 32 (by decide), own.write.field 96 32 (by decide),
      own.safe.field 96 32 (by decide), own.off.field 96 32 (by decide), fun x mem => by
        have := own.apart x mem
        have lt := x.isLt
        rw [← BitVec.sub_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
        omega⟩
  have at' : vm + word off = vm + word 96 + word (off - 96) := by
    rw [BitVec.add_assoc]
    refine congrArg (vm + ·) ?_
    rw [word, word, word, ← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have writes : Changes [(vm + word 96, 32)] s.mem t.mem := by
    rw [same]
    exact .store (List.mem_singleton_self _) (by omega) at' _ _
  have e : GoEffect p writerAssert H sp [(vm + word 96, 32)] 0 s.mem t.mem :=
    cell.own (List.mem_singleton_self _) writes
  have total := h.total.trans (e.mono fun r mem => ⟨r, .tail _ mem, .refl r⟩)
  refine ⟨⟨at_.1, at_.2.1, at_.2.2, ?_, .refl, fun q mem => ?_, h.ready.locals.inside,
    e.cached h.ready.locals.cached⟩, own.after e.grown, ?_, total⟩
  · exact frame.after e fun x mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact cell.apart x mem
  · refine (e.read (frame.slot (h.ready.locals.inside q mem)) fun r one => ?_).trans
      (h.ready.locals.holds q mem)
    obtain rfl := List.mem_singleton.mp one
    exact (cell.frame frame (h.ready.locals.inside q mem)).flip
  rw [same]
  exact h.bytes.store _ _ _

/-- NewEngine continues with the same memory. -/
theorem goto (h : Late p H sp g D I start vm model a l cost s)
    (at_ : t.pc = b ∧ t.regs 2 = sp ∧ t.regs 27 = g) (same : t.mem = s.mem)
    (sub : ∀ q ∈ l', q ∈ l) : Late p H sp g D I start vm model b l' cost t := by
  refine ⟨?_, by rw [same]; exact h.own, by rw [same]; exact h.bytes, by rw [same]; exact h.total⟩
  have next := (h.ready.goto at_ same).forget sub
  rwa [← same] at next

/-- The current memory can serve as the earlier one. -/
theorem restart (h : Late p H sp g D I start vm model a l cost s) :
    Late p H sp g D I s.mem vm model a l 0 s :=
  { h with
    ready := { h.ready with locals := { h.ready.locals with frame := h.ready.locals.frame.rebase } }
    total := .refl }

/-- The changes of two parts of the run in a row. -/
theorem follow {model' : Memory} (h : Late p H sp g D I start vm model a l cost s)
    (k : Late p H sp g D I s.mem vm model' b l' more t) :
    Late p H sp g D I start vm model' b l' (cost + more) t :=
  { k with
    ready := { k.ready with locals := { k.ready.locals with
      frame := k.ready.locals.frame.earlier h.ready.locals.frame.same } }
    total := h.total.trans k.total }

end Late

end BtcLean.Impl.ISA.RV64.NewEngine
