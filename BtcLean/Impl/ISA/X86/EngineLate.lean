import BtcLean.Impl.ISA.X86.EngineProgramModel
import BtcLean.Impl.ISA.X86.FetchAllGiven
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # NewEngine after the engine holds a witness program on x86-64

  If the caller passes no cached hashes, then NewEngine calls fetchPrevOuts and
  newTxSigHashes before it returns. During this time the frame of NewEngine and
  the engine stay the same, except for a few words. This module describes such a
  state.

  Checked claims:
  * A callee that changes only its argument slots and the heap keeps the state.
  * A store to the words of the engine for the hashes and the spent outputs
    keeps the state and changes the model of the engine.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (EngineBytes)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn)

/-- The part of its frame that NewEngine lets its callees change. -/
abbrev calleeArea : List (Nat × Nat) := [(0, 32)]

/-- The ranges that change until the return: the argument slots, and the words of
the engine for the cached hashes and the spent outputs. -/
abbrev lateRanges (sp vm : Word) : List (Word × Nat) := [(sp + word 0, 32), (vm + word 96, 32)]

/-- NewEngine has the control state `c` and the stack pointer `sp`. The engine at
`vm` has the bytes of `model`. The memory `start` is an earlier one, and `cost`
bounds the heap that was taken since then. -/
structure Late (p : Permissions) (H : GoHeap) (sp g : Word) (D : Nat) (I : Word → Prop)
    (start : Memory) (vm : Word) (model : Memory) (c : State → Prop) (l : Fields) (cost : Nat)
    (s : State) : Prop where
  /-- The control state and the frame. -/
  ready : ReadyIn 288 calleeArea p H sp g D I start s.mem c l 0 s
  /-- The engine. -/
  own : GoOwned p H ⟨sp, D, 288⟩ I vm 440 s.mem
  /-- Its bytes. -/
  bytes : EngineBytes vm model s.mem
  /-- The changes since the earlier memory. -/
  total : GoEffect p writerAssert H sp (lateRanges sp vm) cost start s.mem

variable {p : Permissions} {H : GoHeap} {sp g vm w : Word} {D cost more n off : Nat}
  {I : Word → Prop} {start model : Memory} {c d : State → Prop} {l l' : Fields} {s t : State}

namespace Late

/-- The model of the engine gives the bytes after an effect that spares the engine. -/
theorem spared {rs : List (Word × Nat)} {m heap : Memory} (bytes : EngineBytes vm model m)
    (own : GoOwned p H ⟨sp, D, 288⟩ I vm 440 m) (e : GoEffect p writerAssert H sp rs more m heap)
    (away : ∀ i, i < 440 → Outside rs (vm + word i)) : EngineBytes vm model heap := by
  intro x fits
  have at_ : word x.toNat = x := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have safe := own.safe.2 x.toNat fits
  change H.Safe sp m (vm + word x.toNat) at safe
  have far := away x.toNat fits
  rw [at_] at safe far
  exact (e.kept _ safe far).trans (bytes x fits)

/-- The state after a step that changes only the argument slots and the heap. -/
theorem moved (h : Late p H sp g D I start vm model c l cost s) (at_ : d t)
    (e : GoEffect p writerAssert H sp [(sp + word 0, n)] more s.mem t.mem) (small : n ≤ 32)
    (avoid : Avoid l [(0, n)] 288) : Late p H sp g D I start vm model d l (cost + more) t := by
  have frame := h.ready.locals.frame
  have next : ReadyIn 288 calleeArea p H sp g D I start s.mem d l (0 + more) t :=
    ⟨at_, h.ready.locals.step (os := []) (rs := [(0, n)]) e (fun _ no => by cases no) avoid
      (fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨(0, 32), .head _, Nat.le_refl _, by dsimp only; omega⟩)
      fun r mem => by
        obtain rfl := List.mem_singleton.mp mem
        change 0 + n ≤ 288
        omega⟩
  refine ⟨next.restart, h.own.after e.grown, spared h.bytes h.own e fun i hi r mem => ?_,
    h.total.trans (e.mono fun r mem => ?_)⟩ <;> obtain rfl := List.mem_singleton.mp mem
  · exact frame.held.off_high (h.own.off.2 i hi) (by change 0 + n ≤ 288; omega)
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

/-- The state after a store to one of the late words of the engine. -/
theorem wrote (h : Late p H sp g D I start vm model c l cost s) (at_ : d t)
    (same : t.mem = storeLE 8 s.mem (vm + word off) w) (low : 96 ≤ off) (high : off + 8 ≤ 128) :
    Late p H sp g D I start vm (storeLE 8 model (vm + word off) w) d l cost t := by
  have frame := h.ready.locals.frame
  have own := h.own
  have cell : GoOwned p H ⟨sp, D, 288⟩ I (vm + word 96) 32 s.mem :=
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
  refine ⟨⟨at_, ?_, .refl, fun q mem => ?_, h.ready.locals.inside,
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
theorem goto (h : Late p H sp g D I start vm model c l cost s) (at_ : d t) (same : t.mem = s.mem)
    (sub : ∀ q ∈ l', q ∈ l) : Late p H sp g D I start vm model d l' cost t := by
  refine ⟨?_, by rw [same]; exact h.own, by rw [same]; exact h.bytes, by rw [same]; exact h.total⟩
  have next := (h.ready.goto at_ same).forget sub
  rwa [← same] at next

/-- NewEngine calls another function. -/
theorem called {a b : Word} (h : Late p H sp g D I start vm model c l cost s) (deep : 8 ≤ D)
    (at_ : Enters a b sp g s.mem t) (canonical : b.toNat < 2 ^ 47)
    (avoid : Avoid l [(0, 0)] 288) :
    Late p H sp g D I start vm model (Calls a b sp g) l cost t := by
  have e := (pushed (ret := b) h.ready.locals.frame deep).mono (qs := [(sp + word 0, 0)])
    fun _ no => by cases no
  rw [← at_.2] at e
  exact h.moved (.of at_ canonical) e (by decide) avoid

/-- The current memory can serve as the earlier one. -/
theorem restart (h : Late p H sp g D I start vm model c l cost s) :
    Late p H sp g D I s.mem vm model c l 0 s :=
  have locals := h.ready.locals
  ⟨⟨h.ready.run, locals.frame.rebase, .refl, locals.holds, locals.inside, locals.cached⟩, h.own,
    h.bytes, .refl⟩

/-- The changes of two parts of the run in a row. -/
theorem follow {model' : Memory} (h : Late p H sp g D I start vm model c l cost s)
    (k : Late p H sp g D I s.mem vm model' d l' more t) :
    Late p H sp g D I start vm model' d l' (cost + more) t :=
  have locals := k.ready.locals
  ⟨⟨k.ready.run, locals.frame.since h.ready.locals.frame.same, .refl, locals.holds, locals.inside,
    locals.cached⟩, k.own, k.bytes, h.total.trans k.total⟩

end Late

end BtcLean.Impl.ISA.X86.NewEngine
