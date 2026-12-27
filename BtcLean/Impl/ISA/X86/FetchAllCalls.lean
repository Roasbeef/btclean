import BtcLean.Impl.ISA.LentBytes
import BtcLean.Impl.ISA.SpentRows
import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.SigHashesTools

/-!
  # What fetchPrevOuts asks from its callees on x86-64

  fetchPrevOuts makes a table with the Go runtime. Then it calls the method
  FetchPrevOutput of the caller's fetcher for each input. The fetcher can
  return a record that it holds, or it can allocate a new one, as btcd does
  during block validation.

  Checked claims:
  * A function gets a fresh slice from the allocator and keeps its frame.
-/

namespace BtcLean.Impl.ISA.X86.FetchAll

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

/-- The outpoint in the 36 bytes at `at_`. -/
def pointAt (m : Memory) (at_ : Word) : OutPoint := (TxRead.input m at_).prevout

/-- A byte of a record that a callee returned: an input of the caller, or a
byte that the callee took from the heap. -/
structure Handed (p : Permissions) (H : GoHeap) (I : Word → Prop) (m heap : Memory) (x : Word) :
    Prop where
  /-- It can be read. -/
  read : p.readable x
  /-- Its origin. -/
  from_ : I x ∨ ¬H.live m x ∧ H.live heap x

/-- The method at `method` serves the lookups for the fetcher `obj`. While the
inputs `I` have their values in `start`, it finds the output of an outpoint as
`answer` tells. It takes at most `fee` from the heap. A message with a returned
script has at most `most` bytes. -/
def Fetches (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (depth fee most : Nat) (method obj : Word) (answer : OutPoint → Option TxOut) : Prop :=
  ∀ (s : State) (out : TxOut), GoEnter p H depth 56 method #[] I start s → s.regs 0 = obj →
    answer (pointAt s.mem (s.regs 4 + 8)) = some out → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      OutputAt (Handed p H I s.mem t.mem) t.mem (t.regs 0) out most ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)] fee s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b : Word}
  {depth e cost n top : Nat} {I : Word → Prop} {start first : Memory} {l : Segwit.Fields}
  {s : State} {post : State → Prop} {area : List (Nat × Nat)}

/-- The function asks for a new slice of `n` elements. -/
theorem slice (h : ReadyIn top area p H sp g depth I start first (Calls btcdAMD64MakeSliceBase b
      sp g) l cost s) (code : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice))
    (k : GoElement) (held : Constant p I start (k.base, k.image)) (slices : Slices p lib H e)
    (deep : 8 + e ≤ depth) (type : s.regs 0 = k.base) (len : s.regs 3 = word n)
    (cap : s.regs 1 = word n) (small : n < 2 ^ 63) (avoid : Segwit.Avoid l [(0, 24)] top)
    (room : cost + H.charge (k.width * n) ≤ H.room first)
    (next : ∀ t o, t.regs 0 = o → (k.width * n % 8 = 0 → o.toNat % 8 = 0) →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, k.width * n)] →
      ReadyIn top area p H sp g depth I start first (Runs b sp g) l
        (cost + H.charge (k.width * n)) t → Served p lib post t)
    (within : Within [(0, 24)] area := by decide) (high : 32 ≤ top := by decide) :
    Served p lib post s := by
  have frame := h.locals.frame
  have grown := h.locals.effect.grown
  refine (slices k n n I start s (h.run.enter frame code deep (by omega)) type (held.now frame)
    held.1 len cap (Nat.le_refl n) small (by have := grown.room; omega)).run
    fun t ⟨ret, fresh, effect⟩ => ?_
  have effect := h.run.effect (qs := []) frame (by omega) effect
  refine next t _ rfl fresh.lined (fun r mem => ?_) ⟨h.run.back ret, ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact ⟨.fresh frame fresh.read fresh.write fresh.free fresh.live,
      fun i hi was => fresh.free i hi (grown.live _ was)⟩
  exact h.locals.step (os := []) (rs := [(0, 24)]) (by simpa [GoLocals.parts, word] using effect)
    (fun _ no => by cases no) avoid within fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      dsimp only
      omega

end BtcLean.Impl.ISA.X86.FetchAll
