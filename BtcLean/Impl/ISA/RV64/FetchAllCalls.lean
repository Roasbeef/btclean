import BtcLean.Impl.ISA.FetchedRows
import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.SigHashesTools
import BtcLean.Impl.ISA.RV64.TreeTools
import BtcLean.Impl.ISA.RV64.WirePool

/-!
  # What fetchPrevOuts asks from its callees on RV64

  fetchPrevOuts makes a table with the Go runtime. Then it calls the method
  FetchPrevOutput of the caller's fetcher for each input. The fetcher can
  return a record that it holds, or it can allocate a new one, as btcd does
  during block validation.

  Checked claims:
  * A function gets a fresh table from the allocator and keeps its frame.
-/

namespace BtcLean.Impl.ISA.RV64.FetchAll

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize

/-- The type descriptor of a pointer to a transaction output. -/
abbrev rowType : Word × Array (BitVec 8) :=
  (btcdRV64TxOutPointerTypeBase, btcdRV64TxOutPointerType)

/-- The library makes a table of `n` pointers to outputs if there is room. -/
def MakesRows (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 32 btcdRV64MakeSliceBase btcdRV64MakeSlice I start s →
    s.regs 10 = rowType.1 → Mapped rowType.1 rowType.2 s.mem →
    Span p.readable rowType.1 rowType.2.size → s.regs 11 = word n → s.regs 12 = word n →
    n < 2 ^ 63 → H.charge (8 * n) ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Wire.Granted p H (t.regs 10) (8 * n) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 24)] (H.charge (8 * n)) s.mem t.mem

/-- The method at `method` serves the lookups for the fetcher `obj`. While the
inputs `I` have their values in `start`, it finds the output of an outpoint as
`answer` tells. It takes at most `fee` from the heap. A message with a returned
script has at most `most` bytes. -/
def Fetches (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (depth fee most : Nat) (method obj : Word) (answer : OutPoint → Option TxOut) : Prop :=
  ∀ (s : State) (out : TxOut), GoEnter p H depth 56 method #[] I start s → s.regs 10 = obj →
    answer (pointAt s.mem (s.regs 2 + 8)) = some out → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧
      OutputAt (Handed p H I s.mem t.mem) t.mem (t.regs 10) out most ∧
      GoEffect p writerAssert H (s.regs 2) [(s.regs 2 + 8, 48)] fee s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g b : Word}
  {depth e cost n top : Nat} {I : Word → Prop} {start first : Memory} {l : Segwit.Fields}
  {s : State} {post : State → Prop} {area : List (Nat × Nat)}

/-- The function asks for a new table of `n` pointers. -/
theorem table (h : ReadyIn top area p H sp g depth I start first
      btcdRV64MakeSliceTrampolineBase l cost s)
    (hops : Linked p I start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline))
    (code : Linked p I start (btcdRV64MakeSliceBase, btcdRV64MakeSlice))
    (held : Constant p I start rowType) (makes : MakesRows p lib H e) (deep : e ≤ depth)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (type : s.regs 10 = rowType.1)
    (len : s.regs 11 = word n) (cap : s.regs 12 = word n) (small : n < 2 ^ 63)
    (avoid : Segwit.Avoid l [(8, 24)] top) (room : cost + H.charge (8 * n) ≤ H.room first)
    (next : ∀ t o, t.regs 10 = o → o.toNat % 8 = 0 →
      GoLocals.Fresh p H ⟨sp, depth, top⟩ I first t.mem [(o, 8 * n)] →
      ReadyIn top area p H sp g depth I start first b l (cost + H.charge (8 * n)) t →
      Served p lib post t)
    (within : Within [(8, 24)] area := by decide) (high : 32 ≤ top := by decide) :
    Served p lib post s := by
  refine SigHashes.jump h (hopSlice hops) fun u hu regs um => ?_
  have frame := hu.locals.frame
  have grown := hu.locals.effect.grown
  have u1 := (regs 1 (by decide)).trans link
  refine (makes n I start u (hu.enter code u1 even deep high) ((regs 10 (by decide)).trans type)
    (held.now frame) held.1 ((regs 11 (by decide)).trans len) ((regs 12 (by decide)).trans cap)
    small (by have := grown.room; omega)).run
    fun t ⟨ret, ⟨align, read, write, free, live⟩, effect⟩ => ?_
  refine next t _ rfl (align (Nat.mul_mod_right 8 n)) (fun r mem => ?_)
    (hu.reply u1 ret effect avoid within (by omega))
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨.fresh frame read write free live,
    fun i hi was => free i hi (grown.live _ was)⟩

end BtcLean.Impl.ISA.RV64.FetchAll
