import BtcLean.Impl.ISA.X86.GoElement
import BtcLean.Impl.ISA.X86.GoFresh
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # The Go allocation of a slice on x86-64

  runtime.makeslice takes the element type, the length and the capacity. The
  contract covers the five element types that the signature hash uses.

  Checked claims:
  * The routine that asks for a slice keeps its frame and its inputs, and it
    owns the new elements.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves every allocation of a slice for which there is room. -/
def Slices (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (k : GoElement) (len cap : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 32 btcdAMD64MakeSliceBase btcdAMD64MakeSlice I start s →
    s.regs 0 = k.base → Mapped k.base k.image s.mem → Span p.readable k.base k.image.size →
    s.regs 3 = word len → s.regs 1 = word cap → len ≤ cap → cap < 2 ^ 63 →
    H.charge (k.width * cap) ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Fresh p H (t.regs 0) (k.width * cap) s.mem t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 24)] (H.charge (k.width * cap))
        s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret : Word}
  {depth d cost len cap : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {post : State → Prop} {k : GoElement}

/-- A routine asks for a new slice. -/
theorem Kept.slice (slices : Slices p lib H d) (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64MakeSliceBase ret sp g m u)
    (text : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (desc : Constant p I start (k.base, k.image))
    (type : u.regs 0 = k.base) (lenAt : u.regs 3 = word len) (capAt : u.regs 1 = word cap)
    (order : len ≤ cap) (small : cap < 2 ^ 63)
    (room : cost + H.charge (k.width * cap) ≤ H.room first)
    (avoid : Avoid l [(0, 24)] L.top) (fits : 24 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge (k.width * cap)) t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) (k.width * cap) t.mem →
      Fresh p H (t.regs 0) (k.width * cap) first t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  refine (slices k len cap I start u
    (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) type
    (desc.now (at_.frame h.frame some')) desc.1 lenAt capAt order small (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, fresh, effect⟩ => ?_
  have old {x : Word} (was : H.live first x) : H.live u.mem x :=
    hidden.grown.live x (h.effect.grown.live x was)
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)
    (fresh.owned (at_.frame h.frame some'))
    { fresh with free := fun i hi was => fresh.free i hi (old was) }

end BtcLean.Impl.ISA.X86
