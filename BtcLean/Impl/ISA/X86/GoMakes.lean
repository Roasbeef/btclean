import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.X86.GoFresh
import BtcLean.Impl.ISA.X86.GoKept
import BtcLean.Impl.ISA.X86.GoType

/-!
  # A call of runtime.newobject on x86-64

  Checked claims:
  * After the call the routine owns a new zero object, and its frame keeps the
    known words.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret : Word}
  {depth d cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {k : GoType}
  {u : State} {post : State → Prop}

/-- The routine calls the allocator at the state `u` and continues with a new
object. -/
theorem Kept.make (makes : GoType.Makes p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64NewObjectBase ret sp g m u)
    (text : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (desc : Constant p I start (k.base, k.image))
    (type : u.regs 0 = k.base) (room : cost + H.charge k.size ≤ H.room first)
    (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge k.size) t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) k.size t.mem →
      Fresh p H (t.regs 0) k.size first t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  refine (makes k I start u
    (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) type
    (desc.now (at_.frame h.frame some')) desc.1 (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, lined, read, write, free, live, zero, effect⟩ => ?_
  have new : New p H (t.regs 0) k.size u.mem t.mem := ⟨read, write, free, live⟩
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)
    (new.owned (at_.frame h.frame some'))
    { new.before (h.effect.grown.trans hidden.grown) with
      lined := lined
      zero := zero }

end BtcLean.Impl.ISA.X86
