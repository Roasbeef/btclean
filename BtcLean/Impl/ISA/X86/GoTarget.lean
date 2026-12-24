import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.X86.GoMakes

/-!
  # The Go allocation of an empty script error on x86-64

  btcd asks errors.As whether an error is a script error. It first allocates
  the script error that errors.As fills. The instructions of the allocator stay
  outside the proof.

  Checked claims:
  * After the call the routine owns a new zero object, and its frame keeps the
    known words.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The library serves every allocation of a script error for which there is
room. -/
def Targets (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdAMD64NewObjectBase btcdAMD64NewObject I start s →
    s.regs 0 = btcdAMD64ScriptErrorTypeBase →
    Mapped btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType s.mem →
    Span p.readable btcdAMD64ScriptErrorTypeBase btcdAMD64ScriptErrorType.size →
    H.charge 24 ≤ H.room s.mem → Answers lib s (GoType.Made p H 24 s)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret : Word}
  {depth d cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {post : State → Prop}

/-- The routine calls the allocator at the state `u` and continues with a new
script error. -/
theorem Kept.target (targets : Targets p lib H d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64NewObjectBase ret sp g m u)
    (text : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47)
    (desc : Constant p I start (btcdAMD64ScriptErrorTypeBase, btcdAMD64ScriptErrorType))
    (type : u.regs 0 = btcdAMD64ScriptErrorTypeBase) (room : cost + H.charge 24 ≤ H.room first)
    (avoid : Avoid l [(0, 8)] L.top) (fits : 8 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge 24) t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) 24 t.mem →
      New p H (t.regs 0) 24 first t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  refine (targets I start u
    (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) type
    (desc.now (at_.frame h.frame some')) desc.1 (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, _, read, write, free, live, _, effect⟩ => ?_
  have new : New p H (t.regs 0) 24 u.mem t.mem := ⟨read, write, free, live⟩
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)
    (new.owned (at_.frame h.frame some')) (new.before (h.effect.grown.trans hidden.grown))

end BtcLean.Impl.ISA.X86
